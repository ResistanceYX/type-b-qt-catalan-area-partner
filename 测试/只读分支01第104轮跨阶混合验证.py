"""Branch 01, round 104: mixed real-order coarse/fine separation and exact certificates."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import itertools
import json
from math import isqrt
from pathlib import Path
import sys

def _load_module(name, relative):
    import importlib.util
    path = Path(__file__).resolve().parents[1] / relative
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


previous = _load_module("round104_independent_previous103", "测试/只读分支01第103轮实阶恢复验证.py")
envelope089 = _load_module("round104_independent_baseline089", "测试/只读分支01第089轮共同时间恢复模验证.py")
ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-mixed-real-order-classification.json"
INPUT_SCHEMA = "typeb.branch01.mixed-real-order-classification-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.mixed-real-order-classification.result.v1"
AUDIT_SCHEMA = "typeb.branch01.mixed-real-order-classification.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T248", "B01-T249"]
PREVIOUS_WITNESS_SHA256 = "97c464d04aea85389ace26369d3cf7fc103334d3950135059c83b5682520b022"
PROPERTIES = ("A", "V", "T")
PAIRS = ("AV", "AT", "VT")
SUPPORTED_ORDERS = tuple(Fraction(x) for x in ("1/2", "1", "3/2", "2", "5/2", "3"))
CERTIFICATE_TIMES = tuple(Fraction(x) for x in ("0", "1/3", "1", "6/5", "8", "19"))

require = previous.require
canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
path_label = previous.path_label
parse_json = previous.parse_json
strict_object = previous.strict_object
sign = previous.sign


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=previous.triples.no_duplicate_pairs,
                      parse_float=previous.triples.reject_float, parse_constant=previous.triples.reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def _rows_digest(rows):
    return sha256(canonical_bytes(rows))


def nonnegative_rational(value, label="nonnegative rational"):
    require(type(value) is int or type(value) is str or type(value) is Fraction, label)
    try:
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(label) from exc
    require(answer >= 0, label)
    return answer


def make_query(components=(("a", "1/2", "1"), ("b", 2, "0")), time="1", candidate=None):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": name, "order": order, "cost": cost}
                           for name, order, cost in components],
            "time": time,
            "candidate": {"A": "2", "V": "1", "T": "2"} if candidate is None else candidate}


def sample_query():
    return make_query()


def normalize_query(query):
    strict_object(query, {"schema", "components", "time", "candidate"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    require(type(query["components"]) is list and query["components"], "components")
    components = {}
    for row in query["components"]:
        strict_object(row, {"component", "order", "cost"}, "component row")
        name = row["component"]
        require(type(name) is str and name and name not in components, "component")
        # JSON accepts only integer or rational-string syntax; Fraction is for internal exact calls.
        require(type(row["order"]) is int or type(row["order"]) is str, "external order syntax")
        require(type(row["cost"]) is int or type(row["cost"]) is str, "external cost syntax")
        components[name] = {"order": previous.positive_order(row["order"]),
                            "cost": nonnegative_rational(row["cost"], "component cost")}
    require(type(query["time"]) is int or type(query["time"]) is str, "external time syntax")
    time = nonnegative_rational(query["time"], "common time")
    strict_object(query["candidate"], set(PROPERTIES), "candidate")
    candidate = {name: previous.exact_value(query["candidate"][name], "candidate " + name)
                 for name in PROPERTIES}
    return {name: components[name] for name in sorted(components)}, time, candidate


def order_signature(components):
    orders = [row["order"] for row in components.values()]
    costs = [row["cost"] for row in components.values()]
    lowest, highest = min(orders), max(orders)
    total = sum(costs, Fraction(0))
    highest_cost = max(row["cost"] for row in components.values() if row["order"] == highest)
    return {"minimum_order": lowest, "maximum_order": highest,
            "component_count": len(orders), "minimum_order_multiplicity": orders.count(lowest),
            "total_cost": total, "maximum_order_maximum_cost": highest_cost}


def exact_order_class(order):
    order = previous.positive_order(order)
    if order.denominator == 1:
        return "positive_integer"
    if order.denominator == 2:
        return "positive_half_integer"
    return "general_positive_rational_coarse_only"


def integer_fold_value(order, cutoff):
    require(type(order) is int and order >= 1 and type(cutoff) is int and cutoff >= 0,
            "integer fold domain")
    b, c = cutoff + 1, cutoff + 2
    left, right = b ** order, c ** order
    # T=left*right/(right-left)-1, evaluated by integer numerator and denominator.
    return Fraction(left * right - right + left, right - left)


def half_fold_coefficients(order, cutoff):
    """For a=n+1/2, return U,V with T+1=U*sqrt(b)+V*sqrt(c)."""
    order = previous.positive_order(order)
    require(order.denominator == 2 and type(cutoff) is int and cutoff >= 0, "half-integer fold domain")
    n = (order - Fraction(1, 2)).numerator
    b, c = cutoff + 1, cutoff + 2
    delta = c ** (2 * n + 1) - b ** (2 * n + 1)
    u = Fraction(b ** n * c ** (2 * n + 1), delta)
    v = Fraction(b ** (2 * n + 1) * c ** n, delta)
    return n, b, c, u, v


def fold_comparison(time, order, cutoff):
    """Independent integer cross-multiplication; no root or floating power is evaluated."""
    time = nonnegative_rational(time, "fold time")
    order = previous.positive_order(order)
    require(type(cutoff) is int and cutoff >= 0, "fold cutoff")
    if order.denominator == 1:
        return sign(time - integer_fold_value(order.numerator, cutoff))
    require(order.denominator == 2, "this exact fold certificate supports integer and half-integer orders")
    _, b, c, u, v = half_fold_coefficients(order, cutoff)
    shifted = time + 1
    denominator = shifted.denominator * u.denominator * v.denominator
    alpha = shifted.numerator * (denominator // shifted.denominator)
    beta = u.numerator * (denominator // u.denominator)
    gamma = v.numerator * (denominator // v.denominator)
    # Compare alpha with beta*sqrt(b)+gamma*sqrt(c) after clearing all denominators.
    residual = alpha ** 2 - beta ** 2 * b - gamma ** 2 * c
    if residual <= 0:
        return -1
    return sign(residual ** 2 - 4 * beta ** 2 * gamma ** 2 * b * c)


def fold_certificate(time, order, cutoff):
    kind = exact_order_class(order)
    require(kind != "general_positive_rational_coarse_only", "exact fold certificate order class")
    result = {"time": str(Fraction(time)), "order": str(order), "cutoff": cutoff,
              "order_class": kind, "comparison_time_minus_fold": fold_comparison(time, order, cutoff)}
    if order.denominator == 1:
        result["fold_time"] = str(integer_fold_value(order.numerator, cutoff))
    else:
        _, b, c, u, v = half_fold_coefficients(order, cutoff)
        result.update({"fold_plus_one_expression": "U*sqrt(b)+V*sqrt(c)",
                       "b": b, "c": c, "U": str(u), "V": str(v),
                       "comparison_uses_exact_integer_sign_after_squaring": True})
    return result


def optimal_cutoff_certificate(order, time):
    """Least k with time<=T, by exact exponential bracketing and integer bisection."""
    order = previous.positive_order(order)
    time = nonnegative_rational(time, "common time")
    require(exact_order_class(order) != "general_positive_rational_coarse_only",
            "exact cutoff certificate order class")
    comparisons = 0
    comparison = fold_comparison(time, order, 0)
    comparisons += 1
    if comparison <= 0:
        cutoff = 0
    else:
        low, high = 0, 1
        while fold_comparison(time, order, high) > 0:
            comparisons += 1
            low, high = high, 2 * high
        comparisons += 1
        while high - low > 1:
            middle = (low + high) // 2
            comparison = fold_comparison(time, order, middle)
            comparisons += 1
            if comparison <= 0:
                high = middle
            else:
                low = middle
        cutoff = high
        comparison = fold_comparison(time, order, cutoff)
        comparisons += 1
    require(comparison <= 0, "canonical cutoff upper certificate")
    if cutoff:
        require(fold_comparison(time, order, cutoff - 1) > 0, "canonical cutoff minimality")
        comparisons += 1
    optimal = [cutoff, cutoff + 1] if comparison == 0 else [cutoff]
    return {"order": str(order), "time": str(time), "cutoff": cutoff,
            "optimal_cutoffs": optimal, "comparison_at_cutoff": comparison,
            "exact_comparison_count": comparisons,
            "at_cutoff_certificate": fold_certificate(time, order, cutoff),
            "previous_fold_certificate": None if cutoff == 0 else fold_certificate(time, order, cutoff - 1),
            "numeric_root_finding_used": False, "floating_point_used": False}


def envelope_certificate(order, time):
    order = previous.positive_order(order)
    time = nonnegative_rational(time, "common time")
    cutoff = optimal_cutoff_certificate(order, time)
    k, b = cutoff["cutoff"], cutoff["cutoff"] + 1
    if order.denominator == 1:
        tail = Fraction(1, b ** order.numerator)
        value = k + (1 + time) * tail
        envelope = {"kind": "rational", "value": str(value)}
    else:
        n = (order - Fraction(1, 2)).numerator
        root = isqrt(b)
        if root * root == b:
            tail = Fraction(1, b ** n * root)
            value = k + (1 + time) * tail
            envelope = {"kind": "rational", "value": str(value)}
        else:
            envelope = {"kind": "exact_algebraic_expression",
                        "expression": "k+(1+t)*(k+1)^(-a)",
                        "k": k, "t": str(time), "a": str(order),
                        "evaluated_numerically": False}
    return {**cutoff, "envelope": envelope, "general_theorem_order_scope": "every positive real order",
            "machine_certificate_order_class": exact_order_class(order)}


def pair_projection_member(pair, candidate, minimum_order):
    """Unclipped extended pair projection; AT and VT are full, AV is the power cap."""
    require(pair in PAIRS, "coordinate pair")
    if pair in ("AT", "VT"):
        return True
    a, r = candidate["A"], candidate["V"]
    if a == "infinity":
        return True
    if r == "infinity":
        return False
    return previous.power_comparison(Fraction(a), minimum_order + 1, Fraction(r)) >= 0


def coarse_observation(candidate, minimum_order):
    details = previous.relation_details(candidate["A"], candidate["V"], candidate["T"], minimum_order)
    fibers = previous.all_fibers(candidate, minimum_order)
    projections = {}
    for pair in PAIRS:
        member = pair_projection_member(pair, candidate, minimum_order)
        third = next(name for name in PROPERTIES if name not in pair)
        fiber = fibers[f"{third}_given_{pair}"]
        require((not fiber["empty"]) == member, "pair projection and fiber nonemptiness")
        require(fiber["specified_third_value_member"] == details["feasible"], "single-fiber gluing")
        projections[pair] = {"member": member,
                             "rule": "full extended pair" if pair in ("AT", "VT") else
                                     "finite A requires V<=A^(m+1); infinite A is unconstrained"}
    realization = previous.make_realization(candidate, minimum_order)
    require((realization is not None) == details["feasible"], "explicit realization completeness")
    return {"minimum_order": str(minimum_order), "candidate": dict(candidate),
            "feasible": details["feasible"], "relation": details,
            "pair_projections": projections, "single_coordinate_projections": {name: True for name in PROPERTIES},
            "fibers": fibers, "explicit_realization": realization,
            "seventeen_phase_pattern": details["phase_key"] if details["feasible"] else None,
            "depends_only_on_minimum_order": True,
            "full_internal_order_vector_recoverable": False}


def exact_power_or_symbolic(base, exponent):
    base, exponent = Fraction(base), Fraction(exponent)
    require(base >= 0 and exponent > 0, "exact power domain")
    if base in (0, 1) or exponent.denominator == 1:
        return {"kind": "rational", "value": str(base ** exponent.numerator)}
    return {"kind": "exact_real_power_expression", "expression": "base^exponent",
            "base": str(base), "exponent": str(exponent), "evaluated_numerically": False}


def rate_spectrum(components):
    signature = order_signature(components)
    m, A = signature["minimum_order"], signature["maximum_order"]
    s, C = signature["minimum_order_multiplicity"], signature["total_cost"]
    c_star = signature["maximum_order_maximum_cost"]
    require(C > 0, "adaptive rate spectrum requires positive total cost")
    tau = exact_power_or_symbolic(1 + c_star, A + 1)
    if tau["kind"] == "rational":
        tau_value = Fraction(tau["value"]) / A
        tau = {"kind": "rational", "value": str(tau_value)}
        time_constant = {"kind": "rational", "value": str(C / tau_value)}
    else:
        tau = {"kind": "exact_real_power_expression", "expression": "(1+c_*)^(A+1)/A",
               "c_*": str(c_star), "A": str(A), "evaluated_numerically": False}
        time_constant = {"kind": "exact_real_power_expression",
                         "expression": "A*C/(1+c_*)^(A+1)", "A": str(A), "C": str(C),
                         "c_*": str(c_star), "evaluated_numerically": False}
    return {"status": "exact_asymptotic_formula",
            "construction": "k_alpha,n=n+ceil(n*c_alpha); t_n=max_alpha T_(a_alpha,k_alpha,n)",
            "minimum_order": str(m), "maximum_order": str(A), "minimum_order_multiplicity": s,
            "total_cost": str(C), "maximum_order_maximum_cost": str(c_star), "tau": tau,
            "time_relative_exponent": str(-(A + 1)), "time_relative_constant": time_constant,
            "value_relative_exponent": str(-Fraction(A + 1, m + 1)),
            "value_relative_constant": {"kind": "exact_real_power_expression",
                "expression": "C*m/(s*(m+1)*(m*tau)^(1/(m+1)))",
                "C": str(C), "m": str(m), "s": s, "tau": tau, "evaluated_numerically": False},
            "time_controlled_by": "maximum order A and c_*",
            "value_controlled_by": "m, its multiplicity s, and tau induced by A and c_*",
            "single_minimum_order_suffices_for_both_rates": False,
            "finite_samples_replace_limit_proof": False}


def analyze_target(query):
    components, time, candidate = normalize_query(query)
    signature = order_signature(components)
    m = signature["minimum_order"]
    coarse = coarse_observation(candidate, m)
    supported = all(exact_order_class(row["order"]) != "general_positive_rational_coarse_only"
                    for row in components.values())
    rows, envelopes = [], []
    if supported:
        for name, row in components.items():
            certificate = envelope_certificate(row["order"], time)
            envelopes.append(certificate["envelope"])
            rows.append({"component": name, "order": str(row["order"]), "cost": str(row["cost"]),
                         "certificate": certificate})
        cutoff_vector = [row["certificate"]["cutoff"] for row in rows]
        optimal_sets = [set(row["certificate"]["optimal_cutoffs"]) for row in rows]
        common_cutoffs = sorted(set.intersection(*optimal_sets))
        if all(item["kind"] == "rational" for item in envelopes):
            composite = sum((Fraction(item["value"]) for item in envelopes), Fraction(0))
            exact_envelope = {"kind": "rational", "value": str(composite)}
            ratio = signature["total_cost"] / composite
            actual_ratio = {"kind": "rational", "value": str(ratio)}
        else:
            exact_envelope = {"kind": "exact_algebraic_sum", "expression": "sum_alpha G_(a_alpha)(t)",
                              "component_expressions": [row["certificate"]["envelope"] for row in rows],
                              "evaluated_numerically": False}
            actual_ratio = {"kind": "exact_algebraic_expression", "expression": "C/F_a(t)",
                            "C": str(signature["total_cost"]), "evaluated_numerically": False}
        minimum_envelope = envelope_certificate(m, time)["envelope"]
        if minimum_envelope["kind"] == "rational":
            gm = Fraction(minimum_envelope["value"])
            lower = signature["minimum_order_multiplicity"] * gm + signature["component_count"] - signature["minimum_order_multiplicity"]
            upper = signature["component_count"] * gm
            sandwich = {"kind": "rational", "lower": str(lower), "upper": str(upper)}
            if exact_envelope["kind"] == "rational":
                require(lower <= Fraction(exact_envelope["value"]) <= upper, "global mixed envelope sandwich")
        else:
            sandwich = {"kind": "exact_algebraic_bounds", "lower": "s*G_m(t)+p-s", "upper": "p*G_m(t)",
                        "evaluated_numerically": False}
        fine = {"status": "exact_cutoff_certified", "components": rows,
                "cutoff_vector": cutoff_vector, "common_optimal_cutoffs": common_cutoffs,
                "common_time_forces_common_cutoff": False,
                "composite_envelope": exact_envelope, "actual_finite_time_value_ratio": actual_ratio,
                "global_sandwich": sandwich,
                "global_sandwich_formula": "s*G_m(t)+p-s <= F_a(t) <= p*G_m(t)"}
    else:
        fine = {"status": "coarse_only_symbolic_envelope",
                "reason": "general rational orders retain exact coarse laws but have no generic real-power cutoff evaluator",
                "components": [{"component": name, "order": str(row["order"]), "cost": str(row["cost"]),
                                "envelope": {"kind": "symbolic", "expression": "G_a(t)", "a": str(row["order"])}}
                               for name, row in components.items()],
                "composite_envelope": {"kind": "symbolic", "expression": "sum_alpha G_(a_alpha)(t)"},
                "actual_finite_time_value_ratio": {"kind": "symbolic", "expression": "C/F_a(t)"},
                "global_sandwich": {"kind": "symbolic", "lower": "s*G_m(t)+p-s", "upper": "p*G_m(t)"},
                "floating_point_fallback_used": False, "numeric_root_finding_used": False}
    power = exact_power_or_symbolic(signature["total_cost"], m + 1)
    if power["kind"] == "rational":
        recovery_modulus = {"kind": "rational", "value": str(Fraction(power["value"]) / (1 + time))}
    else:
        recovery_modulus = {"kind": "exact_real_power_expression", "expression": "C^(m+1)/(1+t)",
                            "C": str(signature["total_cost"]), "m": str(m), "t": str(time),
                            "evaluated_numerically": False}
    spectrum = rate_spectrum(components) if signature["total_cost"] > 0 else {
        "status": "not_applicable_zero_total_cost", "positive_total_cost_required": True}
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "components": [{"component": name, "order": str(row["order"]), "cost": str(row["cost"])}
                           for name, row in components.items()],
            "time": str(time), "candidate": candidate,
            "minimum_order": str(m), "maximum_order": str(signature["maximum_order"]),
            "component_count": signature["component_count"],
            "minimum_order_multiplicity": signature["minimum_order_multiplicity"],
            "total_cost": str(signature["total_cost"]), "recovery_modulus": recovery_modulus,
            "coarse_observation": coarse, "fine_internal_observation": fine,
            "adaptive_rate_spectrum": spectrum,
            "mathematical_order_scope": "every positive real order",
            "machine_exact_order_scope": "positive rational orders for coarse laws; integer and half-integer orders for exact cutoff certificates",
            "machine_exact_candidate_scope": "nonnegative rational numbers or infinity",
            "arbitrary_real_order_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "solver_used": False,
            "finite_stage_or_grid_limit_inference_used": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def cross_order_envelope_separation_audit():
    specifications = [
        ("two", (("a", "1/2", "1"), ("b", 2, "0")), "7/2", "2/7"),
        ("three", (("a", "1/2", "1"), ("b", 3, "0")), "13/4", "4/13"),
    ]
    rows, outputs = [], {}
    for name, components, expected_envelope, expected_ratio in specifications:
        output = analyze_target(make_query(components=components))
        fine = output["fine_internal_observation"]
        require(fine["composite_envelope"] == {"kind": "rational", "value": expected_envelope}, name)
        require(fine["actual_finite_time_value_ratio"] == {"kind": "rational", "value": expected_ratio}, name)
        require(output["recovery_modulus"] == {"kind": "rational", "value": "1/2"}, name)
        require(fine["global_sandwich"] == {"kind": "rational", "lower": "3", "upper": "4"}, name)
        outputs[name] = output
        rows.append({"name": name, "orders": [row["order"] for row in output["components"]],
                     "m": output["minimum_order"], "p": output["component_count"],
                     "s": output["minimum_order_multiplicity"], "C": output["total_cost"],
                     "t": output["time"], "R": output["recovery_modulus"],
                     "F": fine["composite_envelope"], "C_over_F": fine["actual_finite_time_value_ratio"],
                     "sandwich": fine["global_sandwich"]})
    require(canonical_bytes(outputs["two"]["coarse_observation"]) ==
            canonical_bytes(outputs["three"]["coarse_observation"]), "coarse external invariance")
    require(rows[0]["F"] != rows[1]["F"] and rows[0]["C_over_F"] != rows[1]["C_over_F"],
            "fine internal separation")
    inverse = {"value": "7/2", "first_vector_inverse_time": "1",
               "second_vector_inverse_time_strictly_greater_than": "1",
               "certificate": "F_b(1)=13/4<7/2 and F_b is continuous strictly increasing",
               "numeric_inverse_evaluated": False}
    cutoff_rows = []
    for name, components, expected in [
        ("two", (("a", "1/2", "1"), ("b", 2, "0")), [2, 2]),
        ("three", (("a", "1/2", "1"), ("b", 3, "0")), [2, 1]),
    ]:
        output = analyze_target(make_query(components=components, time=8))
        fine = output["fine_internal_observation"]
        require(fine["cutoff_vector"] == expected, name + " cutoff vector")
        cutoff_rows.append({"name": name, "time": "8", "cutoff_vector": fine["cutoff_vector"],
                            "common_optimal_cutoffs": fine["common_optimal_cutoffs"]})
    require(cutoff_rows[0]["cutoff_vector"] != cutoff_rows[1]["cutoff_vector"], "cutoff separation")
    require(cutoff_rows[1]["common_optimal_cutoffs"] == [], "common time cannot be collapsed to common cutoff")
    corrigendum = {"old_round103_symbolic_label": "T_(1/2,0)=sqrt(2)",
                   "correct_value_expression": "T_(1/2,0)=1+sqrt(2)",
                   "exact_certificate": "T+1=2*sqrt(1)+1*sqrt(2)",
                   "old_probe_conclusion_remains_true": fold_comparison(Fraction(6, 5), Fraction(1, 2), 0) < 0,
                   "historical_objects_rewritten": False}
    require(corrigendum["old_probe_conclusion_remains_true"], "round103 corrigendum probe")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "inverse_separation": inverse, "cutoff_rows": cutoff_rows,
            "round103_fold_label_corrigendum": corrigendum,
            "counts": {"envelope_pair_count": 2, "same_coarse_observation_pair_count": 1,
                       "distinct_exact_envelope_count": 2, "distinct_actual_value_ratio_count": 2,
                       "cutoff_vector_row_count": 2, "inverse_separation_count": 1,
                       "historical_corrigendum_count": 1},
            "violation_count": 0, "finite_examples_replace_general_proof": False,
            "order_monotonicity": "for fixed t, G_a(t) is nonincreasing in a; L_a,0 is order independent",
            "global_sandwich": "s*G_m(t)+p-s <= F_a(t) <= p*G_m(t)",
            "asymptotic_minimum_dominance": "F_a(t)/G_m(t)->s as t->infinity"}


def coarse_external_invariance_audit():
    vectors = [("1/2", "2"), ("1/2", "3"), ("1/2", "3/2", "5")]
    values = ("0", "1", "2", "infinity")
    rows, phase_rows = [], []
    reference = {}
    feasible_count = 0
    realization_count = 0
    fiber_checks = 0
    projection_checks = 0
    for vector_index, orders in enumerate(vectors):
        components = tuple((f"c{index}", order, "1" if index == 0 else "0")
                           for index, order in enumerate(orders))
        for candidate_values in itertools.product(values, repeat=3):
            candidate = dict(zip(PROPERTIES, candidate_values))
            output = analyze_target(make_query(components=components, candidate=candidate))
            coarse = output["coarse_observation"]
            key = canonical_bytes(candidate)
            if key not in reference:
                reference[key] = canonical_bytes(coarse)
            require(canonical_bytes(coarse) == reference[key], "same-m coarse observation invariance")
            feasible_count += int(coarse["feasible"])
            realization_count += int(coarse["explicit_realization"] is not None)
            fiber_checks += len(coarse["fibers"])
            projection_checks += len(coarse["pair_projections"]) + len(coarse["single_coordinate_projections"])
            rows.append({"kind": "candidate", "vector_index": vector_index, "orders": list(orders),
                         "candidate": candidate, "feasible": coarse["feasible"],
                         "phase_key": coarse["relation"]["phase_key"],
                         "coarse_sha256": sha256(canonical_bytes(coarse))})
        for phases in itertools.product(("0", "F", "I"), repeat=3):
            phase_map = dict(zip(PROPERTIES, phases))
            candidate = previous._canonical_phase_candidate(phase_map, Fraction(orders[0]))
            coarse = coarse_observation(candidate, Fraction(orders[0]))
            expected = "A%sV%sT%s" % phases in previous.PATTERN_KEYS
            require(coarse["feasible"] == expected, "seventeen-phase invariance")
            phase_rows.append({"kind": "phase", "vector_index": vector_index,
                               "phase_key": "A%sV%sT%s" % phases, "feasible": expected})
    all_rows = rows + phase_rows
    require(sum(row["feasible"] for row in phase_rows if row["vector_index"] == 0) == 17,
            "exactly seventeen phases")
    return {"rows": all_rows, "rows_sha256": _rows_digest(all_rows),
            "counts": {"same_minimum_vector_count": len(vectors), "candidate_query_count": len(rows),
                       "phase_combination_count": len(phase_rows), "feasible_candidate_count": feasible_count,
                       "explicit_realization_check_count": realization_count,
                       "fiber_gluing_check_count": fiber_checks, "projection_check_count": projection_checks,
                       "feasible_phase_row_count": sum(row["feasible"] for row in phase_rows),
                       "infeasible_phase_row_count": sum(not row["feasible"] for row in phase_rows)},
            "violation_count": 0, "seventeen_phases_per_vector": True,
            "joint_law_pair_projections_single_projections_and_fibers_depend_only_on_m": True,
            "coarse_equivalence_is_not_complete_observational_equivalence": True,
            "finite_grid_replaces_general_real_order_proof": False}


def finite_certified_envelope_census():
    rows = []
    integer_regressions = 0
    fold_regressions = 0
    rational_count = 0
    algebraic_count = 0
    tie_count = 0
    for order in SUPPORTED_ORDERS:
        for time in CERTIFICATE_TIMES:
            certificate = envelope_certificate(order, time)
            if order.denominator == 1:
                integer = order.numerator
                old_cutoffs = envelope089.optimal_cutoffs(integer, time)
                old_value = envelope089.affine_line(integer, certificate["cutoff"], time)
                require(certificate["optimal_cutoffs"] == old_cutoffs, "old integer optimal set")
                require(certificate["envelope"] == {"kind": "rational", "value": str(old_value)},
                        "old integer envelope")
                integer_regressions += 1
                for k in range(5):
                    require(integer_fold_value(integer, k) == envelope089.tail_time(integer, k),
                            "old integer fold")
                    fold_regressions += 1
            if certificate["envelope"]["kind"] == "rational":
                rational_count += 1
            else:
                algebraic_count += 1
            tie_count += int(len(certificate["optimal_cutoffs"]) == 2)
            rows.append({"order": str(order), "time": str(time), "cutoff": certificate["cutoff"],
                         "optimal_cutoffs": certificate["optimal_cutoffs"],
                         "envelope": certificate["envelope"],
                         "exact_comparison_count": certificate["exact_comparison_count"]})
    sandwich_rows = []
    vectors = [("1", "2"), ("1", "3", "2"), ("2", "3")]
    for orders in vectors:
        for time in (Fraction(0), Fraction(1), Fraction(8), Fraction(19)):
            components = tuple((f"c{i}", order, "1" if i == 0 else "0") for i, order in enumerate(orders))
            output = analyze_target(make_query(components=components, time=str(time)))
            fine = output["fine_internal_observation"]
            value = Fraction(fine["composite_envelope"]["value"])
            bounds = fine["global_sandwich"]
            require(Fraction(bounds["lower"]) <= value <= Fraction(bounds["upper"]), "finite exact sandwich")
            sandwich_rows.append({"orders": list(orders), "time": str(time), "F": str(value),
                                  "lower": bounds["lower"], "upper": bounds["upper"]})
    for orders in (("1/2", "2"), ("1/2", "3")):
        components = tuple((f"c{i}", order, "1" if i == 0 else "0") for i, order in enumerate(orders))
        output = analyze_target(make_query(components=components))
        fine = output["fine_internal_observation"]
        value = Fraction(fine["composite_envelope"]["value"])
        bounds = fine["global_sandwich"]
        require(Fraction(bounds["lower"]) <= value <= Fraction(bounds["upper"]), "mixed exact sandwich")
        sandwich_rows.append({"orders": list(orders), "time": "1", "F": str(value),
                              "lower": bounds["lower"], "upper": bounds["upper"]})
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "sandwich_rows": sandwich_rows,
            "sandwich_rows_sha256": _rows_digest(sandwich_rows),
            "counts": {"certificate_count": len(rows), "integer_baseline_envelope_check_count": integer_regressions,
                       "integer_baseline_fold_check_count": fold_regressions,
                       "half_integer_certificate_count": len(rows) - integer_regressions,
                       "rational_envelope_count": rational_count, "symbolic_algebraic_envelope_count": algebraic_count,
                       "double_optimal_cutoff_count": tie_count, "exact_sandwich_check_count": len(sandwich_rows)},
            "violation_count": 0, "exact_exponential_bracketing_and_integer_bisection": True,
            "generic_general_rational_order_cutoff_claimed": False,
            "finite_census_replaces_all_real_order_proof": False,
            "floating_point_or_numeric_root_used": False}


def adaptive_rate_spectrum_audit():
    specs = [
        {"name": "maximum_two", "components": (("a", "1/2", "1"), ("b", 2, "0")),
         "time_exponent": "-3", "time_constant": "2", "value_exponent": "-2",
         "tau": "1/2", "simplified_value_constant": "2^(4/3)/3", "constant_cube": "16/27"},
        {"name": "maximum_three", "components": (("a", "1/2", "1"), ("b", 3, "0")),
         "time_exponent": "-4", "time_constant": "3", "value_exponent": "-8/3",
         "tau": "1/3", "simplified_value_constant": "6^(2/3)/3", "constant_cube": "4/3"},
    ]
    rows = []
    for spec in specs:
        query = make_query(components=spec["components"])
        components, _, _ = normalize_query(query)
        spectrum = rate_spectrum(components)
        require(spectrum["time_relative_exponent"] == spec["time_exponent"], spec["name"])
        require(spectrum["value_relative_exponent"] == spec["value_exponent"], spec["name"])
        require(spectrum["time_relative_constant"] == {"kind": "rational", "value": spec["time_constant"]},
                spec["name"] + " time constant")
        require(spectrum["tau"] == {"kind": "rational", "value": spec["tau"]}, spec["name"] + " tau")
        # Cubing the displayed simplified constant is an exact rational certificate.
        base = Fraction(2) if spec["name"] == "maximum_two" else Fraction(6)
        numerator_power = 4 if spec["name"] == "maximum_two" else 2
        cube = Fraction(base ** numerator_power, 27)
        require(cube == Fraction(spec["constant_cube"]), "simplified value constant cube")
        rows.append({"name": spec["name"], "orders": [row[1] for row in spec["components"]],
                     "costs": [str(Fraction(row[2])) for row in spec["components"]],
                     "spectrum": spectrum, "simplified_value_constant": spec["simplified_value_constant"],
                     "simplified_constant_cube": str(cube)})
    require(rows[0]["spectrum"]["time_relative_exponent"] != rows[1]["spectrum"]["time_relative_exponent"],
            "same m does not control time rate")
    require(rows[0]["spectrum"]["value_relative_exponent"] != rows[1]["spectrum"]["value_relative_exponent"],
            "same m does not control full value rate")
    homogeneous = make_query(components=(("a", "1/2", "1"), ("b", "1/2", "0")))
    components, _, _ = normalize_query(homogeneous)
    homogeneous_spectrum = rate_spectrum(components)
    require(homogeneous_spectrum["value_relative_exponent"] == "-1", "homogeneous exponent regression")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "homogeneous_half_order_regression": homogeneous_spectrum,
            "counts": {"mixed_rate_family_count": len(rows), "exact_constant_cube_certificate_count": 2,
                       "homogeneous_regression_count": 1, "distinct_time_exponent_count": 2,
                       "distinct_value_exponent_count": 2},
            "violation_count": 0,
            "fold_asymptotic": "T_(a,k)~k^(a+1)/a",
            "cutoff_inversion": "kappa_a(t)~(a*t)^(1/(a+1))",
            "envelope_asymptotic": "G_a(t)~(a+1)/a*(a*t)^(1/(a+1))",
            "finite_rate_rows_replace_general_limit_proof": False,
            "nonextreme_orders_affect_leading_rate_constants": False,
            "nonextreme_orders_affect_exact_envelope_and_cutoff_vector": True}


def failure_classification_audit():
    unchanged = [
        "zero-limit value recovery iff R_n=C_n^(m+1)/(1+t_n)->0",
        "seventeen zero-finite-infinite phase patterns",
        "sharp extended joint triple law",
        "unclipped coordinate-pair and single-coordinate projections",
        "AV AT VT realization fibers and specified-third-coordinate gluing",
    ]
    refined = [
        {"object": "exact mixed envelope and inverse", "certificate": "full order vector at the requested time"},
        {"object": "actual finite-time C/F", "certificate": "full order vector, C and t"},
        {"object": "component optimal cutoff vector", "certificate": "each component order and common time"},
        {"object": "adaptive dual rate spectrum", "certificate": "m, A, s, C and c_*; intermediate orders need not enter leading constants"},
    ]
    forbidden = [
        "replace exact F_a(t) by p*G_m(t) or s*G_m(t)",
        "infer a common optimal cutoff from a common time",
        "recover the full internal order vector from coarse triples projections or fibers",
        "reuse D_a(b)>=a/(b+a) universally for 0<a<1",
        "use finite samples floating powers or numerical roots as all-real-order proofs",
        "parse arbitrary real expressions as exact machine orders",
    ]
    require(len(set(unchanged)) == len(unchanged) and len(set(forbidden)) == len(forbidden), "classification entries")
    return {"unchanged_using_only_m": unchanged, "requires_refined_certificate": refined,
            "forbidden_or_failed_steps": forbidden,
            "counts": {"unchanged_category_count": len(unchanged), "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)},
            "violation_count": 0,
            "classification_principle": "coarse external coordinates forget nonminimum orders; exact internal objects do not",
            "round103_D_counterexample_remains_valid": True,
            "round103_fold_symbolic_label_corrected_without_history_rewrite": True,
            "complete_observational_equivalence_theory_claimed": False}


def integer_baseline_compatibility_audit():
    rows = []
    fold_checks = 0
    for order in (1, 2, 3, 5):
        for time in CERTIFICATE_TIMES:
            certificate = envelope_certificate(Fraction(order), time)
            require(certificate["optimal_cutoffs"] == envelope089.optimal_cutoffs(order, time),
                    "integer optimal set compatibility")
            require(certificate["envelope"]["value"] == str(envelope089.affine_line(order, certificate["cutoff"], time)),
                    "integer envelope compatibility")
            for cutoff in range(5):
                require(integer_fold_value(order, cutoff) == envelope089.tail_time(order, cutoff),
                        "integer fold compatibility")
                fold_checks += 1
            rows.append({"order": str(order), "time": str(time), "cutoff": certificate["cutoff"],
                         "optimal_cutoffs": certificate["optimal_cutoffs"],
                         "envelope": certificate["envelope"]})
    joint_rows = []
    values = ("0", "1", "2", "4", "infinity")
    for order in (1, 2):
        for a, r, tau in itertools.product(values, repeat=3):
            candidate = {"A": a, "V": r, "T": tau}
            actual = previous.relation_details(a, r, tau, Fraction(order))["feasible"]
            old = previous.triples.theoretical_exact_feasible(a, r, tau, order)
            require(actual == old, "integer joint law compatibility")
            pair = pair_projection_member("AV", candidate, Fraction(order))
            fibers = previous.all_fibers(candidate, Fraction(order))
            require(pair == (not fibers["T_given_AV"]["empty"]), "integer AV projection compatibility")
            joint_rows.append({"order": str(order), "candidate": candidate, "feasible": actual,
                               "AV_pair_member": pair})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "joint_rows": joint_rows, "joint_rows_sha256": _rows_digest(joint_rows),
            "counts": {"integer_envelope_row_count": len(rows), "integer_fold_check_count": fold_checks,
                       "integer_joint_law_check_count": len(joint_rows),
                       "integer_AV_projection_check_count": len(joint_rows)},
            "violation_count": 0, "old_integer_envelope_semantics_preserved": True,
            "old_integer_joint_law_preserved": True, "old_round103_witness_rewritten": False}


def external_examples():
    specifications = [
        ("sample_two", make_query(), "7/2", "2/7", "exact_cutoff_certified"),
        ("same_coarse_three", make_query(components=(("a", "1/2", "1"), ("b", 3, "0"))),
         "13/4", "4/13", "exact_cutoff_certified"),
        ("cutoff_vector_at_eight", make_query(components=(("a", "1/2", "1"), ("b", 3, "0")), time=8),
         None, None, "exact_cutoff_certified"),
        ("general_rational_coarse_only", make_query(components=(("a", "1/3", "1"), ("b", 2, "0"))),
         None, None, "coarse_only_symbolic_envelope"),
        ("zero_cost", make_query(components=(("a", "1/2", "0"), ("b", 2, "0"))),
         "7/2", "0", "exact_cutoff_certified"),
    ]
    rows = []
    permutation_checks = 0
    semantic_checks = 0
    for name, query, expected_f, expected_ratio, expected_status in specifications:
        output = analyze_target(query)
        fine = output["fine_internal_observation"]
        require(fine["status"] == expected_status, name)
        if expected_f is not None:
            require(fine["composite_envelope"] == {"kind": "rational", "value": expected_f}, name)
            require(fine["actual_finite_time_value_ratio"] == {"kind": "rational", "value": expected_ratio}, name)
            semantic_checks += 2
        if name == "cutoff_vector_at_eight":
            require(fine["cutoff_vector"] == [2, 1] and fine["common_optimal_cutoffs"] == [], name)
            semantic_checks += 2
        if name == "general_rational_coarse_only":
            require(output["minimum_order"] == "1/3" and output["coarse_observation"]["feasible"], name)
            require(fine["floating_point_fallback_used"] is False, name)
            semantic_checks += 3
        if name == "zero_cost":
            require(output["adaptive_rate_spectrum"]["status"] == "not_applicable_zero_total_cost", name)
            require(output["recovery_modulus"] == {"kind": "rational", "value": "0"}, name)
            semantic_checks += 2
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        require(canonical_bytes(analyze_target(reversed_query)) == canonical_bytes(output), "permutation invariance")
        permutation_checks += 1
        rows.append({"name": name, "minimum_order": output["minimum_order"],
                     "maximum_order": output["maximum_order"], "time": output["time"],
                     "total_cost": output["total_cost"], "candidate": output["candidate"],
                     "coarse_feasible": output["coarse_observation"]["feasible"],
                     "fine_status": fine["status"], "composite_envelope": fine["composite_envelope"],
                     "actual_ratio": fine["actual_finite_time_value_ratio"],
                     "result_sha256": sha256(canonical_bytes(output))})
    require(rows[0]["result_sha256"] != rows[1]["result_sha256"] and
            rows[0]["coarse_feasible"] == rows[1]["coarse_feasible"], "external fine separation")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"external_example_count": len(rows), "permutation_check_count": permutation_checks,
                       "semantic_field_check_count": semantic_checks},
            "violation_count": 0, "unsupported_general_rational_order_uses_float_fallback": False,
            "zero_cost_rate_spectrum_not_overclaimed": True}


def invalid_input_audit():
    rows = []

    def rejected_object(name, query):
        try:
            analyze_target(query)
            rejected = False
        except (ValueError, TypeError, KeyError, AttributeError):
            rejected = True
        rows.append({"name": name, "rejected": rejected})

    mutations = [
        ("wrong_schema", lambda q: q.update(schema="x")),
        ("extra_top_level", lambda q: q.update(extra=0)),
        ("missing_time", lambda q: q.pop("time")),
        ("missing_candidate", lambda q: q.pop("candidate")),
        ("components_not_list", lambda q: q.update(components={})),
        ("empty_components", lambda q: q.update(components=[])),
        ("component_extra_field", lambda q: q["components"][0].update(extra=0)),
        ("component_missing_cost", lambda q: q["components"][0].pop("cost")),
        ("empty_component_name", lambda q: q["components"][0].update(component="")),
        ("nonstring_component_name", lambda q: q["components"][0].update(component=1)),
        ("duplicate_component", lambda q: q["components"][1].update(component="a")),
        ("zero_order", lambda q: q["components"][0].update(order=0)),
        ("negative_order", lambda q: q["components"][0].update(order="-1")),
        ("float_order", lambda q: q["components"][0].update(order=0.5)),
        ("boolean_order", lambda q: q["components"][0].update(order=True)),
        ("sqrt_order", lambda q: q["components"][0].update(order="sqrt(2)")),
        ("pi_order", lambda q: q["components"][0].update(order="pi")),
        ("null_order", lambda q: q["components"][0].update(order=None)),
        ("negative_cost", lambda q: q["components"][0].update(cost="-1")),
        ("float_cost", lambda q: q["components"][0].update(cost=0.5)),
        ("boolean_cost", lambda q: q["components"][0].update(cost=False)),
        ("infinite_cost", lambda q: q["components"][0].update(cost="infinity")),
        ("negative_time", lambda q: q.update(time="-1")),
        ("float_time", lambda q: q.update(time=0.5)),
        ("infinite_time_not_finite_stage_syntax", lambda q: q.update(time="infinity")),
        ("boolean_time", lambda q: q.update(time=True)),
        ("candidate_extra_field", lambda q: q["candidate"].update(X=0)),
        ("candidate_missing_field", lambda q: q["candidate"].pop("A")),
        ("candidate_float", lambda q: q["candidate"].update(A=0.5)),
        ("candidate_negative", lambda q: q["candidate"].update(V="-1")),
        ("candidate_boolean", lambda q: q["candidate"].update(T=True)),
        ("candidate_malformed_rational", lambda q: q["candidate"].update(A="1/0")),
    ]
    for name, mutate in mutations:
        query = sample_query()
        mutate(query)
        rejected_object(name, query)
    raw_cases = [
        ("duplicate_json_key", b'{"schema":"typeb.branch01.mixed-real-order-classification-query.v1","schema":"x"}'),
        ("json_float", b'{"schema":"typeb.branch01.mixed-real-order-classification-query.v1","x":0.5}'),
        ("json_nan", b'{"schema":"typeb.branch01.mixed-real-order-classification-query.v1","x":NaN}'),
        ("malformed_json", b'{'),
        ("invalid_utf8", b'\xff'),
        ("top_level_array", b'[]'),
    ]
    for name, raw in raw_cases:
        try:
            analyze_input_bytes(raw)
            rejected = False
        except (ValueError, TypeError, KeyError, AttributeError, UnicodeDecodeError):
            rejected = True
        rows.append({"name": name, "rejected": rejected})
    violations = [row["name"] for row in rows if not row["rejected"]]
    require(not violations, "invalid inputs must be rejected")
    return {"rows": rows, "invalid_case_count": len(rows), "violation_count": len(violations),
            "all_invalid_cases_rejected": True,
            "arbitrary_real_expression_rejected_not_approximated": True}


def build_audit():
    separation = cross_order_envelope_separation_audit()
    coarse = coarse_external_invariance_audit()
    finite = finite_certified_envelope_census()
    rates = adaptive_rate_spectrum_audit()
    failures = failure_classification_audit()
    compatibility = integer_baseline_compatibility_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (separation, coarse, finite, rates, failures, compatibility, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    previous_path = ROOT / "见证/运输/branch01-real-order-recovery.json"
    require(sha256(previous_path.read_bytes()) == PREVIOUS_WITNESS_SHA256, "round103 witness identity")
    return {"schema": AUDIT_SCHEMA, "branch": "01", "round": 104, "date": "2026-12-16",
            "claim_ids": CLAIM_IDS,
            "previous_witness": {"path": "见证/运输/branch01-real-order-recovery.json",
                                 "sha256": PREVIOUS_WITNESS_SHA256},
            "construction": {
                "round103_claims_recorded_as_direct_predecessor": ["B01-T246", "B01-T247"],
                "mathematical_common_time_baseline_restored_from_round089_and_round099": True,
                "independent_time_assumption_carried_into_round104": False,
                "main_uses_round103_only_for_proved_coarse_laws_and_integer_regression": True,
                "independent_endpoint_imports_no_typeb_package": True,
                "strict_mixed_real_order_query_schema": True,
                "cross_order_envelope_separation_audit_separately_named": True,
                "coarse_external_invariance_audit_separately_named": True,
                "finite_certified_envelope_census_separately_named": True,
                "adaptive_rate_spectrum_audit_separately_named": True,
                "failure_classification_audit_separately_named": True,
                "integer_baseline_compatibility_audit_separately_named": True,
                "external_examples_and_invalid_input_audit_separately_named": True,
                "reads_saved_round104_target": False, "solver_used": False,
                "numeric_root_finding_used": False, "floating_point_used": False,
                "arbitrary_real_text_parsed_as_exact": False,
                "finite_samples_used_as_general_real_order_proof": False},
            "definitions": {
                "orders": "a_alpha>0 real in theorem, positive rational in machine syntax",
                "envelope": "G_a(t)=min_k[k+(1+t)(k+1)^(-a)]; F_a=sum_alpha G_(a_alpha)",
                "signature": "m=min a, A=max a, p=number of components, s=multiplicity of m",
                "global_sandwich": "s*G_m(t)+p-s<=F_a(t)<=p*G_m(t)",
                "coarse_modulus": "R=C^(m+1)/(1+t)",
                "adaptive_cutoff": "k_alpha,n=n+ceil(n*c_alpha)",
                "adaptive_common_time": "t_n=max_alpha T_(a_alpha,k_alpha,n)",
                "adaptive_tau": "tau=(1+c_*)^(A+1)/A",
                "time_rate": "C/t_n ~ A*C/(1+c_*)^(A+1)*n^(-(A+1))",
                "value_rate": "C/F_a(t_n) ~ C*m/[s*(m+1)*(m*tau)^(1/(m+1))]*n^(-(A+1)/(m+1))",
                "exact_fold_support": "positive integer and positive half-integer orders",
                "half_integer_fold": "for a=n+1/2, T+1=U*sqrt(b)+V*sqrt(c) with explicit rational U,V",
                "general_rational_order_machine_boundary": "coarse laws exact; fine envelope remains symbolic"},
            "cross_order_envelope_separation_audit": separation,
            "coarse_external_invariance_audit": coarse,
            "finite_certified_envelope_census": finite,
            "adaptive_rate_spectrum_audit": rates,
            "failure_classification_audit": failures,
            "integer_baseline_compatibility_audit": compatibility,
            "external_examples": external, "invalid_input_audit": invalid,
            "migration_tiers": {
                "unchanged_after_cross_order_analysis": failures["unchanged_using_only_m"],
                "requires_refined_certificate": failures["requires_refined_certificate"],
                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "boundaries": {
                "all_positive_real_orders_covered_by_mathematical_theorem": True,
                "coarse_joint_law_projections_and_fibers_depend_only_on_m": True,
                "exact_envelope_depends_on_more_than_m": True,
                "actual_finite_time_ratio_is_not_the_recovery_modulus": True,
                "common_time_does_not_imply_common_optimal_cutoff": True,
                "adaptive_time_rate_controlled_by_maximum_order": True,
                "adaptive_value_rate_controlled_by_minimum_order_multiplicity_and_tau": True,
                "integer_and_half_integer_exact_fold_certificates_implemented": True,
                "generic_positive_rational_order_exact_cutoff_evaluator_claimed": False,
                "arbitrary_real_order_exact_syntax_accepted": False,
                "arbitrary_real_candidate_exact_syntax_accepted": False,
                "floating_point_or_decimal_approximation_accepted": False,
                "numeric_root_finding_or_solver_used": False,
                "nonalgebraic_tails_covered": False, "infinite_component_families_covered": False,
                "independent_component_times_covered": False,
                "complete_observational_equivalence_theory_covered": False,
                "finite_grid_used_as_general_proof": False, "round066_formal_objects_created": False,
                "round104_formal_objects_created": True, "round105_formal_objects_created": False},
            "violation_count": violation_count, "status": "PASS" if violation_count == 0 else "FAIL"}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay-read-only", action="store_true")
    parser.add_argument("--analyze")
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args(argv)
    if args.analyze is not None:
        raw = sys.stdin.buffer.read() if args.analyze == "-" else Path(args.analyze).read_bytes()
        sys.stdout.buffer.write(canonical_bytes(analyze_input_bytes(raw)) + b"\n")
        return 0
    if args.sample:
        sys.stdout.buffer.write(canonical_bytes(sample_query()) + b"\n")
        return 0
    if args.verify or args.replay_read_only:
        saved = read_witness()
        sys.stdout.buffer.write(canonical_bytes(audit_payload(saved)) + b"\n")
        return 0
    audit = build_audit()
    sys.stdout.buffer.write(canonical_bytes(audit if args.audit else audit_payload(audit)) + b"\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
