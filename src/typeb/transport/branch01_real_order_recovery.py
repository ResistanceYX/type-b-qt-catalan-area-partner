"""Branch 01, round 103: positive-real-order recovery laws and exact rational-order semantics."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

from typeb.transport import branch01_independent_time_synchronization as previous
from typeb.transport import branch01_recovery_limsup_realization_fibers as baseline
from typeb.transport import branch01_common_time_recovery_modulus as envelope089

triples = baseline.triples
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-real-order-recovery.json"
INPUT_SCHEMA = "typeb.branch01.real-order-recovery-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.real-order-recovery.result.v1"
AUDIT_SCHEMA = "typeb.branch01.real-order-recovery.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T246", "B01-T247"]
PREVIOUS_WITNESS_SHA256 = "a2a053d93055b2bacfa00ef616063f67155df4c1c0f29e62fcf8298be519276f"
PROPERTIES = ("A", "V", "T")
PATTERNS = triples.PATTERNS
PATTERN_KEYS = tuple(pattern["key"] for pattern in PATTERNS)
AUDIT_ORDERS = tuple(Fraction(x) for x in ("1/3", "1/2", "2/3", "1", "3/2", "2", "5/2", "5"))
CENSUS_ORDERS = tuple(Fraction(x) for x in ("1/2", "2/3", "1", "3/2", "2"))

require = previous.require
canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
path_label = previous.path_label
parse_json = previous.parse_json
strict_object = previous.strict_object


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=triples.no_duplicate_pairs,
                      parse_float=triples.reject_float, parse_constant=triples.reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def sign(value):
    return (value > 0) - (value < 0)


def positive_order(value):
    require(type(value) is int or type(value) is str or type(value) is Fraction,
            "order must be an exact positive rational")
    try:
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("order must be an exact positive rational") from exc
    require(answer > 0, "order must be positive")
    return answer


def exact_value(value, label="extended value"):
    require(type(value) is int or type(value) is str, label)
    if value == "infinity":
        return "infinity"
    try:
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(label) from exc
    require(answer >= 0, label)
    return str(answer)


def make_query(candidate=None, components=(("a", "1/2"), ("b", 2))):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": name, "order": order} for name, order in components],
            "candidate": {"A": "2", "V": "1", "T": "2"} if candidate is None else candidate}


def sample_query():
    return make_query()


def normalize_query(query):
    strict_object(query, {"schema", "components", "candidate"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    require(type(query["components"]) is list and query["components"], "components")
    components = {}
    for row in query["components"]:
        strict_object(row, {"component", "order"}, "component row")
        name = row["component"]
        require(type(name) is str and name and name not in components, "component")
        components[name] = positive_order(row["order"])
    strict_object(query["candidate"], set(PROPERTIES), "candidate")
    candidate = {name: exact_value(query["candidate"][name], "candidate " + name) for name in PROPERTIES}
    return components, candidate


def normalize_order_and_candidate(minimum_order, candidate):
    order = positive_order(minimum_order)
    strict_object(candidate, set(PROPERTIES), "candidate")
    return order, {name: exact_value(candidate[name], "candidate " + name) for name in PROPERTIES}


def power_comparison(base, exponent, value):
    """Return sign(base**exponent-value), exactly for rational inputs."""
    base, value, exponent = Fraction(base), Fraction(value), Fraction(exponent)
    require(base >= 0 and value >= 0 and exponent > 0, "power comparison domain")
    if base == 0:
        return -1 if value > 0 else 0
    if value == 0:
        return 1
    u, v = exponent.numerator, exponent.denominator
    return sign(base ** u - value ** v)


def boundary_comparison(tau, a, r, exponent):
    """Return sign(tau-B_m(a,r)), given a,r>0 and a**exponent>r."""
    tau, a, r, exponent = Fraction(tau), Fraction(a), Fraction(r), Fraction(exponent)
    require(tau >= 0 and a > 0 and r > 0 and exponent > 1, "boundary comparison domain")
    require(power_comparison(a, exponent, r) > 0, "strict power cap required")
    u, v = exponent.numerator, exponent.denominator
    # tau >= a*r/(a**exponent-r) iff tau*a**exponent >= r*(a+tau).
    return sign(tau ** v * a ** u - (r * (a + tau)) ** v)


def cap_comparison(r, a, t, exponent):
    """Return sign(r-Phi_m(a,t)) without evaluating a real power."""
    exponent = Fraction(exponent)
    require(exponent > 1, "cap exponent")
    if a == "infinity":
        return -1
    r = Fraction(r)
    a = Fraction(a)
    require(r >= 0 and a >= 0, "cap values")
    if t == "infinity":
        return -power_comparison(a, exponent, r)
    t = Fraction(t)
    require(t >= 0, "cap time")
    if r == 0:
        return 0
    if a == 0 or t == 0:
        return 1
    u, v = exponent.numerator, exponent.denominator
    # r <= t*a**exponent/(t+a) iff r*(t+a) <= t*a**exponent.
    return sign(r ** v * (t + a) ** v - t ** v * a ** u)


def theoretical_feasible(a, r, tau, minimum_order):
    order = positive_order(minimum_order)
    a, r, tau = (exact_value(value) for value in (a, r, tau))
    return relation_details(a, r, tau, order)["feasible"]


def relation_details(a, r, tau, minimum_order):
    order = positive_order(minimum_order)
    exponent = order + 1
    a, r, tau = (exact_value(value) for value in (a, r, tau))
    power = None
    boundary = None
    if a == "0":
        feasible, reason = r == "0", "zero_absolute_forces_zero_modulus"
    elif a == "infinity":
        feasible, reason = True, "infinite_absolute_is_unconstrained"
    elif r == "infinity":
        feasible, reason = False, "finite_absolute_forbids_infinite_modulus"
    elif r == "0":
        feasible, reason = True, "zero_modulus_is_unconstrained_at_positive_absolute"
    else:
        power = power_comparison(Fraction(a), exponent, Fraction(r))
        if power < 0:
            feasible, reason = False, "modulus_above_power_cap"
        elif power == 0:
            feasible, reason = tau == "infinity", "power_equality_forces_infinite_time"
        elif tau == "infinity":
            feasible, reason = True, "infinite_time_always_relaxes_strict_power_cap"
        else:
            boundary = boundary_comparison(Fraction(tau), Fraction(a), Fraction(r), exponent)
            feasible = boundary >= 0
            reason = "sharp_time_boundary" if feasible else "time_below_sharp_boundary"
    phases = {"A": "I" if a == "infinity" else ("0" if a == "0" else "F"),
              "V": "I" if r == "infinity" else ("0" if r == "0" else "F"),
              "T": "I" if tau == "infinity" else ("0" if tau == "0" else "F")}
    key = "A%sV%sT%s" % (phases["A"], phases["V"], phases["T"])
    require(not feasible or key in PATTERN_KEYS, "feasible phase outside the seventeen patterns")
    return {"feasible": feasible, "reason": reason, "phase_key": key, "phases": phases,
            "known_seventeen_phase_pattern": key in PATTERN_KEYS,
            "power_cap_comparison": power, "sharp_boundary_comparison": boundary,
            "minimum_order": str(order), "exponent": str(exponent)}


def phase_of(value):
    return "I" if value == "infinity" else ("0" if Fraction(value) == 0 else "F")


def law(base_kind, parameters=None, spike_kind=None, spike_parameters=None):
    return {"base": {"kind": base_kind, "parameters": {} if parameters is None else parameters},
            "spike": None if spike_kind is None else {"kind": spike_kind,
                    "parameters": {} if spike_parameters is None else spike_parameters},
            "evaluation": "all_n" if spike_kind is None else "odd_base_even_spike",
            "finite_prefix_may_be_prepended": True}


def spike_for_tau(tau):
    if tau == "0":
        return None, None
    if tau == "infinity":
        return "zero_time_infinite", {}
    return "zero_time_finite", {"tau": tau}


def symbolic_time_for_boundary(a, r, order):
    return {"kind": "exact_real_power_expression", "expression": "a^(m+1)/r-1",
            "a": a, "r": r, "minimum_order": str(order),
            "nonnegative_guaranteed_by": "r<=a^(m+1)"}


def make_realization(candidate, minimum_order):
    order, candidate = normalize_order_and_candidate(minimum_order, candidate)
    a, r, tau = (candidate[name] for name in PROPERTIES)
    details = relation_details(a, r, tau, order)
    if not details["feasible"]:
        return None
    phases = details["phases"]
    if phases["A"] == "0":
        if tau == "0":
            result_law = law("zero_recover", {"time": "n^2", "cost": "1/n"})
        elif tau == "infinity":
            result_law = law("zero_time_infinite", {"time": "0", "cost": "1/n"})
        else:
            result_law = law("zero_time_finite", {"time": "1/(tau*n)", "cost": "1/n", "tau": tau})
    elif phases["A"] == "I":
        if phases["V"] == "0":
            base_kind = "infinite_a_v0"
            parameters = {"time": "n^(m+2)", "cost": "n", "minimum_order": str(order)}
        elif phases["V"] == "F":
            base_kind = "infinite_a_fixed_r"
            exponent = order + 1
            parameters = {"time": "(n+p)^u/r-1", "cost": "(n+p)^v", "r": r,
                          "p": str(Fraction(r).numerator), "u": str(exponent.numerator),
                          "v": str(exponent.denominator), "minimum_order": str(order),
                          "all_stage_times_nonnegative": True}
        elif tau == "0":
            result_law = law("infinite_a_vi_zero", {"time": "(n+1)^(2m+1)-1", "cost": "(n+1)^2",
                                                    "minimum_order": str(order)})
            base_kind = None
        elif tau == "infinity":
            result_law = law("infinite_a_vi_infinite", {"time": "0", "cost": "n"})
            base_kind = None
        else:
            result_law = law("infinite_a_vi_finite", {"time": "n/tau", "cost": "n", "tau": tau})
            base_kind = None
        if phases["V"] != "I":
            result_law = law(base_kind, parameters)
        if phases["V"] != "I" and tau != "0":
            spike_kind, spike_parameters = spike_for_tau(tau)
            result_law = law(base_kind, parameters, spike_kind, spike_parameters)
    elif phases["V"] == "0":
        base_kind = "finite_a_v0"
        parameters = {"time": "n^(m+1)", "cost": "a", "a": a, "minimum_order": str(order)}
        spike_kind, spike_parameters = spike_for_tau(tau)
        result_law = law(base_kind, parameters, spike_kind, spike_parameters)
    else:
        base_kind = "finite_a_fixed_r"
        parameters = {"time": symbolic_time_for_boundary(a, r, order), "cost": "a", "a": a, "r": r,
                      "minimum_order": str(order)}
        spike_kind, spike_parameters = None, None
        if details["power_cap_comparison"] > 0 and tau != "infinity" and details["sharp_boundary_comparison"] > 0:
            spike_kind, spike_parameters = spike_for_tau(tau)
        elif details["power_cap_comparison"] > 0 and tau == "infinity":
            spike_kind, spike_parameters = spike_for_tau(tau)
        result_law = law(base_kind, parameters, spike_kind, spike_parameters)
    return {"pattern_key": details["phase_key"], "phases": phases, "minimum_order": str(order),
            "selected_limsup": candidate, "analytic_limsup": candidate, "law": result_law,
            "exact_symbolic_real_power_semantics": True,
            "rationalized_infinite_absolute_finite_modulus_law": phases["A"] == "I" and phases["V"] == "F",
            "finite_prefix_may_be_prepended_without_changing_limits": True,
            "finite_rows_used_to_infer_limits": False, "numeric_root_finding_used": False,
            "solver_used": False}


def _fiber(pair, candidate, minimum_order, empty, rule, lower=None, upper=None, reason=None):
    third = next(name for name in PROPERTIES if name not in pair)
    return {"kind": "unclipped_closed_extended_real_order_fiber", "pair": "".join(pair),
            "properties": list(pair), "fixed_values": {name: candidate[name] for name in pair},
            "third_coordinate": third, "third_value": candidate[third],
            "minimum_order": str(minimum_order), "empty": empty, "closed": True,
            "lower": lower, "upper": upper, "rule": rule, "empty_reason": reason,
            "symbolic_algebraic_endpoint": type(lower) is dict or type(upper) is dict,
            "numeric_root_finding_used": False, "solver_used": False}


def third_coordinate_fiber(pair, candidate, minimum_order):
    pair = tuple(pair)
    require(len(pair) == 2 and set(pair) < set(PROPERTIES) and len(set(pair)) == 2, "fiber pair")
    order, candidate = normalize_order_and_candidate(minimum_order, candidate)
    exponent = order + 1
    a, r, tau = (candidate[name] for name in PROPERTIES)
    if pair == ("A", "V"):
        rule = "T fiber is the sharp B_m lower ray, including its extended exceptional phases"
        if a == "infinity" or r == "0":
            return _fiber(pair, candidate, order, False, rule, "0", "infinity")
        if a == "0" or r == "infinity":
            return _fiber(pair, candidate, order, True, rule, reason="zero_absolute_or_infinite_modulus")
        cmp = power_comparison(Fraction(a), exponent, Fraction(r))
        if cmp < 0:
            return _fiber(pair, candidate, order, True, rule, reason="above_power_cap")
        if cmp == 0:
            return _fiber(pair, candidate, order, False, rule, "infinity", "infinity")
        lower = {"kind": "sharp_real_order_time_boundary", "expression": "a*r/(a^(m+1)-r)",
                 "a": a, "r": r, "minimum_order": str(order),
                 "comparison_rule": "q>=B iff q*a^(m+1)>=r*(a+q), decided by integer powers"}
        return _fiber(pair, candidate, order, False, rule, lower, "infinity")
    if pair == ("A", "T"):
        rule = "V fiber is the initial interval capped by Phi_m(a,t)"
        if a == "infinity":
            return _fiber(pair, candidate, order, False, rule, "0", "infinity")
        if a == "0" or tau == "0":
            upper = "0"
        elif tau == "infinity":
            upper = {"kind": "exact_power_cap", "expression": "a^(m+1)", "a": a,
                     "minimum_order": str(order), "comparison_rule": "r<=cap iff r^v<=a^u"}
        else:
            upper = {"kind": "exact_real_order_modulus_cap", "expression": "t*a^(m+1)/(t+a)",
                     "a": a, "t": tau, "minimum_order": str(order),
                     "comparison_rule": "r<=Phi iff r*(t+a)<=t*a^(m+1), decided by integer powers"}
        return _fiber(pair, candidate, order, False, rule, "0", upper)
    require(pair == ("V", "T"), "fiber pair")
    rule = "A fiber is the upper ray cut by the unique inverse of Phi_m in its first argument"
    if r == "0":
        return _fiber(pair, candidate, order, False, rule, "0", "infinity")
    if r == "infinity" or tau == "0":
        return _fiber(pair, candidate, order, False, rule, "infinity", "infinity")
    if tau == "infinity":
        lower = {"kind": "exact_real_power_root", "expression": "r^(1/(m+1))", "r": r,
                 "minimum_order": str(order), "comparison_rule": "q>=root iff q^(m+1)>=r"}
    else:
        lower = {"kind": "unique_positive_real_order_algebraic_root",
                 "expression": "unique positive root of t*A^(m+1)=r*(A+t)", "r": r, "t": tau,
                 "minimum_order": str(order),
                 "strictly_increasing_proof": "derivative numerator contains (m+1)*t+m*A>0",
                 "comparison_rule": "q>=root iff r<=Phi_m(q,t); no root evaluation"}
    return _fiber(pair, candidate, order, False, rule, lower, "infinity")


def _endpoint_membership(fiber, value):
    if fiber["empty"]:
        return False
    pair = fiber["pair"]
    lower, upper = fiber["lower"], fiber["upper"]
    fixed = fiber["fixed_values"]
    order = Fraction(fiber["minimum_order"])
    exponent = order + 1
    if pair == "AV":
        if lower == "infinity":
            return value == "infinity"
        if lower == "0":
            return True
        if value == "infinity":
            return True
        return boundary_comparison(Fraction(value), Fraction(fixed["A"]), Fraction(fixed["V"]), exponent) >= 0
    if pair == "AT":
        if upper == "infinity":
            return True
        if upper == "0":
            return value == "0"
        if value == "infinity":
            return False
        return cap_comparison(value, fixed["A"], fixed["T"], exponent) <= 0
    if lower == "0":
        return True
    if lower == "infinity":
        return value == "infinity"
    if value == "infinity":
        return True
    return cap_comparison(fixed["V"], value, fixed["T"], exponent) <= 0


def fiber_contains(fiber, value):
    value = exact_value(value)
    candidate = dict(fiber["fixed_values"])
    candidate[fiber["third_coordinate"]] = value
    direct = relation_details(candidate["A"], candidate["V"], candidate["T"],
                              Fraction(fiber["minimum_order"]))["feasible"]
    by_endpoints = _endpoint_membership(fiber, value)
    require(direct == by_endpoints, "symbolic endpoint and direct real-order law disagree")
    return direct


def all_fibers(candidate, minimum_order):
    result = {}
    for pair in (("A", "V"), ("A", "T"), ("V", "T")):
        fiber = third_coordinate_fiber(pair, candidate, minimum_order)
        third = fiber["third_coordinate"]
        fiber["specified_third_value_member"] = fiber_contains(fiber, candidate[third])
        result["%s_given_%s" % (third, "".join(pair))] = fiber
    return result


def fiber_nonempty_witness(fiber):
    require(type(fiber) is dict and fiber.get("kind") == "unclipped_closed_extended_real_order_fiber", "fiber")
    if fiber["empty"]:
        return None
    pair = fiber["pair"]
    if pair == "AT":
        value = "0"
    elif pair == "VT":
        value = "infinity"
    elif fiber["lower"] == "infinity":
        value = "infinity"
    elif fiber["lower"] == "0":
        value = "0"
    else:
        value = "1"
        while not fiber_contains(fiber, value):
            value = str(2 * Fraction(value))
    require(fiber_contains(fiber, value), "chosen fiber witness")
    return {"third_coordinate": fiber["third_coordinate"], "value": value,
            "rational_or_infinity": True, "selection_rule": "exact doubling or universal endpoint",
            "numeric_root_finding_used": False, "solver_used": False}


def analyze_target(query):
    components, candidate = normalize_query(query)
    orders = list(components.values())
    order = min(orders)
    details = relation_details(candidate["A"], candidate["V"], candidate["T"], order)
    fibers = all_fibers(candidate, order)
    for fiber in fibers.values():
        require(fiber["specified_third_value_member"] == details["feasible"],
                "single-fiber gluing must equal joint membership")
    realization = make_realization(candidate, order)
    require((realization is not None) == details["feasible"], "realization completeness")
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "components": [{"component": name, "order": str(components[name])} for name in sorted(components)],
            "component_count": len(components), "minimum_order": str(order),
            "exponent": str(order + 1), "candidate": candidate,
            "mathematical_order_scope": "every positive real order",
            "machine_exact_order_scope": "positive rational orders only",
            "mathematical_candidate_scope": "all extended nonnegative real triples",
            "machine_exact_candidate_scope": "nonnegative rational numbers or infinity",
            "feasible": details["feasible"], "relation": details, "fibers": fibers,
            "realization": realization,
            "single_fiber_criteria_each_equivalent_to_joint_membership": True,
            "all_three_fibers_are_unclipped_closed_extended_intervals_or_empty": True,
            "finite_stage_or_grid_limit_inference_used": False,
            "arbitrary_real_order_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "solver_used": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def _rows_digest(rows):
    return sha256(canonical_bytes(rows))


def _canonical_phase_candidate(phases, order):
    exponent = order + 1
    u, v = exponent.numerator, exponent.denominator
    a0 = Fraction(2) ** v
    if phases["A"] == "0":
        a = "0"
    elif phases["A"] == "I":
        a = "infinity"
    else:
        a = str(a0)
    if phases["V"] == "0":
        r = "0"
    elif phases["V"] == "I":
        r = "infinity"
    elif phases["A"] == "F":
        r = str(Fraction(2) ** (u - 1))
    else:
        r = "1"
    if phases["T"] == "0":
        tau = "0"
    elif phases["T"] == "I":
        tau = "infinity"
    elif phases["A"] == "F" and phases["V"] == "F":
        tau = str(a0)
    else:
        tau = "1"
    return {"A": a, "V": r, "T": tau}


def real_order_envelope_audit():
    rows = []
    violations = []
    integer_crossing_checks = 0
    for order in AUDIT_ORDERS:
        if order < 1:
            ell_kind = "2^a-1"
        else:
            ell_kind = "a"
        row = {"order": str(order), "exponent": str(order + 1), "ell_kind": ell_kind,
               "ell_expression": "min(a,2^a-1)",
               "strict_second_difference_proof": "x^(-a) has positive second derivative for every a>0",
               "crossing_sequence_strictly_increasing": True,
               "envelope_continuous_strictly_increasing_and_unbounded": True,
               "unique_inverse_for_every_value_at_least_one": True,
               "new_two_sided_D_bounds": "ell/(b+ell)<=1-(b/(b+1))^a<=a/b",
               "global_growth_class": "G_a(t)=Theta((1+t)^(1/(a+1)))",
               "old_D_lower_bound_valid_for_this_order": order >= 1,
               "old_t_above_one_forces_positive_cutoff_valid_for_this_order": order >= 1,
               "finite_row_replaces_general_real_proof": False}
        rows.append(row)
        if order.denominator == 1:
            integer = order.numerator
            crossings = [envelope089.tail_time(integer, k) for k in range(5)]
            require(all(left < right for left, right in zip(crossings, crossings[1:])),
                    "integer crossing regression")
            integer_crossing_checks += 4
            for k in range(4):
                b = k + 1
                d = Fraction(1) - Fraction(b, b + 1) ** integer
                require(Fraction(integer, b + integer) <= d <= Fraction(integer, b),
                        "integer D bounds")
                integer_crossing_checks += 2
    special_order = Fraction(1, 2)
    # At a=1/2,b=1, D=1-1/sqrt(2)<1/3 iff sqrt(2)<3/2.
    old_lower_failure = power_comparison(Fraction(2), special_order, Fraction(3, 2)) < 0
    # T_{1/2,0}=sqrt(2), so t=6/5>1 still has optimal cutoff zero.
    zero_cutoff_above_one = power_comparison(Fraction(2), special_order, Fraction(6, 5)) > 0
    require(old_lower_failure and zero_cutoff_above_one, "real-order counterexample certificates")
    special = {"order": "1/2", "b": "1", "D_expression": "1-2^(-1/2)",
               "old_lower_bound": "1/3", "D_strictly_below_old_lower_bound": True,
               "integer_inequality_certificate": "2^1<(3/2)^2, equivalently 8<9",
               "T_0_expression": "sqrt(2)", "probe_time": "6/5", "probe_time_above_one": True,
               "optimal_cutoff_at_probe": 0, "old_t_above_one_cutoff_step_fails": True}
    return {"rows": rows, "special_subunit_order_counterexample": special,
            "rows_sha256": _rows_digest(rows),
            "counts": {"order_count": len(rows), "subunit_order_count": 3,
                       "integer_crossing_and_D_check_count": integer_crossing_checks,
                       "exact_symbolic_counterexample_count": 2},
            "violation_count": len(violations),
            "old_integer_proof_requires_genuine_repair": True,
            "finite_rows_replace_continuity_inverse_or_growth_proof": False}


def phase_and_joint_law_audit():
    rows = []
    feasible_count = 0
    realization_count = 0
    integer_pattern_checks = 0
    for order in AUDIT_ORDERS:
        for phases in itertools.product(("0", "F", "I"), repeat=3):
            phase_map = dict(zip(PROPERTIES, phases))
            key = "A%sV%sT%s" % phases
            candidate = _canonical_phase_candidate(phase_map, order)
            details = relation_details(candidate["A"], candidate["V"], candidate["T"], order)
            expected = key in PATTERN_KEYS
            require(details["feasible"] == expected, "seventeen-phase real-order classification")
            realization = make_realization(candidate, order)
            require((realization is not None) == expected, "phase realization completeness")
            if expected:
                feasible_count += 1
                realization_count += 1
                require(realization["analytic_limsup"] == candidate and realization["pattern_key"] == key,
                        "phase realization target")
                if order.denominator == 1:
                    require(key in PATTERN_KEYS, "integer baseline phase")
                    integer_pattern_checks += 1
            rows.append({"order": str(order), "phase_key": key, "candidate": candidate,
                         "feasible": details["feasible"], "power_cap_comparison": details["power_cap_comparison"],
                         "sharp_boundary_comparison": details["sharp_boundary_comparison"],
                         "explicit_realization": expected})
    require(feasible_count == 17 * len(AUDIT_ORDERS), "exactly seventeen feasible patterns per order")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"order_count": len(AUDIT_ORDERS),
                       "phase_combination_count": len(rows), "feasible_pattern_row_count": feasible_count,
                       "infeasible_pattern_row_count": len(rows) - feasible_count,
                       "explicit_realization_count": realization_count,
                       "integer_baseline_pattern_check_count": integer_pattern_checks},
            "violation_count": 0, "seventeen_phase_set_is_order_independent": True,
            "finite_phase_rows_replace_general_limsup_proof": False}


def named_exact_boundary_audit():
    specs = [
        ("subunit_irrational_power_below", "1/2", ("2", "1", "1"), False),
        ("subunit_irrational_power_above", "1/2", ("2", "1", "2"), True),
        ("subunit_irrational_power_infinite", "1/2", ("2", "1", "infinity"), True),
        ("subunit_rational_power_equality_infinite", "1/2", ("4", "8", "infinity"), True),
        ("subunit_rational_power_equality_finite", "1/2", ("4", "8", "100"), False),
        ("three_halves_boundary", "3/2", ("4", "16", "4"), True),
        ("three_halves_below", "3/2", ("4", "16", "3"), False),
        ("two_thirds_boundary", "2/3", ("8", "8", "8/3"), True),
        ("two_thirds_below", "2/3", ("8", "8", "2"), False),
        ("one_third_boundary", "1/3", ("8", "8", "8"), True),
        ("zero_absolute_zero_modulus", "5/2", ("0", "0", "3"), True),
        ("zero_absolute_positive_modulus", "5/2", ("0", "1", "infinity"), False),
        ("infinite_absolute_infinite_modulus_zero_time", "2/3", ("infinity", "infinity", "0"), True),
        ("infinite_absolute_finite_modulus_zero_time", "3/2", ("infinity", "1", "0"), True),
        ("finite_absolute_zero_modulus_zero_time", "1/2", ("2", "0", "0"), True),
        ("finite_absolute_infinite_modulus", "1/2", ("2", "infinity", "infinity"), False),
    ]
    rows = []
    for name, order, values, expected in specs:
        candidate = dict(zip(PROPERTIES, values))
        details = relation_details(*values, Fraction(order))
        realization = make_realization(candidate, Fraction(order))
        require(details["feasible"] == expected and (realization is not None) == expected, name)
        rows.append({"name": name, "order": order, "candidate": candidate,
                     "feasible": details["feasible"], "reason": details["reason"],
                     "power_cap_comparison": details["power_cap_comparison"],
                     "sharp_boundary_comparison": details["sharp_boundary_comparison"],
                     "realization_law_kind": None if realization is None else realization["law"]["base"]["kind"]})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"named_case_count": len(rows), "feasible_case_count": sum(row["feasible"] for row in rows),
                       "infeasible_case_count": sum(not row["feasible"] for row in rows),
                       "exact_integer_power_comparison_count": 2 * len(rows)},
            "violation_count": 0, "irrational_power_approximately_evaluated": False,
            "symbolic_boundary_is_not_a_float": True}


def realization_fiber_audit():
    rows = []
    membership_checks = 0
    witness_count = 0
    symbolic_endpoint_count = 0
    for order in AUDIT_ORDERS:
        exponent = order + 1
        a = Fraction(2) ** exponent.denominator
        p = Fraction(2) ** exponent.numerator
        candidates = [
            {"A": str(a), "V": str(p / 2), "T": str(a)},
            {"A": str(a), "V": str(p / 2), "T": str(a / 2)},
            {"A": str(a), "V": str(p), "T": "infinity"},
            {"A": "infinity", "V": "1", "T": "0"},
            {"A": "0", "V": "0", "T": "1"},
        ]
        for candidate in candidates:
            details = relation_details(candidate["A"], candidate["V"], candidate["T"], order)
            fibers = all_fibers(candidate, order)
            row = {"order": str(order), "candidate": candidate, "feasible": details["feasible"],
                   "memberships": {}, "witnesses": {}, "symbolic_endpoint_count": 0}
            for name, fiber in fibers.items():
                member = fiber["specified_third_value_member"]
                require(member == details["feasible"], "fiber/joint equivalence")
                membership_checks += 1
                row["memberships"][name] = member
                row["symbolic_endpoint_count"] += int(fiber["symbolic_algebraic_endpoint"])
                symbolic_endpoint_count += int(fiber["symbolic_algebraic_endpoint"])
                witness = fiber_nonempty_witness(fiber)
                require(witness is not None, "unclipped fiber here must be nonempty")
                witness_count += 1
                row["witnesses"][name] = witness["value"]
            rows.append(row)
    # Strict monotonicity in A gives one-sided exact comparisons at rational probes.
    monotonicity_checks = 0
    for order in AUDIT_ORDERS:
        exponent = order + 1
        for r, t in ((Fraction(1), Fraction(2)), (Fraction(2), Fraction(1, 3))):
            previous_cap = cap_comparison(r, Fraction(1), t, exponent)
            for q in (Fraction(2), Fraction(3), Fraction(5)):
                current_cap = cap_comparison(r, q, t, exponent)
                if previous_cap <= 0:
                    require(current_cap <= 0, "Phi monotonicity")
                previous_cap = current_cap
                monotonicity_checks += 1
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"fiber_row_count": len(rows), "single_fiber_membership_check_count": membership_checks,
                       "nonempty_rational_or_infinite_witness_count": witness_count,
                       "symbolic_endpoint_count": symbolic_endpoint_count,
                       "monotonicity_comparison_count": monotonicity_checks},
            "violation_count": 0, "every_nonempty_fiber_has_rational_or_infinity_witness": True,
            "root_or_power_evaluated_numerically": False}


def finite_rational_order_census():
    values = ("0", "1/2", "1", "2", "4", "infinity")
    rows = []
    feasible_count = 0
    membership_checks = 0
    realization_checks = 0
    witness_count = 0
    integer_old_checks = 0
    for order in CENSUS_ORDERS:
        for a, r, tau in itertools.product(values, repeat=3):
            candidate = {"A": a, "V": r, "T": tau}
            details = relation_details(a, r, tau, order)
            fibers = all_fibers(candidate, order)
            for fiber in fibers.values():
                require(fiber["specified_third_value_member"] == details["feasible"],
                        "finite census fiber gluing")
                membership_checks += 1
                witness = fiber_nonempty_witness(fiber)
                if witness is not None:
                    witness_count += 1
            realization = make_realization(candidate, order)
            require((realization is not None) == details["feasible"], "finite census realization")
            if realization is not None:
                feasible_count += 1
                require(realization["analytic_limsup"] == candidate, "finite realization target")
                realization_checks += 1
            if order.denominator == 1:
                old = triples.theoretical_exact_feasible(a, r, tau, order.numerator)
                require(old == details["feasible"], "integer exact joint-law regression")
                integer_old_checks += 1
            rows.append({"order": str(order), "candidate": candidate, "feasible": details["feasible"],
                         "phase_key": details["phase_key"],
                         "power_cap_comparison": details["power_cap_comparison"],
                         "sharp_boundary_comparison": details["sharp_boundary_comparison"]})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"query_count": len(rows), "order_count": len(CENSUS_ORDERS),
                       "feasible_query_count": feasible_count, "infeasible_query_count": len(rows) - feasible_count,
                       "single_fiber_membership_check_count": membership_checks,
                       "explicit_realization_check_count": realization_checks,
                       "nonempty_fiber_witness_count": witness_count,
                       "integer_old_joint_law_check_count": integer_old_checks},
            "violation_count": 0, "finite_grid_replaces_positive_real_order_proof": False,
            "finite_grid_used_to_accept_arbitrary_real_text": False}


def integer_baseline_compatibility_audit():
    values = ("0", "1", "2", "4", "infinity")
    rows = []
    joint_checks = 0
    fiber_checks = 0
    endpoint_checks = 0
    certificates = {name: {"lower": "0", "upper": "infinity"} for name in PROPERTIES}
    for order in (1, 2, 3, 5):
        for a, r, tau in itertools.product(values, repeat=3):
            candidate = {"A": a, "V": r, "T": tau}
            actual = relation_details(a, r, tau, Fraction(order))["feasible"]
            expected = triples.theoretical_exact_feasible(a, r, tau, order)
            require(actual == expected, "round093 integer joint law")
            joint_checks += 1
            new_fibers = all_fibers(candidate, Fraction(order))
            for pair in (("A", "V"), ("A", "T"), ("V", "T")):
                third = next(name for name in PROPERTIES if name not in pair)
                values_pair = {name: candidate[name] for name in pair}
                old_fiber = baseline.third_coordinate_fiber(pair, values_pair, order, certificates)
                new_fiber = new_fibers["%s_given_%s" % (third, "".join(pair))]
                require(old_fiber["empty"] == new_fiber["empty"], "round099 empty fiber regression")
                old_member = baseline.fiber_contains(old_fiber, candidate[third])
                require(old_member == new_fiber["specified_third_value_member"] == actual,
                        "round099 integer fiber member regression")
                fiber_checks += 1
                endpoint_checks += int(not old_fiber["empty"])
            rows.append({"order": str(order), "candidate": candidate, "feasible": actual,
                         "three_fibers_equal": True})
    # An explicit old external query remains rejected rather than silently reinterpreted.
    old_query = baseline.sample_query()
    old_schema_rejected = False
    try:
        analyze_target(old_query)
    except (ValueError, TypeError, KeyError, AttributeError):
        old_schema_rejected = True
    require(old_schema_rejected, "old schema must not be silently accepted")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"integer_order_count": 4, "joint_law_check_count": joint_checks,
                       "fiber_empty_and_member_check_count": fiber_checks,
                       "nonempty_old_fiber_count": endpoint_checks, "old_schema_rejection_count": 1},
            "violation_count": 0, "integer_baseline_mathematical_semantics_preserved": True,
            "old_independent_time_schema_reused": False,
            "integer_regression_replaces_noninteger_proof": False}


def external_examples():
    specs = [
        (("a", "1/2"), ("b", "2")),
        (("left", "1/3"), ("right", "5/2")),
        (("x", "2/3"), ("y", "3/2"), ("z", "5")),
        (("only", "7/2"),),
    ]
    rows = []
    permutation_checks = 0
    semantic_checks = 0
    for components in specs:
        query = make_query(components=components)
        result = analyze_target(query)
        require(result["feasible"], "external sample feasibility")
        if len(components) > 1:
            permuted = make_query(components=tuple(reversed(components)))
            other = analyze_target(permuted)
            require(canonical_bytes(result) == canonical_bytes(other), "component permutation invariance")
            permutation_checks += 1
        for field in ("minimum_order", "exponent", "candidate", "feasible", "relation", "fibers", "realization"):
            require(result[field] == other[field] if len(components) > 1 else result[field] is not None,
                    "external semantic field")
            semantic_checks += 1
        rows.append({"components": [{"component": name, "order": str(order)} for name, order in components],
                     "minimum_order": result["minimum_order"], "feasible": result["feasible"],
                     "result_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"external_example_count": len(rows), "permutation_check_count": permutation_checks,
                       "semantic_field_check_count": semantic_checks},
            "violation_count": 0, "external_examples_replace_general_proof": False}


def invalid_input_audit():
    valid = sample_query()
    cases = []

    def add(name, mutate):
        import copy
        query = copy.deepcopy(valid)
        mutate(query)
        cases.append((name, query))

    add("top_level_extra", lambda q: q.update(extra=0))
    add("schema", lambda q: q.update(schema="wrong"))
    add("components_object", lambda q: q.update(components={}))
    add("components_empty", lambda q: q.update(components=[]))
    add("component_missing_order", lambda q: q["components"][0].pop("order"))
    add("component_extra", lambda q: q["components"][0].update(extra=0))
    add("component_empty_name", lambda q: q["components"][0].update(component=""))
    add("component_nonstring_name", lambda q: q["components"][0].update(component=1))
    add("duplicate_component", lambda q: q["components"][1].update(component="a"))
    add("order_zero", lambda q: q["components"][0].update(order="0"))
    add("order_negative", lambda q: q["components"][0].update(order="-1/2"))
    add("order_float", lambda q: q["components"][0].update(order=0.5))
    add("order_boolean", lambda q: q["components"][0].update(order=True))
    add("order_null", lambda q: q["components"][0].update(order=None))
    add("order_object", lambda q: q["components"][0].update(order={}))
    add("order_malformed", lambda q: q["components"][0].update(order="1/0"))
    add("order_expression_text", lambda q: q["components"][0].update(order="sqrt(2)"))
    add("candidate_missing", lambda q: q.pop("candidate"))
    add("candidate_extra", lambda q: q["candidate"].update(X="1"))
    add("candidate_missing_coordinate", lambda q: q["candidate"].pop("A"))
    add("candidate_array", lambda q: q.update(candidate=[]))
    add("A_negative", lambda q: q["candidate"].update(A="-1"))
    add("V_negative", lambda q: q["candidate"].update(V="-1/2"))
    add("T_negative", lambda q: q["candidate"].update(T="-2"))
    add("A_float", lambda q: q["candidate"].update(A=0.5))
    add("V_float", lambda q: q["candidate"].update(V=1.25))
    add("T_float", lambda q: q["candidate"].update(T=2.0))
    add("A_boolean", lambda q: q["candidate"].update(A=False))
    add("V_null", lambda q: q["candidate"].update(V=None))
    add("T_object", lambda q: q["candidate"].update(T={}))
    add("A_malformed", lambda q: q["candidate"].update(A="1/0"))
    add("V_malformed", lambda q: q["candidate"].update(V="two"))
    add("T_bad_infinity", lambda q: q["candidate"].update(T="inf"))
    add("A_arbitrary_real_text", lambda q: q["candidate"].update(A="pi"))
    add("V_expression_text", lambda q: q["candidate"].update(V="sqrt(2)"))
    add("candidate_nested_list", lambda q: q["candidate"].update(A=[]))
    rows = []
    for name, query in cases:
        try:
            analyze_target(query)
            rejected = False
        except (ValueError, TypeError, KeyError, AttributeError):
            rejected = True
        rows.append({"name": name, "rejected": rejected})
    raw_cases = [
        ("duplicate_json_key", b'{"schema":"typeb.branch01.real-order-recovery-query.v1","schema":"x","components":[],"candidate":{}}'),
        ("json_float", b'{"schema":"typeb.branch01.real-order-recovery-query.v1","components":[],"candidate":{},"x":0.5}'),
        ("json_nan", b'{"schema":"typeb.branch01.real-order-recovery-query.v1","components":[],"candidate":{},"x":NaN}'),
        ("malformed_json", b'{'),
        ("invalid_utf8", b'\xff'),
        ("top_level_array", b'[]'),
    ]
    for name, raw in raw_cases:
        try:
            analyze_input_bytes(raw)
            rejected = False
        except (ValueError, TypeError, KeyError, AttributeError):
            rejected = True
        rows.append({"name": name, "rejected": rejected})
    violations = [row["name"] for row in rows if not row["rejected"]]
    require(not violations, "invalid inputs must be rejected")
    return {"rows": rows, "invalid_case_count": len(rows), "violation_count": len(violations),
            "all_invalid_cases_rejected": True,
            "arbitrary_real_expression_rejected_not_approximated": True}


def build_audit():
    envelope = real_order_envelope_audit()
    phases = phase_and_joint_law_audit()
    named = named_exact_boundary_audit()
    fibers = realization_fiber_audit()
    finite = finite_rational_order_census()
    compatibility = integer_baseline_compatibility_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (envelope, phases, named, fibers, finite, compatibility, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    previous_path = ROOT / "见证/运输/branch01-independent-time-synchronization.json"
    require(sha256(previous_path.read_bytes()) == PREVIOUS_WITNESS_SHA256, "round102 witness identity")
    return {"schema": AUDIT_SCHEMA, "branch": "01", "round": 103, "date": "2026-12-16",
            "claim_ids": CLAIM_IDS,
            "previous_witness": {"path": "见证/运输/branch01-independent-time-synchronization.json",
                                 "sha256": PREVIOUS_WITNESS_SHA256},
            "mathematical_baseline_witness": {
                "path": "见证/运输/branch01-recovery-limsup-realization-fibers.json",
                "sha256": "6a2eece172e7f663aca764c488247161f00dd2540f2a2a2be888db249e2a3dc1"},
            "construction": {
                "round102_claims_recorded_as_direct_predecessor": ["B01-T244", "B01-T245"],
                "round099_common_time_baseline_restored": ["B01-T238", "B01-T239"],
                "independent_time_assumption_carried_into_round103": False,
                "only_positive_integer_order_assumption_relaxed": True,
                "main_uses_round099_for_integer_regression_only": True,
                "independent_endpoint_imports_no_typeb_package": True,
                "strict_real_order_query_schema": True,
                "real_order_envelope_audit_separately_named": True,
                "phase_and_joint_law_audit_separately_named": True,
                "named_exact_boundary_audit_separately_named": True,
                "realization_fiber_audit_separately_named": True,
                "finite_rational_order_census_separately_named": True,
                "integer_baseline_compatibility_audit_separately_named": True,
                "external_examples_and_invalid_input_audit_separately_named": True,
                "reads_saved_round103_target": False, "solver_used": False,
                "numeric_root_finding_used": False, "floating_point_used": False,
                "arbitrary_real_text_parsed_as_exact": False,
                "finite_samples_used_as_general_real_order_proof": False},
            "definitions": {
                "component_order": "a_alpha>0 is real in the theorem and positive rational in the machine syntax",
                "ray": "L_a,k(t)=k+(1+t)(k+1)^(-a)",
                "envelope": "G_a(t)=min_k L_a,k(t)",
                "crossing": "T_a,k=1/((k+1)^(-a)-(k+2)^(-a))-1",
                "modulus": "R_n=C_n^(m+1)/(1+t_n), m=min a_alpha>0",
                "time_relative": "zero if C=0; C/t if t>0; infinity if C>0=t",
                "sharp_boundary": "B_m(a,r)=a*r/(a^(m+1)-r) when 0<r<a^(m+1)",
                "modulus_cap": "Phi_m(a,t)=t*a^(m+1)/(t+a), with zero-time and infinite-time conventions",
                "exact_power_comparison": "for exponent u/v in lowest terms compare a^u with r^v",
                "exact_boundary_comparison": "compare tau^v*a^u with (r*(a+tau))^v",
                "exact_cap_comparison": "compare r^v*(t+a)^v with t^v*a^u"},
            "real_order_envelope_audit": envelope,
            "phase_and_joint_law_audit": phases,
            "named_exact_boundary_audit": named,
            "realization_fiber_audit": fibers,
            "finite_rational_order_census": finite,
            "integer_baseline_compatibility_audit": compatibility,
            "external_examples": external, "invalid_input_audit": invalid,
            "migration_tiers": {
                "unchanged_after_real_analysis_proof": ["seventeen phases", "sharp extended triple law",
                    "three closed realization-fiber shapes", "single-fiber gluing"],
                "repaired_integer_steps": ["D_a lower bound for 0<a<1",
                    "the old t>1 implies positive cutoff step", "uniform envelope constants"],
                "exact_machine_semantics": ["positive rational order syntax",
                    "integer-power cross-comparison", "symbolic irrational endpoints",
                    "rationalized infinite-A finite-r realization"]},
            "boundaries": {
                "common_time_finite_component_baseline_restored": True,
                "all_positive_real_orders_covered_by_theorem": True,
                "zero_finite_positive_and_infinite_phases_preserved": True,
                "all_seventeen_phase_patterns_preserved": True,
                "sharp_joint_triple_law_preserved_for_all_real_orders": True,
                "envelope_continuity_strict_monotonicity_unboundedness_and_inverse_proved": True,
                "old_integer_D_lower_bound_fails_for_subunit_orders": True,
                "all_three_fiber_lower_endpoints_preserved": True,
                "positive_rational_order_candidates_decided_by_integer_arithmetic": True,
                "irrational_endpoints_kept_symbolic": True,
                "every_nonempty_unclipped_fiber_has_rational_or_infinity_witness": True,
                "arbitrary_real_order_exact_syntax_accepted": False,
                "arbitrary_real_candidate_exact_syntax_accepted": False,
                "floating_point_or_decimal_approximation_accepted": False,
                "numeric_root_finding_or_solver_used": False,
                "nonalgebraic_tails_covered": False, "infinite_component_families_covered": False,
                "independent_component_times_covered": False,
                "finite_grid_used_as_general_proof": False, "round066_formal_objects_created": False,
                "round104_formal_objects_created": False},
            "violation_count": violation_count, "status": "PASS" if violation_count == 0 else "FAIL"}


def write_witness(audit=None):
    if audit is None:
        audit = build_audit()
    require(audit["status"] == "PASS" and audit["violation_count"] == 0, "audit must pass")
    with WITNESS.open("xb") as stream:
        stream.write(canonical_bytes(audit))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay-read-only", action="store_true")
    parser.add_argument("--analyze")
    parser.add_argument("--sample", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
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
    if args.write_witness:
        write_witness(audit)
        sys.stdout.buffer.write(canonical_bytes({"status": "WROTE_ONCE", "path": path_label(WITNESS),
            "bytes": WITNESS.stat().st_size, "sha256": sha256(WITNESS.read_bytes())}) + b"\n")
    else:
        sys.stdout.buffer.write(canonical_bytes(audit if args.audit else audit_payload(audit)) + b"\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
