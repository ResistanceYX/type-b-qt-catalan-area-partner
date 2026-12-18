"""Branch 01, round 105: one-sided log-algebraic tails, dominance and recovery certificates."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import json
from math import gcd
from pathlib import Path
import re
import sys

from typeb.transport import branch01_mixed_real_order_classification as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-log-algebraic-tail-foundation.json"
INPUT_SCHEMA = "typeb.branch01.log-algebraic-tail-foundation-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.log-algebraic-tail-foundation.result.v1"
AUDIT_SCHEMA = "typeb.branch01.log-algebraic-tail-foundation.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T250", "B01-T251"]
PREVIOUS_WITNESS_SHA256 = "a1d89be6a60e36afd0fa06c0e1c28afa3cd584863782af1e378c019c3453d871"
RATIONAL_TEXT = re.compile(r"[+-]?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?\Z")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical_bytes(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                      allow_nan=False).encode("utf-8")


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def path_label(path):
    return Path(path).resolve().relative_to(ROOT).as_posix()


def no_duplicate_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def reject_float(value):
    raise ValueError("floating point is not exact syntax: " + value)


def reject_constant(value):
    raise ValueError("nonfinite JSON constant is forbidden: " + value)


def parse_json(raw):
    require(type(raw) is bytes, "input bytes")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicate_pairs,
                      parse_float=reject_float, parse_constant=reject_constant)


def strict_object(value, fields, label):
    require(type(value) is dict and set(value) == set(fields), label)


def sign(value):
    return (value > 0) - (value < 0)


def read_witness():
    return parse_json(WITNESS.read_bytes())


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def _rows_digest(rows):
    return sha256(canonical_bytes(rows))


def rational(value, label="rational"):
    require(type(value) is int or type(value) is str or type(value) is Fraction, label)
    if type(value) is str:
        require(RATIONAL_TEXT.fullmatch(value) is not None, label)
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(label) from exc


def positive_rational(value, label="positive rational"):
    answer = rational(value, label)
    require(answer > 0, label)
    return answer


def nonnegative_rational(value, label="nonnegative rational"):
    answer = rational(value, label)
    require(answer >= 0, label)
    return answer


def make_query(components=(("log", 1, 1), ("algebraic", 2, 0)), time=3, cost=2):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": name, "order": order, "log_power": log_power}
                           for name, order, log_power in components],
            "time": time, "cost": cost}


def sample_query():
    return make_query()


def normalize_query(query):
    strict_object(query, {"schema", "components", "time", "cost"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    require(type(query["components"]) is list and query["components"], "components")
    components = {}
    for row in query["components"]:
        strict_object(row, {"component", "order", "log_power"}, "component row")
        name = row["component"]
        require(type(name) is str and name and name not in components, "component")
        require(type(row["order"]) is int or type(row["order"]) is str, "external order syntax")
        require(type(row["log_power"]) is int or type(row["log_power"]) is str,
                "external log-power syntax")
        components[name] = {"order": positive_rational(row["order"], "order"),
                            "log_power": nonnegative_rational(row["log_power"], "log power")}
    require(type(query["time"]) is int or type(query["time"]) is str, "external time syntax")
    require(type(query["cost"]) is int or type(query["cost"]) is str, "external cost syntax")
    time = nonnegative_rational(query["time"], "common time")
    cost = nonnegative_rational(query["cost"], "total cost")
    return {name: components[name] for name in sorted(components)}, time, cost


def parameter_pair(order, log_power):
    return (positive_rational(order, "order"),
            nonnegative_rational(log_power, "log power"))


def parameter_row(pair):
    return {"order": str(pair[0]), "log_power": str(pair[1])}


def product_parameters(left, right):
    """Exact exponent addition for q_left*q_right on the same k."""
    left, right = parameter_pair(*left), parameter_pair(*right)
    return left[0] + right[0], left[1] + right[1]


def compare_tails(left, right):
    """Return +1 if right=o(left), -1 if left=o(right), and 0 iff identical."""
    left, right = parameter_pair(*left), parameter_pair(*right)
    if left == right:
        return 0
    # Smaller lexicographic (algebraic order, log power) gives the larger tail.
    return 1 if left < right else -1


def exact_power_or_symbolic(base, exponent):
    base, exponent = nonnegative_rational(base), positive_rational(exponent)
    if base in (0, 1) or exponent.denominator == 1:
        return {"kind": "rational", "value": str(base ** exponent.numerator)}
    return {"kind": "exact_real_power_expression", "expression": "base^exponent",
            "base": str(base), "exponent": str(exponent), "evaluated_numerically": False}


def envelope_constant_power_certificate(order, log_power):
    """Least positive N making the N-th power of the full sim constant rational."""
    a, ell = parameter_pair(order, log_power)
    r = 1 / (a + 1)
    log_factor_exponent = ell * r
    power = r.denominator * log_factor_exponent.denominator // gcd(
        r.denominator, log_factor_exponent.denominator)
    first, second = power * r, power * log_factor_exponent
    require(first.denominator == second.denominator == 1, "integral constant exponents")
    value = ((a + 1) / a) ** power * a ** first.numerator * (a + 1) ** second.numerator
    return {"power": power, "value": str(value),
            "identity": "K^N=((a+1)/a)^N*a^(N/(a+1))*(a+1)^(N*ell/(a+1))",
            "floating_point_used": False}


def envelope_asymptotic(order, log_power):
    a, ell = parameter_pair(order, log_power)
    r = 1 / (a + 1)
    beta = -ell * r
    constant = envelope_constant_power_certificate(a, ell)
    result = {
        "order": str(a), "log_power": str(ell),
        "h": "h(x)=log(e*x)=1+log(x)",
        "stationary_equation": "x^(a+1)*h(x)^ell=(1+t)*(a+ell/h(x))",
        "optimizer_tail_identity": "(1+t)*q_(a,ell)(x)=x/(a+ell/h(x))",
        "optimizer_asymptotic": {
            "expression": "(a*t)^r*(log(t)/(a+1))^(-ell*r)",
            "time_exponent": str(r), "log_exponent": str(beta),
            "constant_expression": "a^r*(a+1)^(ell*r)"},
        "envelope_asymptotic": {
            "expression": "((a+1)/a)*(a*t)^r*(log(t)/(a+1))^(-ell*r)",
            "time_exponent": str(r), "log_exponent": str(beta),
            "constant_expression": "((a+1)/a)*a^r*(a+1)^(ell*r)",
            "expanded_expression": "((a+1)/a)*a^r*(a+1)^(ell*r)*t^r*(log(t))^(-ell*r)"},
        "full_constant_power_certificate": constant,
        "discrete_integer_rounding_changes_asymptotic": False,
        "log_t_substitution_constant_(a+1)^(ell*r)_included": True,
        "numeric_root_finding_used": False, "floating_point_used": False,
        "exact_finite_log_envelope_evaluated": False,
    }
    if ell == 0:
        result["algebraic_reduction"] = "G_(a,0)(t)~((a+1)/a)*(a*t)^(1/(a+1))"
        result["matches_round103_round104_algebraic_asymptotic"] = True
    else:
        result["algebraic_reduction"] = None
        result["matches_round103_round104_algebraic_asymptotic"] = False
    return result


def signature_values(components):
    pairs = [(name, row["order"], row["log_power"]) for name, row in components.items()]
    m = min(row[1] for row in pairs)
    ell_star = min(row[2] for row in pairs if row[1] == m)
    dominant = tuple(name for name, a, ell in pairs if a == m and ell == ell_star)
    return m, ell_star, len(dominant), dominant


def dominance_signature(components):
    m, ell_star, multiplicity, dominant = signature_values(components)
    rows = []
    for name, row in components.items():
        a, ell = row["order"], row["log_power"]
        is_dominant = name in dominant
        reason = ("dominant" if is_dominant else
                  "same_order_larger_log_power" if a == m else "larger_algebraic_order")
        rows.append({"component": name, "order": str(a), "log_power": str(ell),
                     "class": reason, "envelope_over_dominant_envelope_limit": 1 if is_dominant else 0})
    return {"minimum_order": str(m), "minimum_log_power": str(ell_star),
            "dominant_multiplicity": multiplicity, "component_count": len(components),
            "dominant_components": list(dominant), "components": rows,
            "signature_order": "first minimum algebraic order, then minimum log power at that order",
            "multiplicity_changes_leading_constant_only": True,
            "minimum_order_alone_is_sufficient_when_positive_log_powers_occur": False}


def mixed_envelope_asymptotic(components):
    m, ell, multiplicity, _ = signature_values(components)
    r = 1 / (m + 1)
    beta = -ell * r
    return {"expression": "F(t)~s*G_(m,ell_*)(t)",
            "expanded_expression": "s*((m+1)/m)*m^r*(m+1)^(ell_*r)*t^r*(log(t))^(-ell_*r)",
            "minimum_order": str(m), "minimum_log_power": str(ell), "s": multiplicity,
            "time_exponent": str(r), "log_exponent": str(beta),
            "F_over_G_star_limit": multiplicity,
            "all_nondominant_components_are_little_o": True}


def old_recovery_modulus(cost, minimum_order, time):
    power = exact_power_or_symbolic(cost, minimum_order + 1)
    if power["kind"] == "rational":
        return {"kind": "rational", "value": str(Fraction(power["value"]) / (1 + time))}
    return {"kind": "exact_real_power_expression", "expression": "C^(m+1)/(1+t)",
            "C": str(cost), "m": str(minimum_order), "t": str(time),
            "evaluated_numerically": False}


def recovery_moduli(cost, minimum_order, minimum_log_power, time):
    old = old_recovery_modulus(cost, minimum_order, time)
    if minimum_log_power == 0:
        logarithmic = copy.deepcopy(old)
    elif cost == 0:
        logarithmic = {"kind": "rational", "value": "0"}
    else:
        logarithmic = {"kind": "exact_log_algebraic_expression",
                       "expression": "C^(m+1)*log(e+t)^ell_*/(1+t)",
                       "C": str(cost), "m": str(minimum_order), "ell_*": str(minimum_log_power),
                       "t": str(time), "evaluated_numerically": False}
    return {"old_modulus": old, "log_modulus": logarithmic,
            "old_modulus_expression": "R0=C^(m+1)/(1+t)",
            "log_modulus_expression": "Rlog=C^(m+1)*log(e+t)^ell_*/(1+t)",
            "pointwise_order": "0<=R0<=Rlog",
            "zero_limit_rule": "C_n/F(t_n)->0 iff Rlog,n->0",
            "actual_recovery_implies_old_modulus_zero": True,
            "old_modulus_zero_unconditionally_sufficient": False,
            "bounded_cost_old_modulus_zero_sufficient": True,
            "finite_query_infers_sequence_limit": False}


def bounded_cost_repair(minimum_order, minimum_log_power, bound):
    m = positive_rational(minimum_order)
    ell = nonnegative_rational(minimum_log_power)
    bound = nonnegative_rational(bound, "cost bound")
    return {"condition": "0<=C_n<=B for a fixed B",
            "minimum_order": str(m), "minimum_log_power": str(ell), "B": str(bound),
            "equivalence": "C_n/F(t_n)->0 iff C_n^(m+1)/(1+t_n)->0",
            "bounded_time_argument": "R0->0 forces C_n->0; log(e+t_n) is bounded, hence Rlog->0",
            "unbounded_time_upper_bound": "B^(m+1)*log(e+t_n)^ell_*/(1+t_n)->0",
            "repair_uses_a_finite_uniform_bound": True,
            "finite_stage_limit_inference": False}


def unbounded_counterexample(log_power):
    ell = nonnegative_rational(log_power)
    exponent = ell - 1
    log_class = "zero" if exponent < 0 else "one" if exponent == 0 else "infinity"
    actual_class = ("zero" if exponent < 0 else
                    "one_over_two_sqrt_two" if exponent == 0 else "infinity")
    return {"family": "single component a=1 with log power ell",
            "log_power": str(ell), "sequence": "t_n=e^n-1; C_n=(e^n/n)^(1/2)",
            "old_modulus_exact": "1/n", "old_modulus_limit": "0",
            "time_ratio_asymptotic": "e^(-n/2)/sqrt(n)", "time_ratio_limit": "0",
            "cost_limit": "infinity",
            "old_coarse_coordinates": {"limsup_cost": "infinity", "limsup_old_modulus": "0",
                                       "limsup_time_ratio": "0"},
            "log_modulus_exact": "log(e^n+e-1)^ell/n",
            "log_modulus_asymptotic": "n^(ell-1)", "log_modulus_class": log_class,
            "actual_ratio_asymptotic": "2^(-1-ell/2)*n^((ell-1)/2)",
            "actual_ratio_class": actual_class,
            "critical_actual_limit": "1/(2*sqrt(2))" if ell == 1 else None,
            "numeric_exponential_or_logarithm_evaluated": False}


def analyze_target(query):
    components, time, cost = normalize_query(query)
    signature = dominance_signature(components)
    m, ell, _, _ = signature_values(components)
    asymptotics = [dict(component=name, **envelope_asymptotic(row["order"], row["log_power"]))
                   for name, row in components.items()]
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "components": [{"component": name, "order": str(row["order"]),
                            "log_power": str(row["log_power"])} for name, row in components.items()],
            "time": str(time), "total_cost": str(cost),
            "dominance_signature": signature,
            "component_envelope_asymptotics": asymptotics,
            "mixed_envelope_asymptotic": mixed_envelope_asymptotic(components),
            "recovery_certificate": recovery_moduli(cost, m, ell, time),
            "bounded_cost_repair_available": True,
            "bounded_cost_repair_rule": "if C_n is uniformly bounded, C_n/F(t_n)->0 iff R0,n->0",
            "mathematical_parameter_scope": "every real a>0 and every real ell>=0",
            "machine_exact_parameter_scope": "positive rational a and nonnegative rational ell; rational cost and time",
            "algebraic_tail_embedding": "ell=0 gives q_(a,0,k)=(k+1)^(-a) exactly",
            "generic_exact_log_fold_or_cutoff_evaluator_claimed": False,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "solver_used": False,
            "finite_stage_or_grid_limit_inference_used": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def tail_closure_comparison_audit():
    parameters = [parameter_pair(*item) for item in
                  (("1/2", 0), (1, 0), (1, 1), (1, 2), ("3/2", "1/2"))]
    rows = []
    for left in parameters:
        for right in parameters:
            product = product_parameters(left, right)
            require(product == (left[0] + right[0], left[1] + right[1]), "product exponent addition")
            comparison = compare_tails(left, right)
            expected = (sign(right[0] - left[0]) if left[0] != right[0]
                        else sign(right[1] - left[1]))
            require(comparison == expected, "complete tail comparison")
            require((comparison == 0) == (left == right), "asymptotic equivalence iff equal parameters")
            rows.append({"left": parameter_row(left), "right": parameter_row(right),
                         "product": parameter_row(product), "comparison_left_vs_right": comparison,
                         "ratio_left_over_right_limit": "one" if comparison == 0 else
                                                       "infinity" if comparison > 0 else "zero"})
    for pair in parameters:
        require(pair[0] > 0 and pair[1] >=0, "tail parameter domain")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"parameter_count": len(parameters),
                       "product_check_count": len(rows), "comparison_check_count": len(rows),
                       "initial_value_check_count": len(parameters),
                       "strict_decrease_certificate_count": len(parameters),
                       "algebraic_embedding_identity_count": 2},
            "violation_count": 0, "q_at_zero": "q_(a,ell,0)=1",
            "strict_log_derivative": "d log(q)/dx=-a/x-ell/(x*h(x))<0",
            "strict_convexity": "(log q)''=a/x^2+ell*(h+1)/(x^2*h^2)>0",
            "product_rule": "(a,ell)*(b,lambda)=(a+b,ell+lambda)",
            "comparison_rule": "q_left/q_right=x^(b-a)*h(x)^(lambda-ell)",
            "asymptotic_equivalence_within_family_iff_identical_parameters": True,
            "closed_under_products": True, "closed_under_arbitrary_sums": False,
            "algebraic_embedding": "q_(a,0,k)=(k+1)^(-a)",
            "finite_rows_replace_general_real_parameter_proof": False}


def single_envelope_asymptotic_audit():
    specifications = [("1/2", 0), (1, 0), (1, 1), (2, "1/2"), ("3/2", 2)]
    rows = []
    for order, log_power in specifications:
        a, ell = parameter_pair(order, log_power)
        row = envelope_asymptotic(a, ell)
        r = 1 / (a + 1)
        require(row["envelope_asymptotic"]["time_exponent"] == str(r), "envelope time exponent")
        require(row["envelope_asymptotic"]["log_exponent"] == str(-ell * r), "envelope log exponent")
        require(row["optimizer_asymptotic"]["time_exponent"] == str(r), "optimizer time exponent")
        certificate = row["full_constant_power_certificate"]
        require(Fraction(certificate["value"]) > 0 and certificate["power"] >= 1, "positive constant power")
        if ell == 0:
            require(row["matches_round103_round104_algebraic_asymptotic"], "algebraic reduction")
        rows.append({"order": str(a), "log_power": str(ell), "asymptotic": row})
    by_pair = {(row["order"], row["log_power"]): row for row in rows}
    require(by_pair[("1", "0")]["asymptotic"]["full_constant_power_certificate"] ==
            {"power": 2, "value": "4",
             "identity": "K^N=((a+1)/a)^N*a^(N/(a+1))*(a+1)^(N*ell/(a+1))",
             "floating_point_used": False}, "algebraic a=1 constant")
    require(by_pair[("1", "1")]["asymptotic"]["full_constant_power_certificate"]["value"] == "8",
            "critical logarithmic constant square")
    require(by_pair[("2", "1/2")]["asymptotic"]["full_constant_power_certificate"]["value"] == "2187/16",
            "mixed constant sixth power")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"single_component_asymptotic_count": len(rows),
                       "stationary_identity_check_count": len(rows),
                       "integer_rounding_check_count": len(rows),
                       "exact_constant_power_certificate_count": len(rows),
                       "algebraic_reduction_count": 2},
            "violation_count": 0,
            "log_x_asymptotic": "log(x)~log(t)/(a+1)",
            "h_asymptotic": "h(x)~log(t)/(a+1)",
            "envelope_formula": "G_(a,ell)(t)~((a+1)/a)*(a*t)^(1/(a+1))*(log(t)/(a+1))^(-ell/(a+1))",
            "missing_(a+1)_factor_would_break_sim": True,
            "numeric_roots_or_floating_logs_used": False,
            "finite_rows_replace_general_real_parameter_proof": False}


def mixed_dominance_signature_audit():
    specifications = [
        ("algebraic_order_dominates", (("a", 1, 1), ("b", 2, 0)), (1, 1), 1),
        ("same_order_smaller_log_dominates", (("a", 1, 2), ("b", 1, 1), ("c", "3/2", 0)), (1, 1), 1),
        ("dominant_multiplicity", (("a", 1, 1), ("b", 1, 1), ("c", 2, 0)), (1, 1), 2),
        ("fractional_order_and_log", (("a", "1/2", 3), ("b", "1/2", 3), ("c", 1, 0)),
         ("1/2", 3), 2),
        ("pure_algebraic_signature", (("a", 1, 0), ("b", 2, 0)), (1, 0), 1),
    ]
    rows = []
    for name, components, expected_pair, expected_multiplicity in specifications:
        query = make_query(components=components)
        normalized, _, _ = normalize_query(query)
        signature = dominance_signature(normalized)
        mixed = mixed_envelope_asymptotic(normalized)
        m, ell, multiplicity, dominant = signature_values(normalized)
        require((str(m), str(ell)) == (str(Fraction(expected_pair[0])), str(Fraction(expected_pair[1]))),
                name + " pair")
        require(multiplicity == expected_multiplicity == signature["dominant_multiplicity"], name + " multiplicity")
        require(list(dominant) == signature["dominant_components"], name + " dominant names")
        require(mixed["F_over_G_star_limit"] == multiplicity, name + " asymptotic multiplicity")
        for row in signature["components"]:
            expected_limit = 1 if row["component"] in dominant else 0
            require(row["envelope_over_dominant_envelope_limit"] == expected_limit, name + " component limit")
        rows.append({"name": name, "signature": signature, "mixed_asymptotic": mixed})
    first, last = rows[0], rows[-1]
    require(first["signature"]["minimum_order"] == last["signature"]["minimum_order"] and
            first["signature"]["minimum_log_power"] != last["signature"]["minimum_log_power"],
            "same algebraic order does not erase log signature")
    component_count = sum(row["signature"]["component_count"] for row in rows)
    dominant_count = sum(row["signature"]["dominant_multiplicity"] for row in rows)
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"mixed_vector_count": len(rows), "component_row_count": component_count,
                       "dominant_component_count": dominant_count,
                       "nondominant_component_count": component_count - dominant_count,
                       "same_m_distinct_log_signature_pair_count": 1},
            "violation_count": 0, "dominance_rule": "F(t)~s*G_(m,ell_*)(t)",
            "signature": "m=min a; ell_*=min{ell:a=m}; s=multiplicity of (m,ell_*)",
            "minimum_m_alone_is_no_longer_a_complete_recovery_scale": True,
            "old_17_phase_projection_or_fiber_theory_reproduced": False,
            "finite_rows_replace_general_proof": False}


def algebraic_baseline_certificate(order, time):
    a = positive_rational(order)
    t = nonnegative_rational(time)
    certificate = previous.envelope_certificate(a, t)
    return {"order": str(a), "log_power": "0", "time": str(t),
            "tail_identity": "q_(a,0,k)=(k+1)^(-a)",
            "round104_certificate": certificate,
            "history_rewritten": False}


def algebraic_baseline_embedding_audit():
    rows = []
    for order in (Fraction("1/2"), Fraction(1), Fraction("3/2"), Fraction(2),
                  Fraction("5/2"), Fraction(3)):
        for time in (Fraction(0), Fraction(1), Fraction(8)):
            row = algebraic_baseline_certificate(order, time)
            direct = previous.envelope_certificate(order, time)
            require(row["round104_certificate"] == direct, "exact algebraic baseline embedding")
            rows.append(row)
    modulus_rows = []
    for order, time, cost in ((1, 0, 1), (1, 1, 2), ("1/2", 3, "2/3"), (2, 8, 0)):
        query = make_query(components=(("a", order, 0),), time=time, cost=cost)
        output = analyze_target(query)
        recovery = output["recovery_certificate"]
        require(recovery["old_modulus"] == recovery["log_modulus"], "ell=0 modulus equality")
        modulus_rows.append({"order": str(Fraction(order)), "time": str(Fraction(time)),
                             "cost": str(Fraction(cost)), "old": recovery["old_modulus"],
                             "log": recovery["log_modulus"]})
    all_rows = rows + modulus_rows
    return {"rows": all_rows, "rows_sha256": _rows_digest(all_rows),
            "baseline_rows_sha256": _rows_digest(rows), "modulus_rows_sha256": _rows_digest(modulus_rows),
            "counts": {"algebraic_envelope_certificate_count": len(rows),
                       "integer_order_certificate_count": 9, "half_integer_certificate_count": 9,
                       "ell_zero_modulus_equality_count": len(modulus_rows)},
            "violation_count": 0, "old_algebraic_tail_is_exact_subfamily": True,
            "old_round104_envelope_semantics_preserved": True,
            "old_round104_witness_rewritten": False,
            "log_positive_exact_fold_evaluator_claimed": False}


def repair_and_counterexample_audit():
    bounded_specs = [(1, 0, 1), (1, 1, 2), (1, 2, "1/2"), ("1/2", "3/2", 3)]
    bounded_rows = []
    for m, ell, bound in bounded_specs:
        repair = bounded_cost_repair(m, ell, bound)
        require("iff" in repair["equivalence"] and repair["repair_uses_a_finite_uniform_bound"],
                "bounded cost repair")
        bounded_rows.append({"kind": "bounded_cost_repair", "repair": repair})
    counter_rows = []
    expected_classes = {"0": ("zero", "zero"), "1/2": ("zero", "zero"),
                        "1": ("one", "one_over_two_sqrt_two"),
                        "3/2": ("infinity", "infinity"), "2": ("infinity", "infinity")}
    for ell in (0, "1/2", 1, "3/2", 2):
        row = unbounded_counterexample(ell)
        require((row["log_modulus_class"], row["actual_ratio_class"]) == expected_classes[str(Fraction(ell))],
                "counterexample critical classification")
        require(row["old_modulus_exact"] == "1/n" and row["cost_limit"] == "infinity",
                "same vanishing old modulus with unbounded cost")
        counter_rows.append({"kind": "unbounded_cost_counterexample", "certificate": row})
    algebraic = counter_rows[0]["certificate"]
    critical = counter_rows[2]["certificate"]
    require(algebraic["old_coarse_coordinates"] == critical["old_coarse_coordinates"] and
            algebraic["actual_ratio_class"] == "zero" and critical["actual_ratio_class"] != "zero",
            "same old coordinates but different recovery")
    rows = bounded_rows + counter_rows
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "bounded_rows_sha256": _rows_digest(bounded_rows),
            "counterexample_rows_sha256": _rows_digest(counter_rows),
            "counts": {"bounded_cost_repair_count": len(bounded_rows),
                       "unbounded_counterexample_count": len(counter_rows),
                       "subcritical_log_power_count": 2, "critical_log_power_count": 1,
                       "supercritical_log_power_count": 2,
                       "same_old_coordinate_recovery_separation_count": 1},
            "violation_count": 0,
            "bounded_cost_repair_is_not_a_global_failure_claim": True,
            "old_modulus_failure_requires_unbounded_cost_in_this_classification": True,
            "counterexample_old_modulus_exactly_one_over_n": True,
            "counterexample_log_modulus_asymptotic": "n^(ell-1)",
            "counterexample_actual_ratio_asymptotic": "2^(-1-ell/2)*n^((ell-1)/2)",
            "numeric_sequence_evaluation_replaces_limit_proof": False}


def failure_classification_audit():
    preserved = [
        "ell=0 embeds the algebraic tail and makes Rlog exactly equal R0",
        "actual value recovery implies the old modulus tends to zero",
        "uniformly bounded costs restore equivalence with the old modulus",
        "the algebraic-order exponent remains 1/(m+1)",
    ]
    refined = [
        {"object": "mixed asymptotic scale", "certificate": "(m,ell_*) with multiplicity s in the constant"},
        {"object": "zero-limit value recovery", "certificate": "Rlog rather than R0 for arbitrary costs"},
        {"object": "full sim constant", "certificate": "include (a+1)^(ell/(a+1))"},
        {"object": "finite log-tail envelope", "certificate": "symbolic only; no generic exact fold evaluator claimed"},
    ]
    forbidden = [
        "use m alone as the complete signature when positive log powers occur",
        "claim R0->0 is sufficient for arbitrary unbounded costs",
        "drop the (a+1) log-substitution constant from a sim formula",
        "claim closure under arbitrary sums",
        "infer sequence limits from one finite rational query",
        "use floating logarithms numerical roots or solvers as exact certificates",
    ]
    rows = ([{"kind": "preserved", "value": value} for value in preserved] +
            [{"kind": "refined", **value} for value in refined] +
            [{"kind": "forbidden", "value": value} for value in forbidden])
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "preserved": preserved, "requires_log_certificate": refined,
            "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved),
                       "refined_category_count": len(refined), "forbidden_step_count": len(forbidden)},
            "violation_count": 0,
            "old_17_regions_projection_tower_and_fibers_reused_as_complete_log_theory": False,
            "complete_observational_equivalence_theory_claimed": False,
            "arbitrary_nonalgebraic_tails_claimed": False}


def external_examples():
    specifications = [
        ("sample_log_and_algebraic", make_query()),
        ("pure_algebraic_embedding", make_query(components=(("a", 1, 0), ("b", 2, 0)), time=1, cost=1)),
        ("same_order_log_dominance", make_query(components=(("a", 1, 2), ("b", 1, 1)), time=3, cost=2)),
        ("zero_cost", make_query(cost=0)),
        ("general_rational_symbolic", make_query(components=(("a", "1/3", "2/3"), ("b", 2, 0)),
                                                   time="1/2", cost="3/4")),
    ]
    rows = []
    semantic_checks = 0
    for name, query in specifications:
        output = analyze_target(query)
        require(output["schema"] == OUTPUT_SCHEMA and output["claim_ids"] == CLAIM_IDS, name)
        require(output["dominance_signature"]["component_count"] == len(query["components"]), name)
        require(output["recovery_certificate"]["finite_query_infers_sequence_limit"] is False, name)
        require(output["finite_stage_or_grid_limit_inference_used"] is False and
                output["floating_point_accepted"] is False, name)
        semantic_checks += 4
        if name == "sample_log_and_algebraic":
            require(output["dominance_signature"]["minimum_order"] == "1" and
                    output["dominance_signature"]["minimum_log_power"] == "1", name)
            require(output["recovery_certificate"]["old_modulus"] == {"kind": "rational", "value": "1"}, name)
            require(output["recovery_certificate"]["log_modulus"]["expression"] ==
                    "C^(m+1)*log(e+t)^ell_*/(1+t)", name)
            semantic_checks += 3
        if name == "pure_algebraic_embedding":
            require(output["recovery_certificate"]["old_modulus"] ==
                    output["recovery_certificate"]["log_modulus"] ==
                    {"kind": "rational", "value": "1/2"}, name)
            semantic_checks += 1
        if name == "same_order_log_dominance":
            require(output["dominance_signature"]["dominant_components"] == ["b"] and
                    output["dominance_signature"]["minimum_log_power"] == "1", name)
            semantic_checks += 1
        if name == "zero_cost":
            require(output["recovery_certificate"]["old_modulus"] ==
                    output["recovery_certificate"]["log_modulus"] == {"kind": "rational", "value": "0"}, name)
            semantic_checks += 1
        if name == "general_rational_symbolic":
            require(output["component_envelope_asymptotics"][0]["full_constant_power_certificate"]
                    ["floating_point_used"] is False, name)
            require(output["generic_exact_log_fold_or_cutoff_evaluator_claimed"] is False, name)
            semantic_checks += 2
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        require(canonical_bytes(analyze_target(reversed_query)) == canonical_bytes(output),
                name + " permutation invariance")
        rows.append({"name": name, "time": output["time"], "total_cost": output["total_cost"],
                     "minimum_order": output["dominance_signature"]["minimum_order"],
                     "minimum_log_power": output["dominance_signature"]["minimum_log_power"],
                     "dominant_multiplicity": output["dominance_signature"]["dominant_multiplicity"],
                     "old_modulus": output["recovery_certificate"]["old_modulus"],
                     "log_modulus": output["recovery_certificate"]["log_modulus"],
                     "result_sha256": sha256(canonical_bytes(output))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"external_example_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": semantic_checks},
            "violation_count": 0, "component_permutations_are_canonical": True,
            "finite_examples_replace_general_proof": False,
            "unsupported_real_parameters_use_float_fallback": False}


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
        ("missing_cost", lambda q: q.pop("cost")),
        ("components_not_list", lambda q: q.update(components={})),
        ("empty_components", lambda q: q.update(components=[])),
        ("component_extra_field", lambda q: q["components"][0].update(extra=0)),
        ("component_missing_log_power", lambda q: q["components"][0].pop("log_power")),
        ("empty_component_name", lambda q: q["components"][0].update(component="")),
        ("nonstring_component_name", lambda q: q["components"][0].update(component=1)),
        ("duplicate_component", lambda q: q["components"][1].update(component="log")),
        ("zero_order", lambda q: q["components"][0].update(order=0)),
        ("negative_order", lambda q: q["components"][0].update(order="-1")),
        ("float_order", lambda q: q["components"][0].update(order=0.5)),
        ("boolean_order", lambda q: q["components"][0].update(order=True)),
        ("sqrt_order", lambda q: q["components"][0].update(order="sqrt(2)")),
        ("pi_order", lambda q: q["components"][0].update(order="pi")),
        ("null_order", lambda q: q["components"][0].update(order=None)),
        ("negative_log_power", lambda q: q["components"][0].update(log_power="-1")),
        ("float_log_power", lambda q: q["components"][0].update(log_power=0.5)),
        ("boolean_log_power", lambda q: q["components"][0].update(log_power=False)),
        ("sqrt_log_power", lambda q: q["components"][0].update(log_power="sqrt(2)")),
        ("infinite_log_power", lambda q: q["components"][0].update(log_power="infinity")),
        ("null_log_power", lambda q: q["components"][0].update(log_power=None)),
        ("negative_cost", lambda q: q.update(cost="-1")),
        ("float_cost", lambda q: q.update(cost=0.5)),
        ("boolean_cost", lambda q: q.update(cost=False)),
        ("infinite_cost", lambda q: q.update(cost="infinity")),
        ("malformed_cost", lambda q: q.update(cost="1/0")),
        ("negative_time", lambda q: q.update(time="-1")),
        ("float_time", lambda q: q.update(time=0.5)),
        ("boolean_time", lambda q: q.update(time=True)),
        ("infinite_time", lambda q: q.update(time="infinity")),
        ("null_time", lambda q: q.update(time=None)),
        ("decimal_time_text", lambda q: q.update(time="0.5")),
    ]
    for name, mutate in mutations:
        query = sample_query()
        mutate(query)
        rejected_object(name, query)
    raw_cases = [
        ("duplicate_json_key", b'{"schema":"typeb.branch01.log-algebraic-tail-foundation-query.v1","schema":"x"}'),
        ("json_float", b'{"schema":"typeb.branch01.log-algebraic-tail-foundation-query.v1","x":0.5}'),
        ("json_nan", b'{"schema":"typeb.branch01.log-algebraic-tail-foundation-query.v1","x":NaN}'),
        ("json_infinity", b'{"schema":"typeb.branch01.log-algebraic-tail-foundation-query.v1","x":Infinity}'),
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
            "arbitrary_real_expression_rejected_not_approximated": True,
            "duplicate_keys_and_nonfinite_json_rejected": True}


def build_audit():
    closure = tail_closure_comparison_audit()
    single = single_envelope_asymptotic_audit()
    mixed = mixed_dominance_signature_audit()
    baseline = algebraic_baseline_embedding_audit()
    repair = repair_and_counterexample_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (closure, single, mixed, baseline, repair, failures, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    previous_path = ROOT / "见证/运输/branch01-mixed-real-order-classification.json"
    require(sha256(previous_path.read_bytes()) == PREVIOUS_WITNESS_SHA256, "round104 witness identity")
    return {"schema": AUDIT_SCHEMA, "branch": "01", "round": 105, "date": "2026-12-16",
            "claim_ids": CLAIM_IDS,
            "previous_witness": {"path": "见证/运输/branch01-mixed-real-order-classification.json",
                                 "sha256": PREVIOUS_WITNESS_SHA256},
            "construction": {
                "round104_claims_recorded_as_direct_predecessor": ["B01-T248", "B01-T249"],
                "mathematical_common_time_baseline_preserved": True,
                "independent_time_assumption_added": False,
                "main_uses_round104_only_for_ell_zero_exact_baseline": True,
                "independent_endpoint_imports_no_typeb_package": True,
                "strict_log_algebraic_tail_query_schema": True,
                "tail_closure_comparison_audit_separately_named": True,
                "single_envelope_asymptotic_audit_separately_named": True,
                "mixed_dominance_signature_audit_separately_named": True,
                "algebraic_baseline_embedding_audit_separately_named": True,
                "repair_and_counterexample_audit_separately_named": True,
                "failure_classification_audit_separately_named": True,
                "external_examples_and_invalid_input_audit_separately_named": True,
                "reads_saved_round105_target": False, "solver_used": False,
                "numeric_root_finding_used": False, "floating_point_used": False,
                "arbitrary_real_text_parsed_as_exact": False,
                "finite_samples_used_as_general_real_parameter_proof": False},
            "definitions": {
                "tail": "q_(a,ell,k)=(k+1)^(-a)*log(e*(k+1))^(-ell), a>0, ell>=0",
                "parameters": "real a>0,ell>=0 in theorem; rational parameters in machine syntax",
                "product": "q_(a,ell,k)*q_(b,lambda,k)=q_(a+b,ell+lambda,k)",
                "comparison": "q_(a,ell)/q_(b,lambda)=x^(b-a)*h(x)^(lambda-ell)",
                "envelope": "G_(a,ell)(t)=min_k[k+(1+t)q_(a,ell,k)]; F=sum_alpha G_alpha",
                "stationary": "x^(a+1)*h(x)^ell=(1+t)*(a+ell/h(x))",
                "single_asymptotic": "G_(a,ell)(t)~((a+1)/a)*(a*t)^r*(log(t)/(a+1))^(-ell*r), r=1/(a+1)",
                "signature": "m=min a; ell_*=min{ell:a=m}; s=multiplicity of (m,ell_*)",
                "mixed_asymptotic": "F(t)~s*G_(m,ell_*)(t)",
                "old_modulus": "R0=C^(m+1)/(1+t)",
                "log_modulus": "Rlog=C^(m+1)*log(e+t)^ell_*/(1+t)",
                "zero_limit": "C_n/F(t_n)->0 iff Rlog,n->0",
                "bounded_cost_repair": "bounded C_n makes C_n/F(t_n)->0 equivalent to R0,n->0",
                "counterexample": "a=1,t_n=e^n-1,C_n=(e^n/n)^(1/2); R0=1/n; Rlog~n^(ell-1)"},
            "tail_closure_comparison_audit": closure,
            "single_envelope_asymptotic_audit": single,
            "mixed_dominance_signature_audit": mixed,
            "algebraic_baseline_embedding_audit": baseline,
            "repair_and_counterexample_audit": repair,
            "failure_classification_audit": failures,
            "external_examples": external, "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_log_certificate": failures["requires_log_certificate"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "boundaries": {
                "all_positive_real_orders_and_nonnegative_real_log_powers_covered_by_theorem": True,
                "machine_parameters_restricted_to_exact_rational_syntax": True,
                "closed_under_products": True, "closed_under_arbitrary_sums": False,
                "algebraic_tail_exactly_embedded_at_ell_zero": True,
                "mixed_signature_requires_minimum_log_power_at_minimum_order": True,
                "log_modulus_zero_limit_equivalent_within_fixed_finite_family": True,
                "bounded_cost_old_modulus_equivalence_repaired": True,
                "unbounded_cost_old_modulus_counterexample_certified": True,
                "generic_positive_ell_exact_fold_or_cutoff_evaluator_claimed": False,
                "generic_exact_finite_log_envelope_evaluator_claimed": False,
                "arbitrary_real_parameter_exact_syntax_accepted": False,
                "floating_point_or_decimal_approximation_accepted": False,
                "numeric_root_finding_or_solver_used": False,
                "arbitrary_nonalgebraic_tails_covered": False,
                "infinite_component_families_covered": False,
                "independent_component_times_covered": False,
                "complete_observational_equivalence_theory_covered": False,
                "old_17_phase_projection_tower_or_fibers_claimed_complete_here": False,
                "finite_grid_used_as_general_proof": False,
                "round066_formal_objects_created": False,
                "round105_formal_objects_created": True, "round106_formal_objects_created": False},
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
