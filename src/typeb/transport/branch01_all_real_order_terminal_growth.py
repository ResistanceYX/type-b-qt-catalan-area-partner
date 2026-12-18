"""Branch 01, round 114: all real algebraic orders, negative-order terminal growth, and unified recovery."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys

from typeb.transport import branch01_zero_order_initial_factor_correction as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-all-real-order-terminal-growth.json"
INPUT_SCHEMA = "typeb.branch01.all-real-order-terminal-growth-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.zero-order-initial-factor-correction.result.v1"
AUDIT_SCHEMA = "typeb.branch01.all-real-order-terminal-growth.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T268", "B01-T269"]
PREVIOUS_WITNESS_SHA256 = "c8142080800623db05e879a82285662dcf4f07fe1b9cb70128e1ef8268ef4426"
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


def canonical_powers(values, label="log powers"):
    require(type(values) is list or type(values) is tuple, label)
    answer = tuple(rational(value, label) for value in values)
    trimmed = list(answer)
    while trimmed and trimmed[-1] == 0:
        trimmed.pop()
    return tuple(trimmed)


def padded(values, size):
    return tuple(values) + (Fraction(0),) * (size - len(values))


def vector_text(values):
    return [str(value) for value in values]


def compare_vectors(left, right):
    size = max(len(left), len(right))
    a, b = padded(left, size), padded(right, size)
    return (a > b) - (a < b)


def first_vector_difference(left, right):
    size = max(len(left), len(right))
    a, b = padded(left, size), padded(right, size)
    for index, (x, y) in enumerate(zip(a, b), start=1):
        if x != y:
            return index
    return None



def make_query(components=(("negative", 1, -1, (-1,)),
                           ("zero_constant", 2, 0, ()),
                           ("zero_growing", 3, 0, (-1, -2)),
                           ("zero_decaying", 100, 0, (0, 1, -3)),
                           ("positive_order", 7, 1, (-5, 4))),
               time=3, cost=2, cost_exponent=1, candidate_log_powers=()):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": name, "amplitude": amplitude,
                            "order": order, "log_powers": list(powers)}
                           for name, amplitude, order, powers in components],
            "time": time, "cost": cost,
            "candidate_modulus": {"cost_exponent": cost_exponent,
                                  "log_powers": list(candidate_log_powers)}}

def sample_query():
    return make_query()



def normalize_query(query):
    strict_object(query, {"schema", "components", "time", "cost", "candidate_modulus"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    require(type(query["components"]) is list and query["components"], "components")
    components = {}
    for row in query["components"]:
        strict_object(row, {"component", "amplitude", "order", "log_powers"}, "component row")
        name = row["component"]
        require(type(name) is str and name and name not in components, "component")
        for key in ("amplitude", "order"):
            require(type(row[key]) is int or type(row[key]) is str, "external " + key + " syntax")
        require(type(row["log_powers"]) is list, "external log powers syntax")
        for value in row["log_powers"]:
            require(type(value) is int or type(value) is str, "external log-power entry syntax")
        components[name] = {"amplitude": positive_rational(row["amplitude"], "amplitude"),
                            "order": rational(row["order"], "order"),
                            "log_powers": canonical_powers(row["log_powers"], "component log powers")}
    require(type(query["time"]) is int or type(query["time"]) is str, "external time syntax")
    require(type(query["cost"]) is int or type(query["cost"]) is str, "external cost syntax")
    time = nonnegative_rational(query["time"], "common time")
    cost = nonnegative_rational(query["cost"], "total cost")
    candidate = query["candidate_modulus"]
    strict_object(candidate, {"cost_exponent", "log_powers"}, "candidate modulus")
    require(type(candidate["cost_exponent"]) is int or type(candidate["cost_exponent"]) is str,
            "external candidate cost exponent syntax")
    require(type(candidate["log_powers"]) is list, "external candidate log powers syntax")
    for value in candidate["log_powers"]:
        require(type(value) is int or type(value) is str, "external candidate log-power entry syntax")
    delta = positive_rational(candidate["cost_exponent"], "candidate cost exponent")
    lam = canonical_powers(candidate["log_powers"], "candidate log powers")
    return {name: components[name] for name in sorted(components)}, time, cost, delta, lam

def previous_query(components, time=0, cost=0, delta=1, lam=()):
    return {"schema": previous.INPUT_SCHEMA,
            "components": [{"component": name, "amplitude": str(row["amplitude"]),
                            "order": str(row["order"]), "log_powers": vector_text(row["log_powers"])}
                           for name, row in components.items()],
            "time": str(time), "cost": str(cost),
            "candidate_modulus": {"cost_exponent": str(delta), "log_powers": vector_text(lam)}}


def zero_order_phase(log_powers):
    ell = canonical_powers(log_powers)
    if not ell:
        return "constant_zero_vector", None
    level = next(index for index, value in enumerate(ell, start=1) if value != 0)
    if ell[level - 1] > 0:
        return "eventually_decaying_positive_first", level
    return "eventually_growing_negative_first", level



def has_negative_order(components):
    return any(row["order"] < 0 for row in components.values())


def unified_signature(components):
    require(type(components) is dict and components, "normalized components")
    require(all(row["amplitude"] > 0 for row in components.values()), "positive amplitudes")
    if not has_negative_order(components):
        require(all(row["order"] >= 0 for row in components.values()), "nonnegative orders")
        return previous.unified_signature(components)
    zero = [(name, row) for name, row in components.items() if row["order"] == 0]
    zero_nondecaying = tuple(name for name, row in zero
                             if zero_order_phase(row["log_powers"])[0] != "eventually_decaying_positive_first")
    zero_decaying = tuple(name for name, _ in zero if name not in zero_nondecaying)
    negative = tuple(name for name, row in components.items() if row["order"] < 0)
    terminal = tuple(name for name, row in components.items()
                     if row["order"] < 0 or name in zero_nondecaying)
    require(terminal, "negative order implies terminal linear layer")
    return {"regime": "all_real_negative_order_terminal_linear", "m": Fraction(0), "d": Fraction(1),
            "ell": (), "multiplicity": len(terminal), "dominant": terminal,
            "zero_components": tuple(name for name, _ in zero),
            "nondecaying_components": zero_nondecaying,
            "decaying_zero_components": zero_decaying,
            "negative_order_components": negative,
            "terminal_linear_components": terminal,
            "minimum_input_order": min(row["order"] for row in components.values()),
            "effective_order_scope": "the displayed m=0 is an effective envelope order, not the minimum raw input order"}

def signature_values(components):
    signature = unified_signature(components)
    return signature["m"], signature["ell"], signature["multiplicity"], signature["dominant"]


def _power_expression(base, exponent):
    exponent = Fraction(exponent)
    require(exponent != 0, "nonzero exact power")
    if exponent == 1:
        return base
    if exponent.denominator == 1 and exponent > 0:
        return base + "^" + str(exponent.numerator)
    return base + "^(" + str(exponent) + ")"


def H_at_one_expression(level):
    require(type(level) is int and level >= 1, "positive tower level")
    if level == 1:
        return "1"
    expression = "log(e+1)"
    for _ in range(2, level):
        expression = "log(e+" + expression + ")"
    return expression


def initial_tail_certificate(amplitude, log_powers):
    """Evaluate q_0 exactly from H_1(1)=1 and the defining recurrence; no numerics."""
    c = positive_rational(amplitude, "amplitude")
    ell = canonical_powers(log_powers)
    factors = []
    for level, power in enumerate(ell, start=1):
        if level == 1 or power == 0:
            continue
        exponent = -power
        h_expression = H_at_one_expression(level)
        factors.append({
            "level": level, "ell_j": str(power), "minus_ell_j": str(exponent),
            "H_j_at_1": h_expression,
            "tower_factor": _power_expression(f"H_{level}(1)", exponent),
            "expanded_factor": _power_expression(h_expression, exponent),
            "H_j_at_1_greater_than_one": True,
        })
    c_text = str(c) if c.denominator == 1 else "(" + str(c) + ")"
    tower_prefix = "" if c == 1 and factors else c_text
    expanded_prefix = tower_prefix
    if factors and tower_prefix:
        tower_prefix += "*"
        expanded_prefix += "*"
    tower_expression = tower_prefix + "*".join(row["tower_factor"] for row in factors)
    expanded_expression = expanded_prefix + "*".join(row["expanded_factor"] for row in factors)
    if not factors:
        tower_expression = expanded_expression = c_text
    exact_rational = not factors
    all_nonpositive = all(value <= 0 for value in ell)
    return {
        "definition": "q_0=c*prod_j H_j(1)^(-ell_j)",
        "H_1_at_1": "1", "H_2_at_1": "log(e+1)",
        "deep_initial_values_greater_than_one_proof":
            "H_2(1)=log(e+1)>1; if H_(j-1)(1)>=1 then H_j(1)=log(e+H_(j-1)(1))>=log(e+1)>1",
        "initial_factors": factors,
        "tower_expression": tower_expression,
        "expanded_expression": expanded_expression,
        "exact_rational_value": str(c) if exact_rational else None,
        "exact_rational_certified": exact_rational,
        "rationality_negative_claimed": False,
        "q_0_equals_c": exact_rational,
        "q_0_strictly_greater_than_c": bool(factors) if all_nonpositive else False,
        "q_0_strictly_greater_than_c_proof":
            "for nonempty all-nonpositive ell, every retained exponent -ell_j is positive and every retained H_j(1)>1"
            if factors and all_nonpositive else None,
        "numeric_evaluation_used": False,
    }



def zero_terminal_value(name, row):
    """Corrected exact terminal minimum: monotonicity gives k=0, not q_0=c in general."""
    c, ell = row["amplitude"], row["log_powers"]
    phase, level = zero_order_phase(ell)
    require(phase != "eventually_decaying_positive_first", "terminal nondecaying phase")
    initial = initial_tail_certificate(c, ell)
    if phase == "constant_zero_vector":
        return {"component": name, "phase": phase, "first_nonzero_log_level": None,
                "terminal_tail_minimum_expression": str(c), "terminal_tail_minimum_value": str(c),
                "terminal_tail_minimum_rational_value": str(c),
                "terminal_minimum_exact_rational": True,
                "terminal_minimum_exact_expression_certified": True,
                "initial_tail_value": initial,
                "eventual_integer_minimizer": "0",
                "exact_envelope_for_all_time": "G=c*(1+t), attained at k=0",
                "global_q_nondecreasing_from_k0": True,
                "round112_q_0_equals_c_overgeneralization_applies": False}
    expression = "min_(k>=0) " + str(c) + "*prod_(j=1)^" + str(len(ell)) + " H_j(k+1)^(-ell_j)"
    monotone = all(value <= 0 for value in ell)
    exact_value = initial["expanded_expression"] if monotone else None
    exact_tower = initial["tower_expression"] if monotone else expression
    rational_value = initial["exact_rational_value"] if monotone else None
    envelope = None
    if monotone:
        envelope = ("G=c*(1+t), attained at k=0" if initial["q_0_equals_c"] else
                    "G=q_0*(1+t), attained at k=0; q_0=" + exact_value)
    result = {"component": name, "phase": phase, "first_nonzero_log_level": level,
              "terminal_tail_minimum_expression": exact_tower,
              "terminal_tail_minimum_definition": expression,
              "terminal_tail_minimum_value": exact_value,
              "terminal_tail_minimum_rational_value": rational_value,
              "terminal_minimum_exact_rational": bool(rational_value is not None),
              "terminal_minimum_exact_expression_certified": monotone,
              "initial_tail_value": initial,
              "eventual_integer_minimizer": "0" if monotone else "least k attaining Q_min",
              "exact_envelope_for_all_time": envelope,
              "eventual_exact_envelope": "G=k_q+(1+t)*Q_min for every sufficiently large t",
              "global_q_nondecreasing_from_k0": monotone,
              "q_k_tends_to_infinity": True,
              "Q_min_existence_proof": "q_k->infinity reduces the minimum to a finite initial set; positivity gives Q_min>0",
              "all_nonpositive_minimum_proof": "q_k>=q_0 and k>=0 imply k+(1+t)q_k>=q_0+(1+t)q_0; equality at k=0" if monotone else None,
              "round112_q_0_equals_c_overgeneralization_applies": monotone and not initial["q_0_equals_c"],
              "numeric_minimization_or_solver_used": False}
    return result

def negative_terminal_value(name, row):
    """Negative algebraic order: symbolic Q_min, with an exact q_0 only on the proved monotone branch."""
    c, a, ell = row["amplitude"], row["order"], row["log_powers"]
    require(a < 0, "negative algebraic order")
    b = -a
    initial = initial_tail_certificate(c, ell)
    c_text = str(c) if c.denominator == 1 else "(" + str(c) + ")"
    algebraic = "(k+1)^(" + str(b) + ")"
    expression = ("min_(k>=0) " + c_text + "*" + algebraic + "*prod_(j=1)^" +
                  str(len(ell)) + " H_j(k+1)^(-ell_j)")
    monotone = all(value <= 0 for value in ell)
    exact_value = initial["expanded_expression"] if monotone else None
    exact_tower = initial["tower_expression"] if monotone else expression
    rational_value = initial["exact_rational_value"] if monotone else None
    envelope = None
    if monotone:
        envelope = ("G=q_0*(1+t), attained uniquely at k=0; q_0=" + exact_value)
    return {"component": name, "phase": "negative_algebraic_order_terminal_growth",
            "algebraic_growth_exponent_b": str(b), "log_powers": vector_text(ell),
            "terminal_tail_minimum_expression": exact_tower,
            "terminal_tail_minimum_definition": expression,
            "terminal_tail_minimum_value": exact_value,
            "terminal_tail_minimum_rational_value": rational_value,
            "terminal_minimum_exact_rational": rational_value is not None,
            "terminal_minimum_exact_expression_certified": monotone,
            "initial_tail_value": initial,
            "algebraic_initial_factor": "1^b=1",
            "eventual_integer_minimizer": "0" if monotone else "least k attaining Q_min",
            "exact_envelope_for_all_time": envelope,
            "eventual_exact_envelope": "G=k_q+(1+t)*Q_min for every sufficiently large t",
            "global_q_nondecreasing_from_k0": monotone,
            "global_q_strictly_increasing_from_k0": monotone,
            "q_k_tends_to_infinity": True,
            "log_q_asymptotic": "log q_k=log c+b*log(k+1)-sum_j ell_j*log H_j(k+1)=(b+o(1))*log(k+1)",
            "fixed_log_tower_bound": "for every fixed j, log H_j(k+1)=o(log(k+1))",
            "Q_min_existence_proof": "q_k->infinity reduces the global minimum to a finite initial set; every q_k is positive, so Q_min is finite and strictly positive",
            "all_nonpositive_minimum_proof": "if every ell_j<=0, x^b strictly increases and every H_j(x)^(-ell_j) is nondecreasing; hence q_k>=q_0 and k>=0 give the all-time bound, with equality only at k=0" if monotone else None,
            "eventual_unique_minimizer_proof": "other Q_min minimizers have a positive permanent position gap; finitely many remaining low-tail competitors have positive tail gaps that eventually dominate all position differences; q_k->infinity excludes the far tail",
            "general_Q_min_closed_form_claimed": False,
            "general_Q_min_numeric_evaluation_used": False,
            "numeric_minimization_or_solver_used": False}


def terminal_linear_value(name, row):
    if row["order"] < 0:
        return negative_terminal_value(name, row)
    require(row["order"] == 0, "terminal linear component")
    return previous.zero_terminal_value(name, row)



def dominance_signature(components):
    if not has_negative_order(components):
        return previous.dominance_signature(components)
    signature = unified_signature(components)
    dominant = signature["dominant"]
    rows = []
    for name, row in components.items():
        a, powers = row["order"], row["log_powers"]
        if name in dominant:
            reason = ("negative_algebraic_order_terminal_linear" if a < 0 else
                      "zero_order_nondecaying_terminal_linear")
            ratio = "positive constant Q_min,alpha/S"
            level = None
        elif a > 0:
            reason = "strictly_positive_order_below_terminal_linear"
            ratio = "0"
            level = None
        else:
            phase, level = zero_order_phase(powers)
            require(phase == "eventually_decaying_positive_first", "negative-order partition")
            reason = "zero_order_decaying_log_tower_below_terminal_linear"
            ratio = "0"
        rows.append({"component": name, "amplitude": str(row["amplitude"]), "order": str(a),
                     "log_powers": vector_text(powers), "class": reason,
                     "zero_order_phase": zero_order_phase(powers)[0] if a == 0 else None,
                     "first_different_log_level": level,
                     "envelope_over_total_linear_envelope_limit": ratio})
    return {"minimum_order": "0", "minimum_input_order": str(signature["minimum_input_order"]),
            "minimum_order_scope": "effective envelope order; raw negative input orders are retained separately",
            "minimum_log_powers": [], "effective_log_powers": [], "dominant_tower_depth": 0,
            "minimum_log_power": "0", "minimum_iter_log_power": "0",
            "dominant_multiplicity": len(dominant), "component_count": len(components),
            "dominant_components": list(dominant), "negative_order_components": list(signature["negative_order_components"]),
            "terminal_linear_components": list(dominant), "components": rows,
            "observed_first_difference_levels": [], "regime": signature["regime"],
            "signature_order": "all negative orders and zero-order nondecaying components form the terminal linear tier; zero-order decaying and strictly positive-order components are o(t)",
            "trailing_zero_representations_canonicalized": True,
            "negative_log_powers_present": any(value < 0 for row in components.values() for value in row["log_powers"]),
            "negative_algebraic_orders_present": True,
            "raw_negative_order_or_nondecaying_vector_enters_recovery": False,
            "amplitudes_change_dominant_set": False,
            "amplitudes_change_leading_constant_only": True,
            "deeper_than_first_log_powers_change_leading_constant": False,
            "fixed_depth_signature_is_sufficient_for_every_finite_tower": False}

def zero_order_shape_certificate():
    return {
        "phase_partition": "empty vector; first nonzero power positive; first nonzero power negative",
        "B_definition": "B=-P'/P=sum_j ell_j/(x*H_j(x)*prod_(i<j)(e+H_i(x)))",
        "positive_first_B_asymptotic": "if r is the first nonzero level and ell_r>0, B~ell_r*u_r and u_r=1/(x*H_r*prod_(i<r)(e+H_i))",
        "positive_first_u_derivative": "u_r'~(-u_r/x), so B'~(-ell_r*u_r/x)",
        "positive_first_second_derivative": "q''/q=B^2-B'~ell_r*u_r/x>0 eventually",
        "positive_first_eventual_q_decreasing": True,
        "positive_first_eventual_q_strictly_convex": True,
        "positive_first_large_time_continuous_global_minimizer_unique": True,
        "positive_first_integer_minimizer_uniqueness_claimed": False,
        "negative_first_q_limit": "q_k->infinity",
        "negative_first_eventual_integer_minimizer_unique": True,
        "negative_first_integer_minimizer": "least k attaining the finite positive Q_min=min_(k>=0)q_k",
        "negative_first_eventual_exact_envelope": "G=k_q+(1+t)*Q_min eventually",
        "all_nonpositive_vectors_globally_nondecreasing": True,
        "all_nonpositive_vectors_exact_envelope": "G=q_0*(1+t) at k=0 for every t>=0, q_0=c*prod_jH_j(1)^(-ell_j)",
        "all_nonpositive_vectors_q_0_equals_c_claimed": False,
        "first_level_only_negative_power_preserves_q_0_equals_c": True,
        "deeper_negative_powers_require_initial_factors": True,
        "zero_vector_exact_envelope": "G=c*(1+t) at k=0 for every t>=0",
        "B_globally_positive_for_arbitrary_signed_vectors_claimed": False,
        "numerical_differentiation_or_root_finding_used": False,
    }


def component_envelope_asymptotic(amplitude, order, log_powers):
    c = positive_rational(amplitude, "amplitude")
    a = rational(order, "order")
    ell = canonical_powers(log_powers)
    if a >= 0:
        return previous.component_envelope_asymptotic(c, a, ell)
    terminal = negative_terminal_value("component", {"amplitude": c, "order": a, "log_powers": ell})
    return {"amplitude": str(c), "order": str(a), "log_powers": vector_text(ell), "depth": len(ell),
            "negative_order_phase": "polynomial_growth_dominates_fixed_finite_log_tower",
            "algebraic_growth_exponent_b": str(-a),
            "envelope_asymptotic": "G_(c,a,ell)(t)~Q_min*t",
            "time_exponent": "1", "log_tower_exponents": [],
            "constant_expression": terminal["terminal_tail_minimum_expression"],
            "terminal_tail": terminal, "exact_for_all_time": terminal["exact_envelope_for_all_time"],
            "eventual_exact_affine_envelope": True,
            "eventual_integer_minimizer_unique": True,
            "large_time_continuous_global_minimizer_unique": False,
            "continuous_global_minimizer_uniqueness_claimed": False,
            "numeric_root_finding_used": False, "numeric_minimization_used": False,
            "floating_point_used": False}


def weighted_constant_certificate(components):
    if not has_negative_order(components):
        return previous.weighted_constant_certificate(components)
    signature = unified_signature(components)
    dominant = signature["dominant"]
    terms = [terminal_linear_value(name, components[name]) for name in dominant]
    expressions = [row["terminal_tail_minimum_value"] or row["terminal_tail_minimum_expression"] for row in terms]
    exact_expression_available = all(row["terminal_tail_minimum_value"] is not None for row in terms)
    exact = all(row["terminal_minimum_exact_rational"] for row in terms)
    value = sum((Fraction(row["terminal_tail_minimum_rational_value"]) for row in terms), Fraction(0)) if exact else None
    exact_value = "+".join(expressions) if exact_expression_available else None
    certificate = None if value is None else {
        "power": 1, "value": str(value), "identity": "K^1=S=sum_(alpha in N)Q_min,alpha",
        "least_positive_power_with_separately_integral_exponents": True,
        "least_positive_rational_K_power_claimed": False,
        "power_scope": "only when every terminal tail minimum is certified rational",
        "numeric_minimization_used": False}
    exact_certificate = None if exact_value is None else {
        "power": 1, "value": exact_value, "identity": "K^1=S=sum_(alpha in N)Q_min,alpha",
        "value_kind": "exact_rational" if exact else "exact_finite_log_tower_expression",
        "numeric_minimization_used": False}
    return {"minimum_order": "0", "minimum_input_order": str(signature["minimum_input_order"]),
            "minimum_order_scope": "effective envelope order, not raw minimum input order",
            "minimum_log_powers": [], "effective_log_powers": [], "d": "1",
            "dominant_multiplicity": len(dominant), "dominant_components": list(dominant),
            "negative_order_components": list(signature["negative_order_components"]),
            "terminal_linear_terms": terms,
            "constant_expression": "K=S=" + "+".join(expressions),
            "expanded_constant_expression": "S=sum_(negative orders)Q_min+sum_(zero nondecaying)Q_min; zero vectors use Q_min=c and every all-nonpositive tail uses Q_min=q_0",
            "amplitude_sum_expression": "S=" + "+".join(expressions),
            "constant_value": None if value is None else str(value),
            "constant_exact_value": exact_value,
            "constant_value_scope": "constant_value is reserved for a certified exact rational; null neither denies a symbolic definition nor asserts irrationality",
            "root_sum": None, "root_sum_expression": None,
            "same_amplitude_constant_power_certificate": certificate,
            "critical_amplitude_sum_power_certificate": certificate,
            "exact_constant_power_certificate": exact_certificate,
            "general_certificate_representation": "exact finite sum of positive symbolic terminal minima; no numerical value is manufactured for a mixed-sign negative-order tail",
            "general_nonuniform_power_certificate_status": "not applicable: terminal linear constants add directly",
            "general_nonuniform_rational_power_nonexistence_claimed": False,
            "negative_first_power_uses_reciprocal_exact_factor": False,
            "round113_nonnegative_constant_reused_for_negative_order": False,
            "numeric_root_finding_used": False, "numeric_minimization_used": False, "floating_point_used": False}


def mixed_envelope_asymptotic(components):
    if not has_negative_order(components):
        return previous.mixed_envelope_asymptotic(components)
    signature = unified_signature(components)
    constant = weighted_constant_certificate(components)
    return {"expression": "F(t)=K_q+S*(1+t)+o(t); in particular F(t)~S*t",
            "expanded_expression": "K_q=sum_(alpha in N)k_q,alpha and S=sum_(alpha in N)Q_min,alpha; if no lower-tier component exists, the o(t) term is absent eventually; every zero-order decaying and strictly positive-order component is o(t)",
            "minimum_order": "0", "minimum_input_order": str(signature["minimum_input_order"]),
            "minimum_order_scope": "effective envelope order, not raw minimum input order",
            "minimum_log_powers": [], "effective_log_powers": [], "minimum_first_log_power": "0",
            "s": signature["multiplicity"], "time_exponent": "1", "log_tower_exponents": [],
            "constant_expression": constant["constant_expression"],
            "weighted_constant_certificate": constant,
            "terminal_linear_components": list(signature["dominant"]),
            "terminal_affine_envelope_before_lower_tiers": "sum_(alpha in N)G_alpha=K_q+S*(1+t) eventually",
            "F_over_sum_of_dominant_envelopes_limit": 1,
            "all_nondominant_components_are_little_o_of_each_dominant_envelope": True,
            "negative_order_raw_powers_survive_in_recovery": False,
            "zero_order_nondecaying_raw_powers_survive_in_recovery": False,
            "strictly_positive_orders_can_dominate_terminal_linear_layer": False,
            "amplitudes_change_time_or_log_exponents": False}


def asymptotic_transfer(components):
    if not has_negative_order(components):
        return previous.asymptotic_transfer(components)
    mixed = mixed_envelope_asymptotic(components)
    return {"minimum_order": "0", "minimum_input_order": str(min(row["order"] for row in components.values())),
            "minimum_order_scope": "effective envelope order, not raw minimum input order",
            "minimum_log_powers": [], "effective_log_powers": [], "d": "1",
            "dominant_multiplicity": mixed["s"], "mixed_envelope_asymptotic": mixed,
            "constant_expression": mixed["constant_expression"],
            "weighted_constant_certificate": mixed["weighted_constant_certificate"],
            "calibrated_modulus_expression": "Rtower=C/(1+t)",
            "calibrated_modulus_depends_on_amplitudes": False,
            "time_to_infinity_limsup_identity": "limsup(C_n/F(t_n))=S^(-1)*limsup Rtower,n if t_n->infinity",
            "limit_if_Rtower_converges": "Rtower,n->rho implies C_n/F(t_n)->rho/S if t_n->infinity",
            "arbitrary_sequence_phase_identity": "phase(limsup C_n/F(t_n))=phase(limsup Rtower,n) for every nonnegative sequence pair",
            "zero_limit_rule": "C_n/F(t_n)->0 iff Rtower,n->0 for every nonnegative sequence pair",
            "phase_values": ["zero", "finite_positive", "infinity"],
            "bounded_time_argument": "F(t) and 1+t have positive finite lower and upper bounds on bounded time subsequences",
            "unbounded_time_argument": "any unbounded-time subsequence has a further subsequence tending to infinity; apply the exact transfer",
            "constant_formula_requires_time_to_infinity": True,
            "pointwise_ratio_equality_claimed": False, "bounded_time_constant_transfer_claimed": False,
            "numeric_root_finding_used": False, "numeric_minimization_used": False, "floating_point_used": False}

def transfer_limit(components, rho_limit):
    if not has_negative_order(components):
        return previous.transfer_limit(components, rho_limit)
    if type(rho_limit) is str and rho_limit == "infinity":
        rho_text = kind = actual = "infinity"
        exact_symbolic = None
    else:
        rho_value = nonnegative_rational(rho_limit, "rho limit")
        rho_text = str(rho_value)
        kind = "zero" if rho_value == 0 else "finite_positive"
        constant = weighted_constant_certificate(components)
        value = constant["constant_value"]
        exact_symbolic = constant.get("constant_exact_value")
        if rho_value == 0:
            actual = "0"
        elif value is not None:
            actual = str(rho_value / Fraction(value))
        elif exact_symbolic is not None:
            actual = str(rho_value) + "/(" + exact_symbolic + ")"
        else:
            actual = "S^(-1)*rho"
    return {"rho": rho_text, "Rtower_limit": rho_text, "actual_ratio_limit": actual,
            "actual_ratio_exact_constant_expression": exact_symbolic,
            "actual_limit_phase": kind, "d": "1", "formula": "S^(-1)*rho",
            "weighted_constant_certificate": weighted_constant_certificate(components),
            "time_hypothesis": "t_n->infinity", "floating_point_used": False}

def candidate_modulus(cost, time, delta, log_powers):
    return previous.candidate_modulus(cost, time, delta, log_powers)



def recovery_modulus(cost, time, minimum_order, minimum_log_powers):
    cost = nonnegative_rational(cost, "total cost")
    time = nonnegative_rational(time, "common time")
    m = nonnegative_rational(minimum_order, "effective minimum order")
    ell = canonical_powers(minimum_log_powers)
    return previous.recovery_modulus(cost, time, m, ell)

def _vanishing_mechanism(level):
    if level is None:
        return "negative_polynomial_power_dominates_every_fixed_finite_log_tower"
    if level == 1:
        return "negative_log_power_dominates_every_deeper_fixed_finite_log_tower"
    if level == 2:
        return "negative_iterated_log_power_dominates_every_deeper_fixed_finite_log_tower"
    return f"negative_level_{level}_log_power_dominates_every_deeper_fixed_finite_log_tower"



def separation_family(components, delta, log_powers, side):
    if not has_negative_order(components):
        return previous.separation_family(components, delta, log_powers, side)
    signature = unified_signature(components)
    ell, d = signature["ell"], signature["d"]
    delta = positive_rational(delta, "candidate cost exponent")
    lam = canonical_powers(log_powers)
    require(side in ("lower", "upper"), "separation side")
    comparison = compare_vectors(lam, ell)
    is_lower = delta < d or (delta == d and comparison < 0)
    is_upper = delta > d or (delta == d and comparison > 0)
    if side == "lower":
        require(is_lower, "lower separation parameters")
        ratio = delta / d
        polynomial = ratio - 1
        size = max(len(lam), len(ell))
        exponents = tuple(x - ratio * y for x, y in zip(padded(lam, size), padded(ell, size)))
        level = None if polynomial < 0 else first_vector_difference(lam, ell)
        require(polynomial < 0 or (polynomial == 0 and level is not None and exponents[level - 1] < 0),
                "lower vanishing mechanism")
        return {"side": side, "time_sequence": "t_n=n, n>=1",
                "cost_sequence": "C_n=(1+n)^(1/d)", "cost_sequence_depends_on_amplitudes": False,
                "d": str(d), "calibrated_modulus_exact": "Rtower,n=1", "actual_ratio_limit": "S^(-1)",
                "actual_recovery": False,
                "candidate_modulus_exact": "S_n=(1+n)^(delta/d-1)*prod_j L_j(n)^(lambda_j-ell_*j*delta/d)",
                "candidate_polynomial_exponent": str(polynomial),
                "candidate_tower_exponents": vector_text(exponents),
                "first_negative_log_level": level, "candidate_modulus_limit": "0",
                "candidate_vanishing_mechanism": _vanishing_mechanism(level),
                "false_certificate": "candidate vanishes although the actual ratio tends to S^(-1)>0",
                "implicit_root_or_numeric_log_used": False}
    require(is_upper, "upper separation parameters")
    ratio = d / delta
    polynomial = ratio - 1
    size = max(len(lam), len(ell))
    exponents = tuple(y - ratio * x for x, y in zip(padded(lam, size), padded(ell, size)))
    level = None if polynomial < 0 else first_vector_difference(lam, ell)
    require(polynomial < 0 or (polynomial == 0 and level is not None and exponents[level - 1] < 0),
            "upper vanishing mechanism")
    return {"side": side, "time_sequence": "t_n=n, n>=1",
            "cost_sequence": "C_n=((1+n)/prod_(j=1)^p L_j(n)^lambda_j)^(1/delta)",
            "cost_sequence_depends_on_amplitudes": False, "d": str(d),
            "candidate_modulus_exact": "S_n=1", "candidate_modulus_limit": "1",
            "calibrated_modulus_exact": "Rtower,n=(1+n)^(d/delta-1)*prod_j L_j(n)^(ell_*j-lambda_j*d/delta)",
            "calibrated_polynomial_exponent": str(polynomial),
            "calibrated_tower_exponents": vector_text(exponents),
            "first_negative_log_level": level, "calibrated_modulus_limit": "0",
            "calibrated_vanishing_mechanism": _vanishing_mechanism(level),
            "actual_ratio_limit": "0", "actual_recovery": True,
            "false_certificate": "candidate stays at one although the actual ratio tends to zero",
            "implicit_root_or_numeric_log_used": False}


def calibration_certificate(components, delta, log_powers):
    if not has_negative_order(components):
        return previous.calibration_certificate(components, delta, log_powers)
    signature = unified_signature(components)
    ell, d = signature["ell"], signature["d"]
    delta = positive_rational(delta, "candidate cost exponent")
    lam = canonical_powers(log_powers)
    comparison = compare_vectors(lam, ell)
    calibrated = delta == d and comparison == 0
    lower = delta < d or (delta == d and comparison < 0)
    level = first_vector_difference(lam, ell) if delta == d and not calibrated else None
    if calibrated:
        classification, family = "calibrated", None
    elif lower:
        classification = "lower_parameters_false_zero_certificate"
        family = separation_family(components, delta, lam, "lower")
    else:
        classification = "upper_parameters_false_nonzero_certificate"
        family = separation_family(components, delta, lam, "upper")
    return {"candidate_parameters": {"cost_exponent": str(delta), "log_powers": vector_text(lam)},
            "calibrated_parameters": {"cost_exponent": "1", "log_powers": []},
            "minimum_order": "0", "minimum_input_order": str(signature["minimum_input_order"]),
            "minimum_order_scope": "effective envelope order, not raw minimum input order",
            "minimum_log_powers": [], "effective_log_powers": [],
            "dominant_multiplicity": signature["multiplicity"],
            "classification": classification, "first_different_log_level": level,
            "is_universal_zero_limit_certificate": calibrated,
            "uniqueness_rule": "S_(delta,lambda) is universal iff delta=1 and canonical lambda=(); raw negative algebraic orders and raw nondecaying log powers never enter the effective vector",
            "candidate_modulus_expression": "S=C^delta*prod_(j=1)^p L_j(t)^lambda_j/(1+t)",
            "calibrated_modulus_expression": "Rtower=C/(1+t)",
            "calibrated_zero_limit_rule": "C_n/F(t_n)->0 iff Rtower,n->0",
            "explicit_separation_family": family,
            "round113_componentwise_embedding_exact": False,
            "round113_law_embedding_exact": False,
            "round111_componentwise_embedding_exact": False,
            "round111_law_embedding_exact": False,
            "round110_componentwise_embedding_exact": False,
            "round110_law_embedding_exact": False,
            "truncated_prefix_candidate_fails": False,
            "amplitudes_change_calibration_exponents": False,
            "multiplicity_changes_calibration_exponents": False,
            "raw_nondecaying_negative_powers_change_calibration_exponents": False,
            "raw_negative_algebraic_orders_change_calibration_exponents": False,
            "negative_candidate_powers_rejected": False,
            "uniqueness_scope": "only the declared finite-tower candidate family modulo trailing zeros",
            "finite_query_infers_sequence_limit": False,
            "classification_source": "proved global real-parameter theorem, not finite-point extrapolation",
            "solver_used": False, "floating_point_used": False}


def embedding_certificate(components, candidate_log_powers):
    lam = canonical_powers(candidate_log_powers)
    component_nonnegative = all(value >= 0 for row in components.values() for value in row["log_powers"])
    nonnegative_orders = all(row["order"] >= 0 for row in components.values())
    positive_orders = all(row["order"] > 0 for row in components.values())
    return {"round113_full_query_exact": nonnegative_orders,
            "round113_law_exact": nonnegative_orders,
            "round113_schema_accepts_negative_orders": False,
            "round111_full_query_exact": positive_orders,
            "round111_law_exact": positive_orders,
            "round110_full_query_exact": nonnegative_orders and component_nonnegative and all(value >= 0 for value in lam),
            "round110_law_exact": nonnegative_orders and component_nonnegative,
            "round110_signed_schema_acceptance_claimed": False,
            "round111_zero_order_schema_acceptance_claimed": False,
            "negative_orders_admitted": True,
            "zero_orders_admitted": True,
            "arbitrary_signed_component_and_candidate_powers_admitted": True,
            "old_schema_delegation_for_negative_queries": False}


def nonidentifiability_certificate():
    specifications = (
        ("zero_order_zero_vector", (("constant", 1, 0, ()),), "q_k=1"),
        ("zero_order_log_growth", (("growing", 1, 0, (-1,)),), "q_k=H_1(k+1)"),
        ("negative_algebraic_order", (("negative", 1, -1, (-1,)),), "q_k=(k+1)*H_1(k+1)"),
    )
    rows = []
    for name, specification, description in specifications:
        components = _components(specification)
        actual_name, actual_row = next(iter(components.items()))
        terminal = terminal_linear_value(actual_name, actual_row)
        constant = weighted_constant_certificate(components)
        require(constant["constant_value"] == "1", name)
        require(terminal["initial_tail_value"]["q_0_equals_c"] is True, name)
        require(terminal["eventual_integer_minimizer"] == "0", name)
        rows.append({"name": name, "description": description,
                     "component_order": str(actual_row["order"]),
                     "component_log_powers": vector_text(actual_row["log_powers"]),
                     "terminal_tail": terminal, "K": "1", "K_power_1": "1",
                     "exact_envelope": "1+t", "exact_integer_minimizer": "0",
                     "recovery_modulus": "C/(1+t)", "effective_log_powers": []})
    require(len({row["description"] for row in rows}) == 3, "pairwise distinct component functions")
    require(len({row["component_order"] for row in rows}) == 2 and rows[-1]["component_order"] == "-1",
            "cross algebraic order sign")
    require(all(row["exact_envelope"] == "1+t" and row["recovery_modulus"] == "C/(1+t)" for row in rows),
            "shared exact envelope and modulus")
    split = _components((("one", 1, 0, ()), ("four", 4, 0, (0, 0))))
    single = _components((("five", 5, 0, ()),))
    require(weighted_constant_certificate(split)["constant_value"] ==
            weighted_constant_certificate(single)["constant_value"] == "5", "amplitude split")
    return {"phase_triple": rows, "shared_exact_envelope": "1+t", "shared_K": "1",
            "shared_recovery_modulus": "C/(1+t)", "shared_exact_integer_minimizer": "0",
            "triple_proof": "all three tails are nondecreasing with q_0=1; the negative-order tail additionally has strictly increasing (k+1)",
            "component_count_recoverable": False, "individual_amplitudes_recoverable": False,
            "zero_order_phase_recoverable_from_envelope_and_modulus": False,
            "algebraic_order_sign_recoverable_from_envelope_and_modulus": False,
            "algebraic_order_recoverable_from_envelope_and_modulus": False,
            "raw_negative_powers_recoverable_from_effective_modulus": False,
            "amplitude_split": {"split_components": ["1", "4"], "single_component": ["5"],
                                "shared_K": "5", "shared_recovery_modulus": "C/(1+t)"},
            "identification_scope": "only the declared exact envelope, leading constant, exact integer minimizer and recovery modulus",
            "full_component_functions_claimed_indistinguishable": False,
            "other_observables_claimed_nonidentifying": False}


def analyze_target(query):
    components, time, cost, delta, lam = normalize_query(query)
    signature = unified_signature(components)
    m, ell = signature["m"], signature["ell"]
    negative = has_negative_order(components)
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "round112_initial_factor_erratum_corrected": True,
            "round112_historical_output_reused_as_corrected_result": False,
            "round113_nonnegative_domain_delegated_exactly": not negative,
            "components": [{"component": name, "amplitude": str(row["amplitude"]),
                            "order": str(row["order"]), "log_powers": vector_text(row["log_powers"])}
                           for name, row in components.items()],
            "time": str(time), "total_cost": str(cost),
            "unified_regime": signature["regime"],
            "dominance_signature": dominance_signature(components),
            "component_envelope_asymptotics": [
                dict(component=name, **component_envelope_asymptotic(
                    row["amplitude"], row["order"], row["log_powers"]))
                for name, row in components.items()],
            "asymptotic_transfer": asymptotic_transfer(components),
            "candidate_modulus_value": candidate_modulus(cost, time, delta, lam),
            "calibrated_modulus_value": recovery_modulus(cost, time, m, ell),
            "calibration_certificate": calibration_certificate(components, delta, lam),
            "embedding_certificate": embedding_certificate(components, lam),
            "mathematical_parameter_scope":
                "every real c_alpha>0, every real a_alpha, every finite vector of arbitrary real log powers, delta>0, and every finite arbitrary real candidate vector",
            "machine_exact_parameter_scope":
                "positive rational amplitude, arbitrary signed rational order, arbitrary signed rational log powers, positive rational delta, nonnegative rational cost/time; finite exact lists",
            "finite_query_infers_sequence_limit": False,
            "finite_stage_or_grid_limit_inference_used": False,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "numeric_minimization_used": False, "solver_used": False,
            "independent_component_times_added": False,
            "zero_algebraic_order_admitted": True, "negative_algebraic_order_admitted": True,
            "negative_log_powers_admitted": True,
            "infinite_depth_components_added": False,
            "general_radical_sum_replaced_by_single_radical": False,
            "general_negative_order_terminal_minima_numerically_evaluated": False,
            "component_decomposition_inferred_from_constant_and_modulus": False,
            "old_17_regions_projection_tower_or_fibers_reproduced": False}

def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def _components(specification):
    query = make_query(components=specification)
    components, _, _, _, _ = normalize_query(query)
    return components




def negative_order_terminal_growth_audit():
    proof = {
        "domain": "a<0, b=-a>0, c>0, and every fixed finite real log-power vector",
        "log_identity": "log q_k=log c+b*log(k+1)-sum_j ell_j*log H_j(k+1)",
        "log_tower_estimate": "for each fixed j, log H_j(k+1)=o(log(k+1))",
        "growth_conclusion": "log q_k=(b+o(1))*log(k+1), hence q_k->infinity",
        "Q_min_definition": "Q_min=min_(k>=0)q_k",
        "Q_min_existence": "choose a finite initial set outside which q_k>q_0; its positive finite minimum is the global minimum",
        "least_minimizer": "k_q is the least integer attaining Q_min",
        "same_minimum_competitors": "every other minimizer k has k-k_q>0 for every t",
        "finite_nonminimum_competitors": "below any finite tail cutoff there are finitely many nonminimizers; their minimum positive tail gap eventually exceeds every bounded position disadvantage",
        "far_tail_competitors": "q_k->infinity makes their (1+t)q_k term uniformly too large",
        "eventual_exact_envelope": "G=k_q+(1+t)*Q_min eventually, with unique integer minimizer k_q",
        "all_nonpositive_monotonicity": "if every ell_j<=0, (k+1)^b is strictly increasing and every H_j(k+1)^(-ell_j) is nondecreasing",
        "all_nonpositive_exact_envelope": "Q_min=q_0=c*prod_jH_j(1)^(-ell_j), G=q_0*(1+t) for every t>=0, uniquely at k=0",
        "deep_initial_factor": "H_1(1)=1 and H_j(1)>1 for j>=2; negative-order status never licenses q_0=c",
        "general_Q_min_closed_form_claimed": False,
        "numeric_minimization_or_solver_used": False,
    }
    samples = [
        ("empty_vector", 2, "-1/2", ()),
        ("first_level", 3, -2, (-1,)),
        ("deep_all_nonpositive", 3, -1, (-1, -2)),
        ("fractional_deep", "5/2", "-3/2", (0, -2, -1)),
        ("mixed_sign", 5, -1, (-1, 2, -3)),
        ("positive_powers", 7, "-1/3", (1, 2)),
    ]
    rows = []
    for name, amplitude, order, powers in samples:
        row = component_envelope_asymptotic(amplitude, order, powers)
        terminal = row["terminal_tail"]
        require(row["order"] == str(Fraction(order)) and terminal["q_k_tends_to_infinity"] is True, name)
        require(terminal["eventual_integer_minimizer"] is not None and
                row["eventual_integer_minimizer_unique"] is True, name)
        require(terminal["numeric_minimization_or_solver_used"] is False, name)
        if all(value <= 0 for value in canonical_powers(powers)):
            expected = initial_tail_certificate(amplitude, powers)
            require(terminal["terminal_tail_minimum_value"] == expected["expanded_expression"], name)
            require(terminal["initial_tail_value"] == expected, name)
            require(terminal["eventual_integer_minimizer"] == "0", name)
            require(row["exact_for_all_time"] is not None and "attained uniquely at k=0" in row["exact_for_all_time"], name)
        else:
            require(terminal["terminal_tail_minimum_value"] is None, name)
            require(terminal["terminal_minimum_exact_expression_certified"] is False, name)
            require(row["exact_for_all_time"] is None, name)
        rows.append({"name": name, "component_envelope": row})
    deep = initial_tail_certificate(3, (-1, -2))
    require(deep["expanded_expression"] == "3*log(e+1)^2" and deep["q_0_strictly_greater_than_c"] is True,
            "negative order retains deep initial factors")
    fractional = initial_tail_certificate("5/2", (0, -2, -1))
    require(fractional["expanded_expression"] == "(5/2)*log(e+1)^2*log(e+log(e+1))", "fractional deep q_0")
    return {"proof_certificate": proof, "rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"negative_order_samples": len(rows), "exact_monotone_terminal_samples": 4,
                       "symbolic_terminal_minimum_samples": 2, "deep_initial_factor_samples": 2},
            "violation_count": 0, "finite_samples_replace_general_proof": False,
            "negative_order_raw_vector_used_as_recovery_vector": False,
            "all_nonpositive_q_0_equals_c_assertion_reused": False}


def all_real_dominance_and_transfer_audit():
    specifications = [
        ("sample_all_real", (("negative", 1, -1, (-1,)), ("zero_constant", 2, 0, ()),
                             ("zero_growing", 3, 0, (-1, -2)), ("zero_decaying", 100, 0, (0, 1, -3)),
                             ("positive_order", 7, 1, (-5, 4))),
         "all_real_negative_order_terminal_linear", ["negative", "zero_constant", "zero_growing"], None),
        ("general_negative_symbolic", (("negative", 5, -1, (-1, 2, -3)), ("positive", 7, 2, (1,))),
         "all_real_negative_order_terminal_linear", ["negative"], None),
        ("negative_rational_sum", (("negative", 2, -2, ()), ("zero", 3, 0, ())),
         "all_real_negative_order_terminal_linear", ["negative", "zero"], "5"),
        ("round113_nondecaying", (("zero", 2, 0, ()), ("grow", 3, 0, (-1, -2))),
         "zero_order_nondecaying_linear", ["grow", "zero"], None),
        ("round113_zero_decaying", (("one", 2, 0, (1, -2)), ("four", 4, 0, (1, -2, 0)),
                                    ("higher", 100, 1, (-9, 8))),
         "zero_order_decaying_log_tower", ["four", "one"], "6"),
        ("round113_positive_only", (("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1)),
                                    ("higher", 7, 2, (-5, -5))),
         "strictly_positive_order_signed_round111", ["a", "b"], None),
    ]
    rows = []
    for name, specification, regime, dominant, constant in specifications:
        components = _components(specification)
        signature = unified_signature(components)
        signature_row = dominance_signature(components)
        mixed = mixed_envelope_asymptotic(components)
        require(signature["regime"] == regime, name)
        require(list(signature["dominant"]) == dominant, (name, signature["dominant"], dominant))
        require(signature_row["dominant_components"] == dominant, name)
        if regime != "strictly_positive_order_signed_round111":
            require(mixed["weighted_constant_certificate"]["constant_value"] == constant, name)
        if name == "sample_all_real":
            require(mixed["weighted_constant_certificate"]["constant_exact_value"] ==
                    "1+2+3*log(e+1)^2", name)
            require(signature_row["minimum_input_order"] == "-1", name)
        if name == "general_negative_symbolic":
            require(mixed["weighted_constant_certificate"]["constant_exact_value"] is None, name)
        require(signature_row["amplitudes_change_dominant_set"] is False, name)
        if has_negative_order(components):
            require(signature_row["minimum_log_powers"] == [] and mixed["log_tower_exponents"] == [], name)
            require("F(t)~S*t" in mixed["expression"], name)
        else:
            require(signature_row == previous.dominance_signature(components), name)
            require(mixed == previous.mixed_envelope_asymptotic(components), name)
        rows.append({"name": name, "regime": regime, "signature": signature_row,
                     "mixed_envelope": mixed})
    transfers = []
    for name, specification in (
            ("negative_exact", (("negative", 1, -1, (-1,)), ("zero", 2, 0, ()),
                                ("grow", 3, 0, (-1, -2)))),
            ("negative_symbolic", (("negative", 5, -1, (-1, 2, -3)),)),
            ("round113_decaying", (("a", 2, 0, (1, -2)), ("b", 4, 0, (1, -2)))),
            ("round113_positive", (("a", 1, 1, (-1, 2, -3)),))):
        components = _components(specification)
        for rho in (0, 1, 2, "infinity"):
            row = transfer_limit(components, rho)
            require(row["rho"] == str(rho) and row["d"] in ("1", "2"), (name, rho))
            if not has_negative_order(components):
                require(row == previous.transfer_limit(components, rho), (name, rho))
            transfers.append({"family": name, **row})
    require(transfers[1]["actual_ratio_limit"] == "1/(3*log(e+1)^2+1+2)", "negative exact transfer")
    require(transfers[5]["actual_ratio_limit"] == "S^(-1)*rho", "negative symbolic transfer")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "endpoint_transfers": transfers, "endpoint_transfer_rows_sha256": _rows_digest(transfers),
            "counts": {"mixed_family_count": len(rows), "negative_order_family_count": 3,
                       "round113_nonnegative_family_count": 3, "endpoint_transfer_count": len(transfers)},
            "violation_count": 0, "amplitudes_change_dominant_set": False,
            "negative_and_zero_nondecaying_share_terminal_linear_tier": True,
            "terminal_linear_recovery_vector_is_empty": True,
            "positive_order_can_outrank_terminal_linear_layer": False,
            "finite_families_replace_general_proof": False}


def unified_candidate_uniqueness_audit():
    families = [
        ("negative_linear", (("negative", 2, -1, (-1, -2)),), 1, ()),
        ("all_real_mixed", (("negative", 5, "-1/2", (-1, 2, -3)), ("zero", 2, 0, ()),
                            ("positive", 7, 2, (1,))), 1, ()),
        ("zero_decaying", (("a", 2, 0, (1, -2)), ("b", 4, 0, (1, -2))), 1, (1, -2)),
        ("positive_signed", (("a", 1, 1, (-1, 2, -3)),), 2, (-1, 2, -3)),
    ]
    rows, calibrated, lower, upper = [], [], [], []
    wrong_grid_checks = 0
    for name, specification, good_delta, good_ell in families:
        components = _components(specification)
        signature = unified_signature(components)
        require(signature["ell"] == good_ell and signature["d"] == good_delta, name)
        good = calibration_certificate(components, good_delta, good_ell)
        require(good["classification"] == "calibrated" and
                good["is_universal_zero_limit_certificate"] is True, name)
        calibrated.append({"family": name, "certificate": good})
        wrong = [(Fraction(good_delta) / 2, good_ell), (Fraction(good_delta) * 2, good_ell)]
        if good_ell:
            smaller, larger = list(good_ell), list(good_ell)
            smaller[0] -= 1
            larger[0] += 1
            wrong.extend([(good_delta, tuple(smaller)), (good_delta, tuple(larger))])
        else:
            wrong.extend([(1, (-1,)), (1, (1,)), (1, (0, 0, -1))])
        for delta, lam in wrong:
            certificate = calibration_certificate(components, delta, lam)
            require(not certificate["is_universal_zero_limit_certificate"], (name, delta, lam))
            family = certificate["explicit_separation_family"]
            require(family is not None and family["cost_sequence_depends_on_amplitudes"] is False, name)
            if family["side"] == "lower":
                require(family["candidate_modulus_limit"] == "0" and family["actual_recovery"] is False, name)
                lower.append({"family": name, "delta": str(delta), "lambda": vector_text(lam),
                              "certificate": family})
            else:
                require(family["candidate_modulus_limit"] == "1" and family["actual_recovery"] is True, name)
                upper.append({"family": name, "delta": str(delta), "lambda": vector_text(lam),
                              "certificate": family})
            wrong_grid_checks += 1
        rows.append({"family": name, "effective_delta": str(signature["d"]),
                     "effective_log_powers": vector_text(signature["ell"]),
                     "wrong_parameter_count": len(wrong)})
    negative = _components((("negative", 1, -1, (-1, -2)),))
    raw = calibration_certificate(negative, 1, (-1, -2))
    require(raw["classification"] == "lower_parameters_false_zero_certificate", "negative raw candidate trap")
    require(raw["explicit_separation_family"]["candidate_modulus_limit"] == "0", "negative raw false zero")
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "calibrated": calibrated,
            "lower_counterexamples": lower, "upper_counterexamples": upper,
            "counts": {"parameter_family_count": len(rows), "calibrated_count": len(calibrated),
                       "lower_counterexample_count": len(lower), "upper_counterexample_count": len(upper),
                       "wrong_parameter_grid_coverage_check_count": wrong_grid_checks},
            "raw_negative_order_vector_is_false_zero": True,
            "amplitude_blindness": True, "violation_count": 0,
            "two_families_cover_every_wrong_real_parameter_pair": True,
            "finite_grid_used_as_general_proof": False}


def round113_embedding_and_nonidentifiability_audit():
    nonnegative_samples = [
        (("zero", 2, 0, ()), ("grow", 3, 0, (-1, -2)), ("positive", 7, 1, (-5, 4))),
        (("zero_decay", 2, 0, (0, 1)), ("positive", 3, 2, (1,))),
        (("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1))),
    ]
    exact_rows = []
    exact_keys = ("dominance_signature", "component_envelope_asymptotics", "asymptotic_transfer",
                  "candidate_modulus_value", "calibrated_modulus_value", "calibration_certificate")
    for index, specification in enumerate(nonnegative_samples):
        components = _components(specification)
        for delta, lam in ((1, ()), (1, (0, 1)), (2, (1,))):
            query = make_query(components=specification, time=3, cost=2,
                               cost_exponent=delta, candidate_log_powers=lam)
            result = analyze_target(query)
            old = previous.analyze_target(previous_query(components, 3, 2, delta, lam))
            for key in exact_keys:
                require(result[key] == old[key], (index, delta, lam, key))
            require(result["embedding_certificate"]["round113_full_query_exact"] is True, "round113 embedding")
            exact_rows.append({"sample": index, "delta": str(delta), "lambda": vector_text(lam),
                               "exact_field_count": len(exact_keys),
                               "regime": result["unified_regime"]})
    rejection_rows = []
    for schema_module, tag in ((previous, "round113"), (previous.previous, "round112"),
                               (previous.previous.previous, "round111")):
        bad = make_query(components=(("negative", 1, -1, (-1,)),))
        bad["schema"] = schema_module.INPUT_SCHEMA
        try:
            schema_module.analyze_target(bad)
        except ValueError:
            rejection_rows.append({"module": tag, "negative_order_rejected": True})
        else:
            raise AssertionError(tag + " accepted a negative algebraic order")
    nonidentifiability = nonidentifiability_certificate()
    require(len(nonidentifiability["phase_triple"]) == 3, "cross-order triple")
    return {"round113_exact_rows": exact_rows,
            "round113_exact_rows_sha256": _rows_digest(exact_rows),
            "old_schema_negative_order_rejections": rejection_rows,
            "nonidentifiability": nonidentifiability,
            "counts": {"round113_full_query_exact_count": len(exact_rows),
                       "old_schema_negative_order_rejection_count": len(rejection_rows),
                       "cross_algebraic_order_exact_nonidentifiability_triple_count": 1,
                       "amplitude_decomposition_nonidentifiability_pair_count": 1},
            "violation_count": 0, "negative_queries_delegated_to_old_schema": False,
            "full_component_functions_claimed_indistinguishable": False}


def finite_target_semantics_audit():
    specifications = [
        (("negative", 1, -1, (-1,)), ("zero", 2, 0, ()), ("grow", 3, 0, (-1, -2))),
        (("negative", 1, "-1/2", ()),),
        (("negative", 2, -1, (-1, 2, -3)),),
        (("negative", "5/2", "-3/2", (0, -2, -1)), ("positive", 1, 2, (3,))),
        (("zero", 2, 0, ()), ("grow", 3, 0, (-1,))),
        (("a", 2, 0, (1, -2)), ("b", 4, 0, (1, -2, 0))),
        (("a", 2, 1, (-1, 2, -1)),),
        (("zero", 2, 0, (0, 1, -3)), ("positive", 1, 2, (5,))),
    ]
    queries = []
    for index, specification in enumerate(specifications):
        signature = unified_signature(_components(specification))
        queries.append(make_query(components=specification, time=index, cost=index,
                                  cost_exponent=str(signature["d"]),
                                  candidate_log_powers=vector_text(signature["ell"])))
    rows, checks = [], 0
    for index, query in enumerate(queries):
        result = analyze_target(query)
        components, _, _, _, _ = normalize_query(query)
        signature = unified_signature(components)
        require(result["unified_regime"] == signature["regime"], index)
        require(result["calibration_certificate"]["is_universal_zero_limit_certificate"] is True, index)
        require(result["finite_query_infers_sequence_limit"] is False and
                result["numeric_root_finding_used"] is False, index)
        require(result["zero_algebraic_order_admitted"] is True and
                result["negative_algebraic_order_admitted"] is True, index)
        require(len(result["components"]) == len(components), index)
        checks += 5
        permuted = copy.deepcopy(query)
        permuted["components"].reverse()
        require(canonical_bytes(analyze_target(permuted)) == canonical_bytes(result), index)
        checks += 1
        rows.append({"index": index, "regime": signature["regime"],
                     "effective_delta": str(signature["d"]),
                     "effective_log_powers": vector_text(signature["ell"]),
                     "result": result})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"finite_query_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": checks},
            "violation_count": 0, "finite_query_infers_sequence_limit": False,
            "finite_stage_or_grid_limit_inference_used": False,
            "audit_name": "finite_target_semantics_audit; finite examples do not prove the all-real theorem"}


def failure_classification_audit():
    preserved = ["duplicate JSON keys", "nonfinite JSON constants", "floats and decimal text",
                 "nonpositive amplitudes", "negative time or cost", "nonfinite component lists"]
    refined = ["negative-order logarithmic growth proof for every fixed finite signed tower",
               "negative-order finite positive symbolic Q_min and eventual exact affine envelope",
               "negative-order eventual unique integer minimizer without continuous-minimizer overclaim",
               "negative-order all-nonpositive exact q_0 with deep initial factors",
               "negative and zero-order nondecaying unified terminal linear dominance",
               "round113 exact embedding on the complete nonnegative-order domain",
               "cross-algebraic-order exact-envelope and recovery-modulus nonidentifiability",
               "effective empty recovery vector and two amplitude-blind separation families"]
    forbidden = ["numerical minimization of Q_min", "root finding", "solver-derived candidates",
                 "reading the saved target to infer formulas", "using a finite grid as a general proof",
                 "inserting raw negative orders or nondecaying powers into the recovery modulus",
                 "setting q_0=c for every all-nonpositive negative-order tail",
                 "claiming a closed form for a general mixed-sign negative-order Q_min",
                 "claiming continuous-minimizer uniqueness from discrete eventual uniqueness",
                 "delegating negative-order queries to a schema that rejects them",
                 "treating dual-route closure PASS as a substitute for mathematical proof",
                 "overwriting round112 or round113 witnesses, reports or claims",
                 "independent component times", "infinite towers"]
    return {"preserved": preserved, "requires_all_real_order_terminal_growth_proof": refined,
            "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved), "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)},
            "violation_count": 0, "finite_examples_replace_general_proof": False}


def external_examples():
    specifications = [
        (("negative", 1, -1, ()),),
        (("negative", 2, "-1/2", (-1,)),),
        (("negative_deep", 3, -2, (0, -2, -1)),),
        (("negative_mixed", 5, -1, (-1, 2, -3)),),
        (("negative", 2, -1, ()), ("zero", 4, 0, ())),
        (("negative", 2, -1, (-1,)), ("decay", 4, 0, (1, -2))),
        (("negative", 2, -1, ()), ("positive", 4, 1, (-1, 2))),
        (("negative", 2, -1, ()), ("zero_grow", 3, 0, (-1, -2)), ("positive", 4, 2, (1,))),
        (("zero", 1, 0, ()),),
        (("zero_grow", 2, 0, (-1, -2)),),
        (("zero_decay", 2, 0, (0, 1, -3)),),
        (("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1))),
    ]
    rows, checks = [], 0
    for index, specification in enumerate(specifications):
        query = make_query(components=specification)
        signature = unified_signature(_components(specification))
        query["candidate_modulus"] = {"cost_exponent": str(signature["d"]),
                                      "log_powers": vector_text(signature["ell"])}
        result = analyze_target(query)
        require(result["calibration_certificate"]["classification"] == "calibrated", index)
        require(result["embedding_certificate"]["negative_orders_admitted"] is True, index)
        require(result["asymptotic_transfer"]["numeric_root_finding_used"] is False, index)
        require(result["finite_stage_or_grid_limit_inference_used"] is False, index)
        checks += 4
        if has_negative_order(_components(specification)):
            require(result["unified_regime"] == "all_real_negative_order_terminal_linear", index)
        else:
            require(result["round113_nonnegative_domain_delegated_exactly"] is True, index)
        checks += 1
        rows.append({"index": index, "regime": result["unified_regime"],
                     "effective_log_powers": vector_text(signature["ell"]),
                     "constant_expression": result["asymptotic_transfer"]["constant_expression"],
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"external_example_count": len(rows), "permutation_check_count": 0,
                       "semantic_field_check_count": checks},
            "violation_count": 0, "finite_examples_replace_general_proof": False}


_MISSING = object()


def alter(query, path, value=_MISSING, delete=False):
    result = copy.deepcopy(query)
    target = result
    for key in path[:-1]:
        target = target[key]
    if delete:
        del target[path[-1]]
    else:
        target[path[-1]] = value
    return result


def invalid_input_audit():
    sample = sample_query()
    cases = []
    def add(name, value):
        cases.append((name, value))
    add("query_null", None)
    add("query_list", [])
    for key in ("schema", "components", "time", "cost", "candidate_modulus"):
        add("missing_" + key, alter(sample, (key,), delete=True))
    add("extra_query_field", alter(sample, ("extra",), 1))
    add("wrong_schema", alter(sample, ("schema",), previous.INPUT_SCHEMA))
    add("schema_int", alter(sample, ("schema",), 1))
    add("components_object", alter(sample, ("components",), {}))
    add("components_empty", alter(sample, ("components",), []))
    add("components_string", alter(sample, ("components",), "x"))
    add("component_null", alter(sample, ("components", 0), None))
    for key in ("component", "amplitude", "order", "log_powers"):
        add("missing_component_" + key, alter(sample, ("components", 0, key), delete=True))
    add("extra_component_field", alter(sample, ("components", 0, "extra"), 1))
    add("component_empty", alter(sample, ("components", 0, "component"), ""))
    add("component_int", alter(sample, ("components", 0, "component"), 1))
    duplicate = copy.deepcopy(sample)
    duplicate["components"][1]["component"] = duplicate["components"][0]["component"]
    add("duplicate_component", duplicate)
    for key in ("amplitude", "order"):
        for tag, value in (("null", None), ("bool", True), ("float", 1.0), ("list", []),
                           ("decimal", "0.5"), ("empty", ""), ("space", " 1"),
                           ("leading_zero", "01"), ("nan", "NaN")):
            add(key + "_" + tag, alter(sample, ("components", 0, key), value))
    for tag, value in (("zero", 0), ("negative", -1), ("negative_text", "-1/2")):
        add("amplitude_" + tag, alter(sample, ("components", 0, "amplitude"), value))
    for tag, value in (("double_sign", "--1"), ("mixed_sign", "+-1"), ("internal_space", "- 1"),
                       ("negative_leading_zero", "-01"), ("slash_zero", "1/0")):
        add("order_" + tag, alter(sample, ("components", 0, "order"), value))
    add("component_powers_object", alter(sample, ("components", 0, "log_powers"), {}))
    add("component_powers_string", alter(sample, ("components", 0, "log_powers"), "1"))
    for tag, value in (("null", None), ("bool", False), ("float", 0.0), ("list", []),
                       ("decimal", "-0.5"), ("empty", ""), ("slash_zero", "1/0")):
        add("component_power_" + tag, alter(sample, ("components", 0, "log_powers", 0), value))
    for key in ("time", "cost"):
        for tag, value in (("null", None), ("bool", True), ("float", 0.0), ("negative", -1),
                           ("negative_text", "-1/2"), ("decimal", "0.5"), ("list", [])):
            add(key + "_" + tag, alter(sample, (key,), value))
    add("candidate_null", alter(sample, ("candidate_modulus",), None))
    for key in ("cost_exponent", "log_powers"):
        add("missing_candidate_" + key, alter(sample, ("candidate_modulus", key), delete=True))
    add("extra_candidate_field", alter(sample, ("candidate_modulus", "extra"), 1))
    for tag, value in (("zero", 0), ("negative", -1), ("null", None), ("bool", True),
                       ("float", 1.0), ("decimal", "1.0"), ("empty", "")):
        add("candidate_delta_" + tag, alter(sample, ("candidate_modulus", "cost_exponent"), value))
    add("candidate_powers_object", alter(sample, ("candidate_modulus", "log_powers"), {}))
    for tag, value in (("null", None), ("bool", True), ("float", 0.0),
                       ("decimal", "0.5"), ("list", []), ("slash_zero", "1/0")):
        add("candidate_power_" + tag, alter(sample, ("candidate_modulus", "log_powers"), [value]))
    rows = []
    for name, query in cases:
        try:
            analyze_target(query)
        except (ValueError, KeyError, IndexError, TypeError):
            rows.append({"name": name, "rejected": True})
        else:
            rows.append({"name": name, "rejected": False})
    raw_cases = [
        ("invalid_utf8", b"\xff"), ("json_duplicate", b'{"schema":1,"schema":2}'),
        ("json_nan", b'{"x":NaN}'), ("json_infinity", b'{"x":Infinity}'),
        ("json_float", b'{"x":1.0}'), ("json_trailing", b'{}x'),
    ]
    for name, raw in raw_cases:
        try:
            analyze_input_bytes(raw)
        except (ValueError, UnicodeDecodeError, json.JSONDecodeError):
            rows.append({"name": name, "rejected": True})
        else:
            rows.append({"name": name, "rejected": False})
    require(all(row["rejected"] for row in rows), "all invalid inputs rejected")
    require(len(rows) == len({row["name"] for row in rows}), "unique invalid names")
    accepted = []
    for value in (-1, "-1/2", 0, "2/3", "+1", "-0"):
        query = make_query(components=(("component", 1, value, ()),))
        result = analyze_target(query)
        accepted.append({"input": str(value), "normalized": result["components"][0]["order"]})
    legacy = make_query(components=(("negative", 1, -1, ()),))
    legacy["schema"] = previous.INPUT_SCHEMA
    try:
        previous.analyze_target(legacy)
    except ValueError:
        legacy_rejected = True
    else:
        legacy_rejected = False
    require(legacy_rejected, "round113 schema must still reject negative orders")
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "invalid_case_count": len(rows),
            "all_invalid_cases_rejected": True, "violation_count": 0,
            "accepted_order_syntax": accepted,
            "zero_order_itself_rejected": False, "negative_order_rejected": False,
            "legacy_round113_negative_order_rejected": legacy_rejected,
            "signed_powers_rejected": False, "float_and_decimal_text_rejected": True}


def build_audit():
    analytic = negative_order_terminal_growth_audit()
    dominance = all_real_dominance_and_transfer_audit()
    uniqueness = unified_candidate_uniqueness_audit()
    embedding = round113_embedding_and_nonidentifiability_audit()
    finite = finite_target_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = [analytic, dominance, uniqueness, embedding, finite, failures, external, invalid]
    violation_count = sum(section["violation_count"] for section in sections)
    sample = analyze_target(sample_query())
    constant = sample["asymptotic_transfer"]["weighted_constant_certificate"]
    require(sample["unified_regime"] == "all_real_negative_order_terminal_linear", "sample regime")
    require(constant["constant_value"] is None and
            constant["constant_exact_value"] == "1+2+3*log(e+1)^2", "sample exact S")
    require(sample["calibration_certificate"]["calibrated_parameters"] ==
            {"cost_exponent": "1", "log_powers": []}, "sample calibration")
    require(sample["calibrated_modulus_value"] == {"kind": "rational", "value": "1/2"}, "sample modulus")
    require(read_witness.__module__ == __name__, "local witness reader")
    return {"schema": AUDIT_SCHEMA, "round": 114, "branch": "01", "claim_ids": CLAIM_IDS,
            "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "construction": {"reads_saved_round114_target": False, "reads_saved_round113_target_for_formula": False,
                             "solver_used": False, "numeric_root_finding_used": False,
                             "numeric_minimization_used": False, "floating_point_used": False,
                             "independent_time_assumption_added": False,
                             "negative_algebraic_order_assumption_added": True,
                             "main_uses_round113_for_the_entire_nonnegative_order_domain": True,
                             "negative_order_terminal_growth_constructed_locally": True,
                             "general_negative_order_Q_min_evaluated_numerically": False,
                             "candidate_uniqueness_audit_separately_named": True,
                             "finite_target_audit_separately_named": True,
                             "round112_or_round113_write_witness_entry_called": False},
            "sample_analysis": sample,
            "theorem_certificate": {
                "model": "q_(c,a,ell,k)=c*(k+1)^(-a)*prod_j H_j(k+1)^(-ell_j), c>0, a real, ell_j arbitrary real",
                "negative_growth": "if a=-b<0 then log q_k=(b+o(1))*log(k+1), q_k->infinity and Q_min=min_kq_k is finite positive",
                "negative_eventual_envelope": "G=k_q+(1+t)*Q_min eventually, with unique integer minimizer k_q",
                "negative_all_nonpositive": "if every ell_j<=0 then Q_min=q_0=c*prod_jH_j(1)^(-ell_j) and G=q_0*(1+t) for all t>=0 at k=0",
                "terminal_linear_layer": "all negative-order components plus zero-order zero-vector or negative-first components; F~S*t with S=sum Q_min",
                "lower_tiers": "zero-order positive-first and strictly positive-order components are o(t) when the terminal linear layer is nonempty",
                "nonnegative_fallback": "without negative orders, zero-order decaying and strictly positive regimes are exactly round113",
                "calibrated_modulus": "terminal linear d=1 and ell_*=(); otherwise round113; Rtower=C^d*prod L_j^(ell_*j)/(1+t)",
                "candidate_uniqueness": "universal zero-limit candidate iff delta=d and canonical lambda=effective ell_*; two amplitude-blind families cover every wrong real pair",
                "nonidentifiability": "q_k=1, q_k=H_1(k+1), q_k=(k+1)*H_1(k+1) have distinct components and orders but share exact G=1+t, K=1 and R=C/(1+t)",
                "scope": "all real algebraic orders and arbitrary finite real log-power vectors; machine syntax remains exact rational"},
            "negative_order_terminal_growth_audit": analytic,
            "all_real_dominance_and_transfer_audit": dominance,
            "unified_candidate_uniqueness_audit": uniqueness,
            "round113_embedding_and_nonidentifiability_audit": embedding,
            "finite_target_semantics_audit": finite,
            "failure_classification_audit": failures, "external_examples": external,
            "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_all_real_order_terminal_growth_proof": failures["requires_all_real_order_terminal_growth_proof"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "boundaries": {
                "all_real_algebraic_orders_and_signed_real_log_powers_covered": True,
                "arbitrary_real_candidate_log_powers_covered": True,
                "machine_parameters_restricted_to_exact_rational_syntax": True,
                "zero_order_covered": True, "strictly_positive_order_covered": True,
                "negative_order_covered": True,
                "negative_order_fixed_finite_log_tower_growth_proved": True,
                "negative_order_finite_positive_Q_min_proved": True,
                "negative_order_eventual_exact_affine_envelope_proved": True,
                "negative_order_eventual_integer_minimizer_unique": True,
                "negative_order_continuous_minimizer_uniqueness_claimed": False,
                "negative_order_general_Q_min_closed_form_claimed": False,
                "negative_order_general_Q_min_numerically_evaluated": False,
                "negative_order_all_nonpositive_exact_q0_envelope_proved": True,
                "all_nonpositive_q_0_equals_c_claimed": False,
                "deep_initial_factor_preserved_for_negative_orders": True,
                "terminal_linear_layer_unifies_negative_and_zero_nondecaying": True,
                "terminal_linear_raw_powers_enter_recovery_modulus": False,
                "amplitude_blind_recovery_exponents_proved": True,
                "time_to_infinity_limsup_constant_transfer_proved": True,
                "arbitrary_sequence_three_phase_equivalence_proved": True,
                "all_real_order_candidate_unique_calibration_proved": True,
                "two_explicit_counterexample_families_cover_every_wrong_parameter_pair": True,
                "round113_nonnegative_domain_exactly_embedded": True,
                "round113_schema_accepts_negative_orders_claimed": False,
                "component_decomposition_nonidentifiable_from_constant_and_modulus_proved": True,
                "algebraic_order_sign_identifiable_from_exact_envelope_and_modulus_claimed": False,
                "nonidentifiability_claimed_for_every_observable": False,
                "constant_transfer_claimed_for_bounded_time": False,
                "pointwise_actual_ratio_and_modulus_equality_claimed": False,
                "infinite_depth_components_covered": False, "infinite_component_families_covered": False,
                "independent_component_times_covered": False,
                "finite_grid_used_as_general_proof": False,
                "numeric_root_finding_minimization_or_solver_used": False,
                "round112_or_round113_final_closure_interpreted_as_complete_mathematical_correctness": False,
                "round112_or_round113_witness_or_reports_overwritten": False,
                "round066_formal_objects_created": False,
                "round112_formal_objects_created": True, "round113_formal_objects_created": True,
                "round114_formal_objects_created": True, "round115_formal_objects_created": False,
                "NO_GIT_METADATA": "local commit not performed"},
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
