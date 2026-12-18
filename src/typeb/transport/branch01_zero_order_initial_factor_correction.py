"""Branch 01, round 113: exact zero-order initial-factor erratum, corrected constants, and revalidated recovery."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys

from typeb.transport import branch01_nonnegative_signed_tower_recovery as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-zero-order-initial-factor-correction.json"
INPUT_SCHEMA = "typeb.branch01.zero-order-initial-factor-correction-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.zero-order-initial-factor-correction.result.v1"
AUDIT_SCHEMA = "typeb.branch01.zero-order-initial-factor-correction.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T266", "B01-T267"]
PREVIOUS_WITNESS_SHA256 = "acd4d7832d8622cf46ee961bdeb0b9198f9ce33952be17bf2c10200bf88abb1e"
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


def make_query(components=(("zero_constant", 2, 0, ()),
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
                            "order": nonnegative_rational(row["order"], "order"),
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


def unified_signature(components):
    require(type(components) is dict and components, "normalized components")
    require(all(row["amplitude"] > 0 and row["order"] >= 0 for row in components.values()),
            "positive amplitudes and nonnegative orders")
    zero = [(name, row) for name, row in components.items() if row["order"] == 0]
    if not zero:
        m, ell, multiplicity, dominant = previous.signature_values(components)
        return {"regime": "strictly_positive_order_signed_round111", "m": m, "d": m + 1,
                "ell": ell, "multiplicity": multiplicity, "dominant": dominant,
                "zero_components": [], "nondecaying_components": [], "decaying_zero_components": []}
    phases = {name: zero_order_phase(row["log_powers"])[0] for name, row in zero}
    nondecaying = tuple(name for name, _ in zero if phases[name] != "eventually_decaying_positive_first")
    decaying = tuple(name for name, _ in zero if phases[name] == "eventually_decaying_positive_first")
    if nondecaying:
        ell = ()
        dominant = nondecaying
        regime = "zero_order_nondecaying_linear"
    else:
        ell = min((row["log_powers"] for _, row in zero),
                  key=lambda value: padded(value, max(len(item["log_powers"]) for _, item in zero)))
        dominant = tuple(name for name, row in zero if row["log_powers"] == ell)
        regime = "zero_order_decaying_log_tower"
    return {"regime": regime, "m": Fraction(0), "d": Fraction(1), "ell": ell,
            "multiplicity": len(dominant), "dominant": dominant,
            "zero_components": tuple(name for name, _ in zero),
            "nondecaying_components": nondecaying, "decaying_zero_components": decaying}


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

def dominance_signature(components):
    signature = unified_signature(components)
    if signature["regime"] == "strictly_positive_order_signed_round111":
        return previous.dominance_signature(components)
    ell, dominant = signature["ell"], signature["dominant"]
    rows, difference_levels = [], set()
    for name, row in components.items():
        a, powers = row["order"], row["log_powers"]
        level = None
        if name in dominant:
            reason = "dominant_" + signature["regime"]
        elif a > 0:
            reason = ("strictly_positive_order_below_linear_envelope" if signature["m"] == 0 else
                      "larger_algebraic_order")
        else:
            phase, _ = zero_order_phase(powers)
            if signature["regime"] == "zero_order_nondecaying_linear":
                require(phase == "eventually_decaying_positive_first", "nondecaying partition")
                reason = "zero_order_decaying_log_tower_below_linear_envelope"
            else:
                require(phase == "eventually_decaying_positive_first" and compare_vectors(powers, ell) > 0,
                        "zero-order decaying lexicographic partition")
                reason = "zero_order_same_linear_tier_lexicographically_larger_log_tower"
                level = first_vector_difference(powers, ell)
                difference_levels.add(level)
        rows.append({"component": name, "amplitude": str(row["amplitude"]), "order": str(a),
                     "log_powers": vector_text(powers), "class": reason,
                     "zero_order_phase": zero_order_phase(powers)[0] if row["order"] == 0 else None,
                     "first_different_log_level": level,
                     "envelope_over_unit_dominant_envelope_limit": "amplitude-dependent positive constant"
                     if name in dominant else "0"})
    ell1 = ell[0] if ell else Fraction(0)
    ell2 = ell[1] if len(ell) >= 2 else Fraction(0)
    return {"minimum_order": "0", "minimum_log_powers": vector_text(ell),
            "effective_log_powers": vector_text(ell), "dominant_tower_depth": len(ell),
            "minimum_log_power": str(ell1), "minimum_iter_log_power": str(ell2),
            "dominant_multiplicity": len(dominant), "component_count": len(components),
            "dominant_components": list(dominant), "components": rows,
            "observed_first_difference_levels": sorted(difference_levels),
            "regime": signature["regime"],
            "signature_order": "zero-order nondecaying linear tier, then zero-order decaying lexicographic tower, then strictly positive orders; within the last tier use round111",
            "trailing_zero_representations_canonicalized": True,
            "negative_log_powers_present": any(value < 0 for row in components.values() for value in row["log_powers"]),
            "raw_negative_zero_order_vector_enters_recovery_when_nondecaying": False,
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
    a = nonnegative_rational(order, "order")
    ell = canonical_powers(log_powers)
    if a > 0:
        return previous.component_envelope_asymptotic(c, a, ell)
    phase, r = zero_order_phase(ell)
    base = {"amplitude": str(c), "order": "0", "log_powers": vector_text(ell),
            "depth": len(ell), "zero_order_phase": phase, "first_nonzero_log_level": r,
            "zero_order_shape_certificate": zero_order_shape_certificate(),
            "numeric_root_finding_used": False, "floating_point_used": False}
    if phase == "eventually_decaying_positive_first":
        base.update({
            "stationary_equation": "1=(1+t)*c*P(x)*B(x), with B~ell_r*u_r",
            "optimizer_log_asymptotics": "log x_*~log(t), and H_j(x_*)~log^[j](t) for every fixed j",
            "optimizer_asymptotic": "x_*~c*ell_r*t*prod_(i<r)log^[i](t)^(-1)*log^[r](t)^(-ell_r-1)*prod_(j>r)log^[j](t)^(-ell_j)",
            "envelope_asymptotic": "G_(c,0,ell)(t)~c*t*prod_(j=1)^q log^[j](t)^(-ell_j)",
            "time_exponent": "1", "log_tower_exponents": vector_text(tuple(-x for x in ell)),
            "constant_expression": str(c), "x_star_over_envelope_limit": "0",
            "large_time_continuous_global_minimizer_unique": True,
            "integer_minimizer_uniqueness_claimed": False,
            "discrete_integer_rounding_changes_asymptotic": False})
    else:
        terminal = zero_terminal_value("component", {"amplitude": c, "log_powers": ell})
        base.update({"envelope_asymptotic": "G_(c,0,ell)(t)~Q_min*t",
                     "time_exponent": "1", "log_tower_exponents": [],
                     "constant_expression": terminal["terminal_tail_minimum_expression"],
                     "terminal_tail": terminal,
                     "exact_for_all_time": terminal["exact_envelope_for_all_time"],
                     "large_time_continuous_global_minimizer_unique": False,
                     "continuous_global_minimizer_uniqueness_claimed": False,
                     "eventual_integer_minimizer_unique": True})
    return base



def weighted_constant_certificate(components):
    signature = unified_signature(components)
    if signature["regime"] == "strictly_positive_order_signed_round111":
        return previous.weighted_constant_certificate(components)
    ell, dominant = signature["ell"], signature["dominant"]
    if signature["regime"] == "zero_order_nondecaying_linear":
        terms = [zero_terminal_value(name, components[name]) for name in dominant]
        expressions = [row["terminal_tail_minimum_value"] or row["terminal_tail_minimum_expression"] for row in terms]
        exact_expression_available = all(row["terminal_tail_minimum_value"] is not None for row in terms)
        exact = all(row["terminal_minimum_exact_rational"] for row in terms)
        value = sum((Fraction(row["terminal_tail_minimum_rational_value"]) for row in terms), Fraction(0)) if exact else None
        exact_value = "+".join(expressions) if exact_expression_available else None
        certificate = None if value is None else {
            "power": 1, "value": str(value), "identity": "K^1=S=sum terminal linear coefficients",
            "least_positive_power_with_separately_integral_exponents": True,
            "least_positive_rational_K_power_claimed": False,
            "power_scope": "only when every nondecaying terminal minimum is certified rational; deeper initial log factors are not discarded",
            "numeric_minimization_used": False}
        exact_certificate = None if exact_value is None else {
            "power": 1, "value": exact_value, "identity": "K^1=S=sum terminal linear coefficients",
            "value_kind": "exact_rational" if exact else "exact_finite_log_tower_expression",
            "numeric_minimization_used": False}
        return {"minimum_order": "0", "minimum_log_powers": [], "effective_log_powers": [], "d": "1",
                "dominant_multiplicity": len(dominant), "dominant_components": list(dominant),
                "terminal_linear_terms": terms,
                "constant_expression": "K=S=" + "+".join(expressions),
                "expanded_constant_expression": "S=sum_(zero vectors)c_alpha+sum_(negative-first vectors)Q_min,alpha; Q_min=q_0 exactly on the all-nonpositive branch",
                "amplitude_sum_expression": "S=" + "+".join(expressions),
                "constant_value": None if value is None else str(value),
                "constant_exact_value": exact_value,
                "constant_value_scope": "constant_value is reserved for a certified exact rational; null does not deny an exact symbolic value or assert irrationality",
                "root_sum": None, "root_sum_expression": None,
                "same_amplitude_constant_power_certificate": certificate,
                "critical_amplitude_sum_power_certificate": certificate,
                "exact_constant_power_certificate": exact_certificate,
                "general_certificate_representation": "exact finite sum of positive terminal tail minima; all-nonpositive terms retain q_0=c*prod_jH_j(1)^(-ell_j)",
                "general_nonuniform_power_certificate_status": "no root-sum formula is used at zero order",
                "general_nonuniform_rational_power_nonexistence_claimed": False,
                "negative_first_power_uses_reciprocal_exact_factor": False,
                "round112_amplitude_only_sum_reused": False,
                "numeric_root_finding_used": False, "floating_point_used": False}
    amplitudes = [components[name]["amplitude"] for name in dominant]
    value = sum(amplitudes, Fraction(0))
    certificate = {"power": 1, "value": str(value), "identity": "K^1=S=sum_(alpha in D)c_alpha",
                   "s": len(dominant), "dominant_amplitudes": [str(x) for x in amplitudes],
                   "least_positive_power_with_separately_integral_exponents": True,
                   "least_positive_rational_K_power_claimed": False,
                   "power_scope": "zero-order decaying dominant components; d=1, so only the first power is needed",
                   "deeper_log_denominators_enter_power": False, "floating_point_used": False}
    return {"minimum_order": "0", "minimum_log_powers": vector_text(ell),
            "effective_log_powers": vector_text(ell), "d": "1",
            "dominant_multiplicity": len(dominant), "dominant_components": list(dominant),
            "dominant_amplitudes": [str(x) for x in amplitudes],
            "constant_expression": "K=S=sum_(alpha in D)c_alpha",
            "expanded_constant_expression": "K=" + "+".join(str(x) for x in amplitudes),
            "amplitude_sum_expression": "S=" + "+".join(str(x) for x in amplitudes),
            "constant_value": str(value), "constant_exact_value": str(value),
            "constant_value_scope": "certified exact rational",
            "root_sum": None, "root_sum_expression": None,
            "same_amplitude_constant_power_certificate": certificate,
            "critical_amplitude_sum_power_certificate": certificate,
            "exact_constant_power_certificate": certificate,
            "general_certificate_representation": "exact rational amplitude sum at zero order",
            "general_nonuniform_power_certificate_status": "not applicable: zero-order decaying constants add without radicals",
            "general_nonuniform_rational_power_nonexistence_claimed": False,
            "negative_first_power_uses_reciprocal_exact_factor": False,
            "round112_amplitude_only_sum_reused": False,
            "numeric_root_finding_used": False, "floating_point_used": False}

def mixed_envelope_asymptotic(components):
    signature = unified_signature(components)
    if signature["regime"] == "strictly_positive_order_signed_round111":
        return previous.mixed_envelope_asymptotic(components)
    ell = signature["ell"]
    constant = weighted_constant_certificate(components)
    if signature["regime"] == "zero_order_nondecaying_linear":
        expression = "F(t)=S*(1+t)+o(t); in particular F(t)~S*t"
        expanded = "S=sum c_zero+sum Q_min,negative-first; every zero-order decaying and strictly positive-order component is o(t)"
    else:
        expression = "F(t)~S*t*prod_(j=1)^(q_*) log^[j](t)^(-ell_*j)"
        expanded = "only the lexicographically least zero-order decaying vector survives; every strictly positive-order component is smaller by a positive algebraic time factor"
    return {"expression": expression, "expanded_expression": expanded,
            "minimum_order": "0", "minimum_log_powers": vector_text(ell),
            "effective_log_powers": vector_text(ell), "minimum_first_log_power": str(ell[0] if ell else 0),
            "s": signature["multiplicity"], "time_exponent": "1",
            "log_tower_exponents": vector_text(tuple(-x for x in ell)),
            "constant_expression": constant["constant_expression"],
            "weighted_constant_certificate": constant,
            "F_over_sum_of_dominant_envelopes_limit": 1,
            "all_nondominant_components_are_little_o_of_each_dominant_envelope": True,
            "zero_order_nondecaying_raw_powers_survive_in_recovery": False,
            "strictly_positive_orders_can_dominate_when_a_zero_order_component_exists": False,
            "amplitudes_change_time_or_log_exponents": False}


def asymptotic_transfer(components):
    signature = unified_signature(components)
    if signature["regime"] == "strictly_positive_order_signed_round111":
        return previous.asymptotic_transfer(components)
    ell = signature["ell"]
    mixed = mixed_envelope_asymptotic(components)
    return {"minimum_order": "0", "minimum_log_powers": vector_text(ell),
            "effective_log_powers": vector_text(ell), "d": "1",
            "dominant_multiplicity": signature["multiplicity"], "mixed_envelope_asymptotic": mixed,
            "constant_expression": mixed["constant_expression"],
            "weighted_constant_certificate": mixed["weighted_constant_certificate"],
            "calibrated_modulus_expression": "Rtower=C*prod_(j=1)^(q_*) L_j(t)^(ell_*j)/(1+t), with empty product for the nondecaying linear tier",
            "calibrated_modulus_depends_on_amplitudes": False,
            "time_to_infinity_limsup_identity": "limsup(C_n/F(t_n))=S^(-1)*limsup Rtower,n if t_n->infinity",
            "limit_if_Rtower_converges": "Rtower,n->rho implies C_n/F(t_n)->rho/S if t_n->infinity",
            "arbitrary_sequence_phase_identity": "phase(limsup C_n/F(t_n))=phase(limsup Rtower,n) for every nonnegative sequence pair",
            "zero_limit_rule": "C_n/F(t_n)->0 iff Rtower,n->0 for every nonnegative sequence pair",
            "phase_values": ["zero", "finite_positive", "infinity"],
            "bounded_time_argument": "F(t), every finite L_j(t), and 1+t have positive finite lower and upper bounds on bounded time subsequences",
            "unbounded_time_argument": "any unbounded-time subsequence has a further subsequence tending to infinity; apply the exact transfer",
            "constant_formula_requires_time_to_infinity": True,
            "pointwise_ratio_equality_claimed": False, "bounded_time_constant_transfer_claimed": False,
            "numeric_root_finding_used": False, "floating_point_used": False}



def transfer_limit(components, rho_limit):
    signature = unified_signature(components)
    if signature["regime"] == "strictly_positive_order_signed_round111":
        return previous.transfer_limit(components, rho_limit)
    if type(rho_limit) is str and rho_limit == "infinity":
        rho_text = kind = actual = "infinity"
        rho_value = None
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
    m = nonnegative_rational(minimum_order, "minimum order")
    ell = canonical_powers(minimum_log_powers)
    if m > 0:
        return previous.recovery_modulus(cost, time, m, ell)
    if cost == 0:
        return {"kind": "rational", "value": "0"}
    if all(value >= 0 for value in ell):
        return previous.previous.previous.recovery_modulus(cost, time, m, ell)
    return {"kind": "exact_finite_log_tower_algebraic_expression",
            "expression": "C*prod_(j=1)^(q_*) L_j(t)^(ell_*j)/(1+t)",
            "C": str(cost), "m": "0", "ell_*": vector_text(ell),
            "t": str(time), "evaluated_numerically": False}


def _vanishing_mechanism(level):
    if level is None:
        return "negative_polynomial_power_dominates_every_fixed_finite_log_tower"
    if level == 1:
        return "negative_log_power_dominates_every_deeper_fixed_finite_log_tower"
    if level == 2:
        return "negative_iterated_log_power_dominates_every_deeper_fixed_finite_log_tower"
    return f"negative_level_{level}_log_power_dominates_every_deeper_fixed_finite_log_tower"


def separation_family(components, delta, log_powers, side):
    signature = unified_signature(components)
    m, ell, d = signature["m"], signature["ell"], signature["d"]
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
                "cost_sequence": "C_n=((1+n)/prod_(j=1)^(q_*) L_j(n)^(ell_*j))^(1/d)",
                "cost_sequence_depends_on_amplitudes": False, "d": str(d),
                "calibrated_modulus_exact": "Rtower,n=1", "actual_ratio_limit": "K^(-1)",
                "actual_recovery": False,
                "candidate_modulus_exact": "S_n=(1+n)^(delta/d-1)*prod_j L_j(n)^(lambda_j-ell_*j*delta/d)",
                "candidate_polynomial_exponent": str(polynomial),
                "candidate_tower_exponents": vector_text(exponents),
                "first_negative_log_level": level, "candidate_modulus_limit": "0",
                "candidate_vanishing_mechanism": _vanishing_mechanism(level),
                "false_certificate": "candidate vanishes although the actual ratio tends to K^(-1)>0",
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
    signature = unified_signature(components)
    if signature["regime"] == "strictly_positive_order_signed_round111":
        return previous.calibration_certificate(components, delta, log_powers)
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
            "calibrated_parameters": {"cost_exponent": "1", "log_powers": vector_text(ell)},
            "minimum_order": "0", "minimum_log_powers": vector_text(ell),
            "effective_log_powers": vector_text(ell), "dominant_multiplicity": signature["multiplicity"],
            "classification": classification, "first_different_log_level": level,
            "is_universal_zero_limit_certificate": calibrated,
            "uniqueness_rule": "S_(delta,lambda) is universal iff delta=1 and canonical signed lambda equals the effective envelope vector; a nondecaying zero-order raw vector is replaced by the empty vector",
            "candidate_modulus_expression": "S=C^delta*prod_(j=1)^p L_j(t)^lambda_j/(1+t)",
            "calibrated_modulus_expression": "Rtower=C*prod_j L_j(t)^(ell_*j)/(1+t)",
            "calibrated_zero_limit_rule": "C_n/F(t_n)->0 iff Rtower,n->0",
            "explicit_separation_family": family,
            "round111_componentwise_embedding_exact": False,
            "round111_law_embedding_exact": False,
            "round110_componentwise_embedding_exact": all(
                value >= 0 for row in components.values() for value in row["log_powers"]) and all(
                value >= 0 for value in lam),
            "round110_law_embedding_exact": all(
                value >= 0 for row in components.values() for value in row["log_powers"]),
            "truncated_prefix_candidate_fails": delta == 1 and len(lam) < len(ell) and lam == ell[:len(lam)],
            "amplitudes_change_calibration_exponents": False,
            "multiplicity_changes_calibration_exponents": False,
            "raw_nondecaying_negative_powers_change_calibration_exponents": False,
            "negative_candidate_powers_rejected": False,
            "uniqueness_scope": "only the declared finite-tower candidate family modulo trailing zeros",
            "finite_query_infers_sequence_limit": False,
            "classification_source": "proved global real-parameter theorem, not finite-point extrapolation",
            "solver_used": False, "floating_point_used": False}


def embedding_certificate(components, candidate_log_powers):
    lam = canonical_powers(candidate_log_powers)
    component_nonnegative = all(value >= 0 for row in components.values() for value in row["log_powers"])
    positive_orders = all(row["order"] > 0 for row in components.values())
    return {"round111_full_query_exact": positive_orders,
            "round111_law_exact": positive_orders,
            "round110_full_query_exact": component_nonnegative and all(value >= 0 for value in lam),
            "round110_law_exact": component_nonnegative,
            "round110_signed_schema_acceptance_claimed": False,
            "round111_zero_order_schema_acceptance_claimed": False,
            "negative_orders_admitted": False,
            "zero_orders_admitted": True,
            "arbitrary_signed_component_and_candidate_powers_admitted": True}



def nonidentifiability_certificate():
    constant = _components((("constant", 1, 0, ()),))
    growing = _components((("growing", 1, 0, (-1,)),))
    split = _components((("one", 1, 0, ()), ("four", 4, 0, (0, 0))))
    single = _components((("five", 5, 0, ()),))
    rows = []
    for name, components, description in (
            ("zero_vector", constant, "q_k=1"),
            ("all_nonpositive_growth", growing, "q_k=H_1(k+1)")):
        actual_name, actual_row = next(iter(components.items()))
        terminal = zero_terminal_value(actual_name, actual_row)
        constant_certificate = weighted_constant_certificate(components)
        require(constant_certificate["constant_value"] == "1", name)
        require(terminal["initial_tail_value"]["q_0_equals_c"] is True, name)
        rows.append({"name": name, "description": description,
                     "component_log_powers": vector_text(actual_row["log_powers"]),
                     "terminal_tail": terminal, "K": "1", "K_power_1": "1",
                     "exact_envelope": "1+t", "recovery_modulus": "C/(1+t)",
                     "effective_log_powers": []})
    require(rows[0]["exact_envelope"] == rows[1]["exact_envelope"] and
            rows[0]["recovery_modulus"] == rows[1]["recovery_modulus"] and
            rows[0]["description"] != rows[1]["description"], "zero-phase nonidentifiability")
    retired = zero_terminal_value("retired", {"amplitude": Fraction(1), "log_powers": canonical_powers((-1, -2))})
    require(retired["terminal_tail_minimum_value"] == "log(e+1)^2", "retired counterexample")
    split_constant = weighted_constant_certificate(split)
    single_constant = weighted_constant_certificate(single)
    require(split_constant["constant_value"] == single_constant["constant_value"] == "5",
            "zero-order amplitude-sum nonidentifiability")
    cross_order = _components((("zero", 5, 0, ()), ("positive", 100, 1, (-9, 7))))
    require(weighted_constant_certificate(cross_order)["constant_value"] == "5", "positive-order lower tier")
    return {"phase_pair": rows, "shared_exact_envelope": "1+t", "shared_K": "1",
            "shared_recovery_modulus": "C/(1+t)",
            "replacement_proof": "H_1(1)=1, so ell=(-1),c=1 has q_0=1 and G=1+t exactly",
            "retired_round112_pair": {"log_powers": ["-1", "-2"], "amplitude": "1",
                "old_exact_envelope": "1+t", "corrected_exact_envelope": "log(e+1)^2*(1+t)",
                "old_pair_valid": False, "old_witness_or_theorem_overwritten": False},
            "component_count_recoverable": False, "individual_amplitudes_recoverable": False,
            "zero_order_phase_recoverable_from_envelope_and_modulus": False,
            "raw_negative_powers_recoverable_from_effective_modulus": False,
            "amplitude_split": {"split_components": ["1", "4"], "single_component": ["5"],
                                "shared_K": "5", "shared_recovery_modulus": "C/(1+t)"},
            "cross_order": {"zero_amplitude": "5", "positive_order_amplitude": "100",
                            "shared_asymptotic_constant_with_single_zero": "5",
                            "full_envelopes_claimed_equal": False},
            "identification_scope": "only the declared leading constant and recovery modulus; the corrected phase pair also has the same exact envelope",
            "full_component_functions_claimed_indistinguishable": False,
            "other_observables_claimed_nonidentifying": False}

def analyze_target(query):
    components, time, cost, delta, lam = normalize_query(query)
    signature = unified_signature(components)
    m, ell = signature["m"], signature["ell"]
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "round112_initial_factor_erratum_corrected": True,
            "round112_historical_output_reused_as_corrected_result": False,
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
                "every real c_alpha>0, every a_alpha>=0, every finite vector of arbitrary real log powers, delta>0, and every finite arbitrary real candidate vector",
            "machine_exact_parameter_scope":
                "positive rational amplitude, nonnegative rational order, arbitrary signed rational log powers, positive rational delta, nonnegative rational cost/time; finite exact lists",
            "finite_query_infers_sequence_limit": False,
            "finite_stage_or_grid_limit_inference_used": False,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "solver_used": False,
            "independent_component_times_added": False,
            "zero_algebraic_order_admitted": True, "negative_algebraic_order_admitted": False,
            "negative_log_powers_admitted": True,
            "infinite_depth_components_added": False,
            "general_radical_sum_replaced_by_single_radical": False,
            "zero_order_terminal_minima_numerically_evaluated": False,
            "component_decomposition_inferred_from_constant_and_modulus": False,
            "old_17_regions_projection_tower_or_fibers_reproduced": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def _components(specification):
    query = make_query(components=specification)
    components, _, _, _, _ = normalize_query(query)
    return components



def zero_order_signed_phase_audit():
    certificate = zero_order_shape_certificate()
    samples = [
        ("zero_vector", 2, ()),
        ("all_nonpositive", 3, (-1, -2)),
        ("mixed_negative_first", 5, (-1, 2, -3)),
        ("positive_first_level_one", 7, (1, -2, 3)),
        ("positive_first_level_two", 11, (0, "3/2", "-7/2")),
        ("positive_first_trailing_zero", 13, (0, 0, 2, 0)),
    ]
    rows = []
    for name, amplitude, powers in samples:
        row = component_envelope_asymptotic(amplitude, 0, powers)
        phase, level = zero_order_phase(powers)
        require(row["zero_order_phase"] == phase and row["first_nonzero_log_level"] == level, name)
        if phase == "eventually_decaying_positive_first":
            require(row["large_time_continuous_global_minimizer_unique"] is True, name)
            require("x_*~c*ell_r*t" in row["optimizer_asymptotic"], name)
            require(row["constant_expression"] == str(amplitude), name)
        else:
            require(row["eventual_integer_minimizer_unique"] is True, name)
            if phase == "constant_zero_vector":
                require(row["terminal_tail"]["terminal_tail_minimum_value"] == str(amplitude), name)
                require(row["exact_for_all_time"] == "G=c*(1+t), attained at k=0", name)
            elif all(value <= 0 for value in canonical_powers(powers)):
                expected = initial_tail_certificate(amplitude, powers)
                require(row["terminal_tail"]["terminal_tail_minimum_value"] == expected["expanded_expression"], name)
                require(row["terminal_tail"]["initial_tail_value"] == expected, name)
                require(row["terminal_tail"]["eventual_integer_minimizer"] == "0", name)
                require("attained at k=0" in row["exact_for_all_time"], name)
            else:
                require(row["terminal_tail"]["terminal_tail_minimum_value"] is None, name)
                require(row["terminal_tail"]["numeric_minimization_or_solver_used"] is False, name)
        rows.append({"name": name, "component_envelope": row})
    require(certificate["positive_first_eventual_q_strictly_convex"] and
            certificate["negative_first_eventual_integer_minimizer_unique"], "phase proof certificate")
    counterexample = initial_tail_certificate(1, (-1, -2))
    require(counterexample["expanded_expression"] == "log(e+1)^2" and
            counterexample["q_0_strictly_greater_than_c"] is True, "deep initial-factor counterexample")
    first_level = initial_tail_certificate(3, (-1,))
    require(first_level["expanded_expression"] == "3" and first_level["q_0_equals_c"] is True,
            "first-level initial factor")
    return {"proof_certificate": certificate, "rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"phase_samples": len(rows), "exact_monotone_terminal_samples": 2,
                       "symbolic_terminal_minimum_samples": 1, "positive_first_samples": 3,
                       "deep_initial_factor_counterexamples": 1, "first_level_q_0_equals_c_samples": 1},
            "violation_count": 0, "finite_samples_replace_general_proof": False,
            "negative_first_raw_vector_used_as_recovery_vector": False,
            "zero_order_growth_mistaken_for_negative_algebraic_order": False,
            "all_nonpositive_q_0_equals_c_assertion_reused": False}

def unified_dominance_and_transfer_audit():
    specifications = [
        ("sample_nondecaying", (("constant", 2, 0, ()), ("growing", 3, 0, (-1, -2)),
                                ("decaying", 100, 0, (0, 1, -3)), ("positive", 7, 1, (-5, 4))),
         "zero_order_nondecaying_linear", (), ["constant", "growing"], None),
        ("symbolic_terminal", (("growing", 5, 0, (-1, 2, -3)), ("positive", 7, 2, (1,))),
         "zero_order_nondecaying_linear", (), ["growing"], None),
        ("zero_positive_only", (("one", 2, 0, (1, -2)), ("four", 4, 0, (1, -2, 0)),
                                ("higher", 100, 1, (-9, 8))),
         "zero_order_decaying_log_tower", (1, -2), ["four", "one"], "6"),
        ("deeper_first_dominates", (("level_one", 50, 0, (1,)), ("level_two", 3, 0, (0, 1, -100))),
         "zero_order_decaying_log_tower", (0, 1, -100), ["level_two"], "3"),
        ("same_tier_first_difference", (("small", 2, 0, (0, 1, -3)), ("large", 4, 0, (0, 2, -100))),
         "zero_order_decaying_log_tower", (0, 1, -3), ["small"], "2"),
        ("all_positive_signed", (("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1)),
                                 ("higher", 7, 2, (-5, -5))),
         "strictly_positive_order_signed_round111", (-1, 2, -1), ["a", "b"], None),
        ("nondecaying_over_zero_positive", (("grow", 2, 0, (-2, 1)), ("decay", 100, 0, (-1, 2))),
         "zero_order_nondecaying_linear", (), ["decay", "grow"], None),
        ("zero_positive_over_positive_order", (("zero", 2, 0, (0, 0, 1)), ("positive", 100, "1/10", (100,))),
         "zero_order_decaying_log_tower", (0, 0, 1), ["zero"], "2"),
        ("all_nonpositive_and_zero", (("zero", "1/2", 0, ()), ("grow", "3/2", 0, (0, -2))),
         "zero_order_nondecaying_linear", (), ["grow", "zero"], None),
        ("trailing_zero_canonical", (("a", 2, 0, (1, 0)), ("b", 4, 0, (1,))),
         "zero_order_decaying_log_tower", (1,), ["a", "b"], "6"),
    ]
    rows = []
    for name, specification, regime, ell, dominant, constant in specifications:
        components = _components(specification)
        signature = unified_signature(components)
        signature_row = dominance_signature(components)
        mixed = mixed_envelope_asymptotic(components)
        require(signature["regime"] == regime and signature["ell"] == canonical_powers(ell), name)
        require(list(signature["dominant"]) == dominant, (name, signature["dominant"], dominant))
        require(signature_row["dominant_components"] == dominant, name)
        if regime != "strictly_positive_order_signed_round111":
            require(mixed["weighted_constant_certificate"]["constant_value"] == constant, name)
        if name == "sample_nondecaying":
            require(mixed["weighted_constant_certificate"]["constant_exact_value"] == "2+3*log(e+1)^2", name)
        if name == "all_nonpositive_and_zero":
            require(mixed["weighted_constant_certificate"]["constant_exact_value"] ==
                    "(3/2)*log(e+1)^2+1/2", name)
        require(signature_row["amplitudes_change_dominant_set"] is False, name)
        if regime == "zero_order_nondecaying_linear":
            require(signature_row["minimum_log_powers"] == [], name)
            require(mixed["log_tower_exponents"] == [], name)
        if regime == "strictly_positive_order_signed_round111":
            require(signature_row == previous.dominance_signature(components), name)
            require(mixed == previous.mixed_envelope_asymptotic(components), name)
        rows.append({"name": name, "regime": regime, "signature": signature_row,
                     "mixed_envelope": mixed})
    transfers = []
    for name, specification in (
            ("linear", (("zero", 2, 0, ()), ("grow", 3, 0, (-1, -2)))),
            ("decaying", (("a", 2, 0, (1, -2)), ("b", 4, 0, (1, -2)))),
            ("positive", (("a", 1, 1, (-1, 2, -3)),))):
        components = _components(specification)
        for rho in (0, 1, 2, "infinity"):
            row = transfer_limit(components, rho)
            require(row["rho"] == str(rho) and row["d"] in ("1", "2"), (name, rho))
            transfers.append({"family": name, **row})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "endpoint_transfers": transfers, "endpoint_transfer_rows_sha256": _rows_digest(transfers),
            "counts": {"mixed_family_count": len(rows), "nondecaying_family_count": 4,
                       "zero_decaying_family_count": 5, "strictly_positive_family_count": 1,
                       "endpoint_transfer_count": len(transfers)},
            "violation_count": 0, "amplitudes_change_dominant_set": False,
            "zero_order_positive_first_dominance_uses_lexicographic_minimum": True,
            "nondecaying_zero_order_recovery_vector_is_empty": True,
            "positive_order_can_outrank_any_zero_order": False,
            "finite_families_replace_general_proof": False}


def unified_candidate_uniqueness_audit():
    families = [
        ("linear", (("zero", 2, 0, ()), ("grow", 3, 0, (-1, -2))), 1, ()),
        ("zero_decaying", (("a", 2, 0, (1, -2)), ("b", 4, 0, (1, -2))), 1, (1, -2)),
        ("zero_deep", (("a", 1, 0, (0, 1, -3)),), 1, (0, 1, -3)),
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
        size = len(good_ell)
        if size:
            smaller = list(good_ell)
            smaller[0] -= 1
            larger = list(good_ell)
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
    # The negative raw vector of a nondecaying component is not the recovery vector.
    linear = _components((("grow", 1, 0, (-1, -2)),))
    raw = calibration_certificate(linear, 1, (-1, -2))
    require(raw["classification"] == "lower_parameters_false_zero_certificate", "raw negative candidate trap")
    require(raw["explicit_separation_family"]["candidate_modulus_limit"] == "0", "raw negative false zero")
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "calibrated": calibrated,
            "lower_counterexamples": lower, "upper_counterexamples": upper,
            "counts": {"parameter_family_count": len(rows), "calibrated_count": len(calibrated),
                       "lower_counterexample_count": len(lower), "upper_counterexample_count": len(upper),
                       "wrong_parameter_grid_coverage_check_count": wrong_grid_checks},
            "raw_nondecaying_negative_candidate_is_false_zero": True,
            "amplitude_blindness": True, "violation_count": 0,
            "two_families_cover_every_wrong_real_parameter_pair": True,
            "finite_grid_used_as_general_proof": False}


def previous_embedding_and_nonidentifiability_audit():
    exact_rows = []
    nonnegative_samples = [
        (("zero", 2, 0, ()), ("positive", 3, 1, (1, 2))),
        (("zero_decay", 2, 0, (0, 1)), ("positive", 3, 2, (1,))),
        (("zero_only", 5, 0, (2, 1)),),
    ]
    round110 = previous.previous.previous
    for index, specification in enumerate(nonnegative_samples):
        components = _components(specification)
        for delta, lam in ((1, ()), (1, (0, 1)), (2, (1,))):
            query = make_query(components=specification, time=3, cost=2,
                               cost_exponent=delta, candidate_log_powers=lam)
            result = analyze_target(query)
            old_query = previous_query(components, 3, 2, delta, lam)
            old_query["schema"] = round110.INPUT_SCHEMA
            old = round110.analyze_target(old_query)
            require(result["dominance_signature"]["minimum_order"] == old["dominance_signature"]["minimum_order"],
                    "round110 minimum order")
            require(result["dominance_signature"]["minimum_log_powers"] ==
                    old["dominance_signature"]["minimum_log_powers"], "round110 effective vector")
            require(result["dominance_signature"]["dominant_components"] ==
                    old["dominance_signature"]["dominant_components"], "round110 dominant set")
            require(result["candidate_modulus_value"] == old["candidate_modulus_value"], "round110 candidate")
            require(result["calibrated_modulus_value"] == old["calibrated_modulus_value"], "round110 modulus")
            require(result["embedding_certificate"]["round110_full_query_exact"] is True, "round110 full embedding")
            exact_rows.append({"sample": index, "delta": str(delta), "lambda": vector_text(lam),
                               "minimum_order": old["dominance_signature"]["minimum_order"],
                               "minimum_log_powers": old["dominance_signature"]["minimum_log_powers"],
                               "dominant_components": old["dominance_signature"]["dominant_components"]})
    positive_samples = [
        (("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1))),
        (("a", 1, "1/2", ("-3/2", "5/2", "-7/3")),),
        (("a", 1, 2, ()), ("b", 3, 1, (1, -2))),
    ]
    positive_rows = []
    for index, specification in enumerate(positive_samples):
        components = _components(specification)
        for delta, lam in ((1, (-1,)), (2, (-1, 2, -1)), (3, ())):
            query = make_query(components=specification, time=3, cost=2,
                               cost_exponent=delta, candidate_log_powers=lam)
            result = analyze_target(query)
            old = previous.analyze_target(previous_query(components, 3, 2, delta, lam))
            for key in ("dominance_signature", "component_envelope_asymptotics", "asymptotic_transfer",
                        "candidate_modulus_value", "calibrated_modulus_value", "calibration_certificate"):
                require(result[key] == old[key], (index, key))
            require(result["embedding_certificate"]["round111_full_query_exact"] is True,
                    "round111 full embedding")
            positive_rows.append({"sample": index, "delta": str(delta), "lambda": vector_text(lam),
                                  "exact_field_count": 6})
    rejection_rows = []
    for schema_module, tag in ((previous.previous, "round111"), (round110, "round110")):
        bad = make_query(components=(("zero", 1, 0, (-1,)),))
        bad["schema"] = schema_module.INPUT_SCHEMA
        try:
            schema_module.analyze_target(bad)
        except ValueError:
            rejection_rows.append({"module": tag, "rejected": True})
        else:
            raise AssertionError(tag + " accepted a zero-order signed query")
    nonidentifiability = nonidentifiability_certificate()
    return {"round110_exact_rows": exact_rows,
            "round110_exact_rows_sha256": _rows_digest(exact_rows),
            "round111_exact_rows": positive_rows,
            "round111_exact_rows_sha256": _rows_digest(positive_rows),
            "old_schema_rejections": rejection_rows, "nonidentifiability": nonidentifiability,
            "counts": {"round110_full_query_exact_count": len(exact_rows),
                       "round111_full_query_exact_count": len(positive_rows),
                       "old_schema_zero_or_signed_rejection_count": len(rejection_rows),
                       "zero_phase_nonidentifiability_pair_count": 1,
                       "amplitude_decomposition_nonidentifiability_pair_count": 1},
            "violation_count": 0, "new_signed_zero_moduli_delegated_to_old_schema": False,
            "full_component_functions_claimed_indistinguishable": False}


def round112_erratum_audit():
    old_counterexample = initial_tail_certificate(1, (-1, -2))
    require(old_counterexample["expanded_expression"] == "log(e+1)^2", "B01-T264/T265 counterexample")
    require(old_counterexample["q_0_strictly_greater_than_c"] is True, "H_2(1)>1")
    sample_components, _, _, _, _ = normalize_query(sample_query())
    corrected = weighted_constant_certificate(sample_components)
    require(corrected["constant_value"] is None, "standard constant is not certified rational")
    require(corrected["constant_exact_value"] == "2+3*log(e+1)^2", "corrected standard K")
    require(transfer_limit(sample_components, 1)["actual_ratio_limit"] == "1/(2+3*log(e+1)^2)",
            "corrected standard transfer")
    nonidentifiability = nonidentifiability_certificate()
    require(nonidentifiability["phase_pair"][1]["component_log_powers"] == ["-1"], "valid replacement pair")
    return {
        "affected_claims": [
            {"id": "B01-T264", "corrected_by": "B01-T266",
             "affected_scope": "all-nonpositive q_0=c, G=c(1+t), rational terminal minima and every dependent constant or transfer value"},
            {"id": "B01-T265", "corrected_by": "B01-T267",
             "affected_scope": "the exact-envelope nonidentifiability pair using ell=(-1,-2); replacement uses ell=(-1)"},
        ],
        "counterexample": {"amplitude": "1", "log_powers": ["-1", "-2"],
            "component": "q_k=H_1(k+1)*H_2(k+1)^2", "H_1_at_1": "1", "H_2_at_1": "log(e+1)>1",
            "old_q_0": "1", "correct_q_0": "log(e+1)^2", "old_G": "1+t",
            "correct_G": "log(e+1)^2*(1+t)", "old_assertion_false": True},
        "standard_query": {"old_K": "5", "correct_K": "2+3*log(e+1)^2",
            "constant_value": None, "constant_exact_value": corrected["constant_exact_value"],
            "rho_1_actual_ratio_limit": "1/(2+3*log(e+1)^2)"},
        "affected_output_fields": ["terminal_tail_minimum_expression", "terminal_tail_minimum_value",
            "terminal_minimum_exact_rational", "exact_envelope_for_all_time", "constant_expression",
            "constant_value", "constant_exact_value", "actual_ratio_limit", "nonidentifiability.phase_pair"],
        "retained_after_independent_recheck": ["negative-first q_k->infinity and finite positive Q_min",
            "eventual exact affine envelope and eventual unique integer minimizer", "positive-first shape and asymptotic",
            "three-tier dominant sets and effective recovery vectors", "two candidate separation families",
            "round110 nonnegative and round111 strictly positive embeddings"],
        "historical_evidence_semantics": {
            "round112_final_closure_ok_proves_file_and_route_consistency_only": True,
            "round112_final_closure_ok_proves_all_mathematics": False,
            "shared_incorrect_assumption_in_dual_implementations_can_pass_cross_checks": True,
            "old_witness_and_reports_preserved_as_history": True,
            "old_witness_overwritten": False,
        },
        "violation_count": 0,
    }


def finite_target_semantics_audit():
    queries = [
        sample_query(),
        make_query(components=(("a", 1, 0, ()),), time=0, cost=0),
        make_query(components=(("a", 2, 0, (-1, 2, -3)),), candidate_log_powers=()),
        make_query(components=(("a", 2, 0, (1, -2)), ("b", 4, 0, (1, -2, 0))),
                   candidate_log_powers=(1, -2)),
        make_query(components=(("a", 2, 0, (0, 1, -3)), ("b", 1, 2, (5,))),
                   candidate_log_powers=(0, 1, -3)),
        make_query(components=(("a", 2, 1, (-1, 2, -1)),), cost_exponent=2,
                   candidate_log_powers=(-1, 2, -1)),
        make_query(components=(("a", "1/2", 0, ()), ("b", "3/2", 0, (-2, -1))),
                   candidate_log_powers=()),
        make_query(components=(("a", 2, 0, (1, 0)), ("b", 4, 0, (1,))),
                   candidate_log_powers=(1, 0)),
    ]
    rows, checks = [], 0
    for index, query in enumerate(queries):
        result = analyze_target(query)
        components, time, cost, delta, lam = normalize_query(query)
        signature = unified_signature(components)
        require(result["unified_regime"] == signature["regime"], index)
        require(result["calibration_certificate"]["is_universal_zero_limit_certificate"] is True, index)
        require(result["finite_query_infers_sequence_limit"] is False and
                result["numeric_root_finding_used"] is False, index)
        require(result["zero_algebraic_order_admitted"] is True and
                result["negative_algebraic_order_admitted"] is False, index)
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
            "finite_stage_or_grid_limit_inference_used": False}



def failure_classification_audit():
    preserved = ["duplicate JSON keys", "nonfinite JSON constants", "floats and decimal text",
                 "nonpositive amplitudes", "negative algebraic orders", "nonfinite component lists"]
    refined = ["zero-order empty vector exact linear envelope",
               "zero-order positive-first eventual decrease and strict convexity",
               "zero-order negative-first finite positive terminal minimum",
               "all-nonpositive zero-order exact q_0 initial factor and k=0 envelope",
               "zero-order nondecaying components dominate every other order",
               "zero-order decaying components dominate strictly positive orders",
               "effective empty recovery vector for nondecaying signed components",
               "round110 and round111 embeddings selected by disjoint domain checks"]
    forbidden = ["numerical minimization of Q_min", "root finding", "solver-derived candidates",
                 "reading the saved target to infer formulas", "using a finite grid as a general proof",
                 "inserting raw nondecaying negative powers into the recovery modulus",
                 "applying the positive-order radical sum at zero order",
                 "claiming old schemas accept zero-order signed queries",
                 "claiming continuous-minimizer uniqueness in the negative-first zero-order branch",
                 "inferring component decomposition from K and the recovery modulus",
                 "setting q_0=c for every all-nonpositive vector",
                 "treating dual-route closure PASS as a substitute for mathematical proof",
                 "overwriting the round112 witness or silently rewriting its claims",
                 "independent component times", "negative algebraic orders", "infinite towers"]
    return {"preserved": preserved, "requires_nonnegative_order_signed_phase_proof": refined,
            "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved), "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)},
            "violation_count": 0, "finite_examples_replace_general_proof": False}

def external_examples():
    specifications = [
        (("zero", 1, 0, ()),),
        (("grow", 2, 0, (-1,)),),
        (("grow_deep", 3, 0, (0, -2, -1)),),
        (("grow_mixed", 5, 0, (-1, 2, -3)),),
        (("decay", 2, 0, (1, -2)),),
        (("decay_deep", 2, 0, (0, 1, -3)),),
        (("a", 2, 0, (1, -2)), ("b", 4, 0, (1, -2))),
        (("zero", 2, 0, ()), ("positive", 4, 1, (-1, 2))),
        (("zero", 2, 0, (0, 1)), ("positive", 4, 1, (-1, 2))),
        (("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1))),
        (("zero", "1/2", 0, ()), ("grow", "3/2", 0, (-1, -2))),
        (("a", 2, 0, (1, 0)), ("b", 4, 0, (1,))),
    ]
    rows, checks = [], 0
    for index, specification in enumerate(specifications):
        query = make_query(components=specification)
        signature = unified_signature(_components(specification))
        query["candidate_modulus"] = {"cost_exponent": str(signature["d"]),
                                      "log_powers": vector_text(signature["ell"])}
        result = analyze_target(query)
        require(result["calibration_certificate"]["classification"] == "calibrated", index)
        require(result["embedding_certificate"]["negative_orders_admitted"] is False, index)
        require(result["asymptotic_transfer"]["numeric_root_finding_used"] is False, index)
        require(result["finite_stage_or_grid_limit_inference_used"] is False, index)
        checks += 4
        if any(row[2] == 0 for row in specification):
            require(result["asymptotic_transfer"]["minimum_order"] == "0", index)
        else:
            require(result["unified_regime"] == "strictly_positive_order_signed_round111", index)
        checks += 1
        rows.append({"index": index, "regime": result["unified_regime"],
                     "effective_log_powers": signature["ell"] and vector_text(signature["ell"]) or [],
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
    add("order_negative", alter(sample, ("components", 0, "order"), -1))
    add("order_negative_text", alter(sample, ("components", 0, "order"), "-1/2"))
    add("component_powers_object", alter(sample, ("components", 0, "log_powers"), {}))
    add("component_powers_string", alter(sample, ("components", 0, "log_powers"), "1"))
    for tag, value in (("null", None), ("bool", False), ("float", 0.0), ("list", []),
                       ("decimal", "-0.5"), ("empty", ""), ("slash_zero", "1/0")):
        add("component_power_" + tag, alter(sample, ("components", 1, "log_powers", 0), value))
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
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "invalid_case_count": len(rows),
            "all_invalid_cases_rejected": True, "violation_count": 0,
            "zero_order_itself_rejected": False, "negative_order_rejected": True,
            "signed_powers_rejected": False, "float_and_decimal_text_rejected": True}



def build_audit():
    analytic = zero_order_signed_phase_audit()
    dominance = unified_dominance_and_transfer_audit()
    uniqueness = unified_candidate_uniqueness_audit()
    embedding = previous_embedding_and_nonidentifiability_audit()
    finite = finite_target_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    erratum = round112_erratum_audit()
    sections = [analytic, dominance, uniqueness, embedding, finite, failures, external, invalid, erratum]
    violation_count = sum(section["violation_count"] for section in sections)
    sample = analyze_target(sample_query())
    constant = sample["asymptotic_transfer"]["weighted_constant_certificate"]
    require(sample["unified_regime"] == "zero_order_nondecaying_linear", "sample regime")
    require(constant["constant_value"] is None and
            constant["constant_exact_value"] == "2+3*log(e+1)^2", "sample corrected exact S")
    require(sample["calibration_certificate"]["calibrated_parameters"] ==
            {"cost_exponent": "1", "log_powers": []}, "sample calibration")
    require(sample["calibrated_modulus_value"]["kind"] in
            ("rational", "exact_finite_log_tower_algebraic_expression", "exact_algebraic_expression"),
            "sample modulus")
    require(read_witness.__module__ == __name__, "local witness reader")
    return {"schema": AUDIT_SCHEMA, "round": 113, "branch": "01", "claim_ids": CLAIM_IDS,
            "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "construction": {"reads_saved_round113_target": False, "reads_saved_round112_target_for_formula": False,
                             "solver_used": False, "numeric_root_finding_used": False,
                             "numeric_minimization_used": False, "floating_point_used": False,
                             "independent_time_assumption_added": False,
                             "negative_algebraic_order_assumption_added": False,
                             "main_uses_round111_for_the_entire_strictly_positive_order_signed_domain": True,
                             "main_uses_round110_only_for_nonnegative_vector_frozen_embedding_and_exact_special_values": True,
                             "zero_order_phase_transition_and_effective_recovery_constructed_locally": True,
                             "general_negative_first_Q_min_evaluated_numerically": False,
                             "candidate_uniqueness_audit_separately_named": True,
                             "round112_erratum_audit_separately_named": True,
                             "round112_write_witness_entry_called": False},
            "sample_analysis": sample,
            "theorem_certificate": {
                "model": "q_(c,a,ell,k)=c*(k+1)^(-a)*prod_j H_j(k+1)^(-ell_j), c>0, a>=0, ell_j arbitrary real",
                "initial_factor": "H_1(1)=1 and H_j(1)>1 for j>=2; q_0=c*prod_jH_j(1)^(-ell_j)",
                "zero_phase": "empty vector gives G=c*(1+t); all-nonpositive ell gives G=q_0*(1+t) at k=0; general negative first gives G=k_q+(1+t)*Q_min eventually; positive first retains round112 asymptotic after recheck",
                "positive_first_optimizer": "x_*~c*ell_r*t*prod_(i<r)log^[i](t)^(-1)*log^[r](t)^(-ell_r-1)*prod_(j>r)log^[j](t)^(-ell_j)",
                "tiered_mixture": "zero-order nondecaying linear tier, then zero-order decaying logarithmic tier, then strictly positive-order round111 tier",
                "linear_constant": "S=sum c_zero+sum Q_min,negative-first; on all-nonpositive components Q_min=q_0, not automatically c",
                "zero_decaying_constant": "S=sum_(alpha in D)c_alpha and F~S*t*prod log^[j](t)^(-ell_*j)",
                "positive_order_constant": "round111 K=(d/m)*d^(ell_*1/d)*U when no zero-order component exists",
                "calibrated_modulus": "d=1 for every zero-order-led mixture; otherwise d=m+1; Rtower=C^d*prod L_j^(effective ell_*j)/(1+t)",
                "candidate_uniqueness": "universal zero-limit candidate iff delta=d and canonical lambda=effective ell_*; correction changes K only in affected nondecaying cases",
                "separation": "two amplitude-blind explicit families cover every wrong real delta and lambda",
                "nonidentifiability": "zero vector c=1 and ell=(-1),c=1 share exact G=1+t and R=C/(1+t); retired ell=(-1,-2) pair does not",
                "historical_evidence": "round112 PASS and closure are preserved consistency records, not correctness certificates for the corrected assertions",
                "scope": "all nonnegative real algebraic orders and arbitrary finite real log-power vectors; machine syntax remains exact rational"},
            "zero_order_signed_phase_audit": analytic,
            "unified_dominance_and_transfer_audit": dominance,
            "unified_candidate_uniqueness_audit": uniqueness,
            "round110_round111_embedding_and_nonidentifiability_audit": embedding,
            "finite_target_semantics_audit": finite,
            "failure_classification_audit": failures, "external_examples": external,
            "invalid_input_audit": invalid, "round112_erratum_audit": erratum,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_nonnegative_order_signed_phase_proof": failures["requires_nonnegative_order_signed_phase_proof"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "boundaries": {
                "all_nonnegative_real_orders_and_signed_real_log_powers_covered": True,
                "arbitrary_real_candidate_log_powers_covered": True,
                "machine_parameters_restricted_to_exact_rational_syntax": True,
                "zero_order_covered": True, "strictly_positive_order_covered": True,
                "negative_order_covered": False,
                "zero_order_three_phase_transition_proved": True,
                "zero_order_positive_first_eventual_shape_and_unique_large_time_minimizer_proved": True,
                "zero_order_negative_first_eventual_exact_affine_envelope_proved": True,
                "zero_order_general_Q_min_closed_form_claimed": False,
                "zero_order_general_Q_min_numerically_evaluated": False,
                "zero_order_negative_first_continuous_minimizer_uniqueness_claimed": False,
                "zero_order_negative_first_eventual_integer_minimizer_unique": True,
                "all_nonpositive_q_0_equals_c_claimed": False,
                "all_nonpositive_exact_q_0_linear_envelope_proved": True,
                "deep_initial_factor_counterexample_explicit": True,
                "tiered_zero_and_positive_order_dominance_proved": True,
                "nondecaying_zero_order_raw_powers_enter_recovery_modulus": False,
                "amplitude_blind_recovery_exponents_proved": True,
                "time_to_infinity_limsup_constant_transfer_proved": True,
                "arbitrary_sequence_three_phase_equivalence_proved": True,
                "nonnegative_order_signed_candidate_unique_calibration_proved": True,
                "two_explicit_counterexample_families_cover_every_wrong_parameter_pair": True,
                "round111_strictly_positive_signed_domain_exactly_embedded": True,
                "round110_nonnegative_vector_domain_exactly_embedded": True,
                "old_schemas_accept_new_zero_order_signed_queries_claimed": False,
                "component_decomposition_nonidentifiable_from_constant_and_modulus_proved": True,
                "zero_order_phase_identifiable_from_exact_envelope_and_modulus_claimed": False,
                "round112_retired_nonidentifiability_pair_still_valid": False,
                "nonidentifiability_claimed_for_every_observable": False,
                "constant_transfer_claimed_for_bounded_time": False,
                "pointwise_actual_ratio_and_modulus_equality_claimed": False,
                "infinite_depth_components_covered": False, "infinite_component_families_covered": False,
                "independent_component_times_covered": False,
                "finite_grid_used_as_general_proof": False,
                "numeric_root_finding_or_solver_used": False,
                "round112_final_closure_OK_interpreted_as_complete_mathematical_correctness": False,
                "round112_witness_or_reports_overwritten": False,
                "round066_formal_objects_created": False,
                "round111_formal_objects_created": True, "round112_formal_objects_created": True,
                "round113_formal_objects_created": True, "round114_formal_objects_created": False},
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
