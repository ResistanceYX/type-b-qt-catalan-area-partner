"""Branch 01, round 108: arbitrary finite log-tower dominance and recovery calibration."""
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

from typeb.transport import branch01_iterated_log_tail_recovery as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-finite-log-tower-recovery.json"
INPUT_SCHEMA = "typeb.branch01.finite-log-tower-recovery-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.finite-log-tower-recovery.result.v1"
AUDIT_SCHEMA = "typeb.branch01.finite-log-tower-recovery.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T256", "B01-T257"]
PREVIOUS_WITNESS_SHA256 = "44a04e193ce3e8ecb1d2ea0b135484bd5009edc53a37a274b631e6393c6d0aa1"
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
    answer = tuple(nonnegative_rational(value, label) for value in values)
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


def make_query(components=(("tower", 1, (1, 1, 1)), ("algebraic", 2, ())),
               time=3, cost=2, cost_exponent=2, candidate_log_powers=(1, 1, 1)):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": name, "order": order, "log_powers": list(powers)}
                           for name, order, powers in components],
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
        strict_object(row, {"component", "order", "log_powers"}, "component row")
        name = row["component"]
        require(type(name) is str and name and name not in components, "component")
        require(type(row["order"]) is int or type(row["order"]) is str, "external order syntax")
        require(type(row["log_powers"]) is list, "external log powers syntax")
        for value in row["log_powers"]:
            require(type(value) is int or type(value) is str, "external log-power entry syntax")
        components[name] = {"order": positive_rational(row["order"], "order"),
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


def signature_values(components):
    require(type(components) is dict and components, "normalized components")
    m = min(row["order"] for row in components.values())
    same_order = [(name, row["log_powers"]) for name, row in components.items() if row["order"] == m]
    ell = min((powers for _, powers in same_order),
              key=lambda value: padded(value, max(len(p) for _, p in same_order)))
    dominant = tuple(name for name, powers in same_order if powers == ell)
    return m, ell, len(dominant), dominant


def dominance_signature(components):
    m, ell, multiplicity, dominant = signature_values(components)
    rows = []
    difference_levels = set()
    for name, row in components.items():
        a, powers = row["order"], row["log_powers"]
        level = None
        if name in dominant:
            reason = legacy = "dominant"
        elif a > m:
            reason = "larger_algebraic_order"
            legacy = reason
        else:
            require(a == m and compare_vectors(powers, ell) > 0, "complete finite-tower partition")
            reason = "same_order_lexicographically_larger_log_tower"
            level = first_vector_difference(powers, ell)
            difference_levels.add(level)
            legacy = ("same_order_larger_log_power" if level == 1 else
                      "same_order_same_log_larger_iter_log_power" if level == 2 else
                      "same_order_prefix_equal_larger_deeper_log_power")
        rows.append({"component": name, "order": str(a), "log_powers": vector_text(powers),
                     "class": reason, "round107_compatible_class": legacy,
                     "first_different_log_level": level,
                     "envelope_over_dominant_envelope_limit": 1 if name in dominant else 0})
    ell1 = ell[0] if ell else Fraction(0)
    ell2 = ell[1] if len(ell) >= 2 else Fraction(0)
    return {"minimum_order": str(m), "minimum_log_powers": vector_text(ell),
            "dominant_tower_depth": len(ell), "minimum_log_power": str(ell1),
            "minimum_iter_log_power": str(ell2), "dominant_multiplicity": multiplicity,
            "component_count": len(components), "dominant_components": list(dominant),
            "components": rows, "observed_first_difference_levels": sorted(difference_levels),
            "signature_order": "minimum algebraic order, then lexicographic minimum of zero-extended log-power vectors",
            "trailing_zero_representations_canonicalized": True,
            "multiplicity_changes_leading_constant_only": True,
            "deeper_than_first_log_powers_change_leading_constant": False,
            "fixed_depth_signature_is_sufficient_for_every_finite_tower": False}


def component_envelope_asymptotic(order, log_powers):
    a = positive_rational(order, "order")
    powers = canonical_powers(log_powers)
    d = a + 1
    ell1 = powers[0] if powers else Fraction(0)
    return {"order": str(a), "log_powers": vector_text(powers), "depth": len(powers),
            "stationary_equation":
                "x^(a+1)*prod_(j=1)^q H_j(x)^ell_j=(1+t)*(a+sum_(j=1)^q ell_j/(H_j(x)*prod_(i<j)(e+H_i(x))))",
            "optimizer_log_asymptotics":
                "log x_*~log(t)/(a+1), H_1(x_*)~log(t)/(a+1), H_j(x_*)~log^[j](t) for j>=2",
            "optimizer_asymptotic":
                "x_*~a^(1/(a+1))*t^(1/(a+1))*prod_(j=1)^q log^[j](t)^(-ell_j/(a+1)) with the level-one constant (a+1)^(ell_1/(a+1))",
            "envelope_asymptotic":
                "G_(a,ell)(t)~((a+1)/a)*a^(1/(a+1))*(a+1)^(ell_1/(a+1))*t^(1/(a+1))*prod_(j=1)^q log^[j](t)^(-ell_j/(a+1))",
            "time_exponent": str(1 / d), "log_tower_exponents": vector_text(tuple(-x / d for x in powers)),
            "constant_expression": "((a+1)/a)*a^(1/(a+1))*(a+1)^(ell_1/(a+1))",
            "deeper_than_first_levels_contribute_multiplicative_constants": False,
            "discrete_integer_rounding_changes_asymptotic": False,
            "numeric_root_finding_used": False, "floating_point_used": False}


def mixed_constant_power_certificate(components):
    """Canonical power makes the two nonrational exponents separately integral."""
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    ell1 = ell[0] if ell else Fraction(0)
    time_exponent = 1 / d
    log_constant_exponent = ell1 / d
    power = (time_exponent.denominator * log_constant_exponent.denominator //
             gcd(time_exponent.denominator, log_constant_exponent.denominator))
    first = power * time_exponent
    second = power * log_constant_exponent
    require(first.denominator == second.denominator == 1, "integral constant exponents")
    value = (multiplicity ** power * ((m + 1) / m) ** power *
             m ** first.numerator * (m + 1) ** second.numerator)
    return {"power": power, "value": str(value),
            "identity": "K^N=s^N*((m+1)/m)^N*m^(N/(m+1))*(m+1)^(N*ell_*1/(m+1))",
            "constant_expression": "K=s*((m+1)/m)*m^(1/(m+1))*(m+1)^(ell_*1/(m+1))",
            "minimum_order": str(m), "minimum_log_powers": vector_text(ell),
            "minimum_first_log_power": str(ell1), "s": multiplicity,
            "first_integral_exponent": str(first), "second_integral_exponent": str(second),
            "least_positive_power_with_separately_integral_exponents": True,
            "least_positive_rational_K_power_claimed": False,
            "power_scope": "least positive N with N/(m+1) and N*ell_*1/(m+1) integral; not the asserted absolute minimum among all N with K^N rational",
            "deeper_log_denominators_enter_power": False, "floating_point_used": False}


def mixed_envelope_asymptotic(components):
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    constant = mixed_constant_power_certificate(components)
    ell1 = ell[0] if ell else Fraction(0)
    return {"expression": "F(t)~s*G_(m,ell_*)(t)",
            "expanded_expression":
                "K*t^(1/(m+1))*prod_(j=1)^(q_*) log^[j](t)^(-ell_*j/(m+1)); empty products equal one",
            "minimum_order": str(m), "minimum_log_powers": vector_text(ell),
            "minimum_first_log_power": str(ell1), "s": multiplicity,
            "time_exponent": str(1 / d), "log_tower_exponents": vector_text(tuple(-x / d for x in ell)),
            "constant_expression": constant["constant_expression"],
            "constant_power_certificate": constant,
            "F_over_G_star_limit": multiplicity,
            "all_nondominant_components_are_little_o": True}


def asymptotic_transfer(components):
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    mixed = mixed_envelope_asymptotic(components)
    return {"minimum_order": str(m), "minimum_log_powers": vector_text(ell), "d": str(d),
            "dominant_multiplicity": multiplicity, "mixed_envelope_asymptotic": mixed,
            "constant_expression": mixed["constant_expression"],
            "constant_power_certificate": mixed["constant_power_certificate"],
            "calibrated_modulus_expression":
                "Rtower=C^(m+1)*prod_(j=1)^(q_*) L_j(t)^(ell_*j)/(1+t), L_1=log(e+t), L_(j+1)=log(e+L_j)",
            "time_to_infinity_limsup_identity":
                "limsup(C_n/F(t_n))=K^(-1)*(limsup Rtower,n)^(1/(m+1)) if t_n->infinity",
            "limit_if_Rtower_converges":
                "Rtower,n->rho implies C_n/F(t_n)->K^(-1)*rho^(1/(m+1)) if t_n->infinity",
            "arbitrary_sequence_phase_identity":
                "phase(limsup C_n/F(t_n))=phase(limsup Rtower,n) for every nonnegative sequence pair",
            "zero_limit_rule": "C_n/F(t_n)->0 iff Rtower,n->0 for every nonnegative sequence pair",
            "phase_values": ["zero", "finite_positive", "infinity"],
            "bounded_time_argument":
                "F(t), every finite L_j(t), and 1+t have positive finite lower and upper bounds on bounded time subsequences",
            "unbounded_time_argument":
                "any unbounded-time subsequence has a further subsequence tending to infinity; apply the exact transfer",
            "extended_power_convention": "0^(1/d)=0 and infinity^(1/d)=infinity",
            "constant_formula_requires_time_to_infinity": True,
            "pointwise_ratio_equality_claimed": False,
            "bounded_time_constant_transfer_claimed": False,
            "numeric_root_finding_used": False, "floating_point_used": False}


def transfer_limit(components, rho_limit):
    """Exact symbolic endpoint transfer; rho_limit is nonnegative rational or the text infinity."""
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    if type(rho_limit) is str and rho_limit == "infinity":
        rho_value = None
        rho_text = "infinity"
        kind = "infinity"
        actual = "infinity"
    else:
        rho_value = nonnegative_rational(rho_limit, "rho limit")
        rho_text = str(rho_value)
        if rho_value == 0:
            kind, actual = "zero", "0"
        else:
            kind = "finite_positive"
            actual = "K^(-1)*rho^(1/(m+1))"
    result = {"rho": rho_text, "Rtower_limit": rho_text, "actual_ratio_limit": actual,
              "actual_limit_phase": kind, "d": str(d),
              "formula": "K^(-1)*rho^(1/(m+1))",
              "constant_power_certificate": mixed_constant_power_certificate(components),
              "time_hypothesis": "t_n->infinity", "floating_point_used": False}
    ell1 = ell[0] if ell else Fraction(0)
    if rho_value == 1:
        result["actual_ratio_limit"] = "K^(-1)"
        if m == 1 and ell1 == 1 and multiplicity == 1:
            result["actual_ratio_limit"] = "1/(2*sqrt(2))"
            result["same_K_as_round107_critical_counterexample"] = True
            if len(ell) <= 2:
                result["matches_round107_critical_counterexample"] = True
    return result


def candidate_modulus(cost, time, delta, log_powers):
    """Exact rational special cases only; deeper values remain symbolic real expressions."""
    cost = nonnegative_rational(cost, "total cost")
    time = nonnegative_rational(time, "common time")
    delta = positive_rational(delta, "candidate cost exponent")
    lam = canonical_powers(log_powers, "candidate log powers")
    if cost == 0:
        return {"kind": "rational", "value": "0"}
    if len(lam) <= 2:
        lam1 = lam[0] if lam else Fraction(0)
        lam2 = lam[1] if len(lam) == 2 else Fraction(0)
        return previous.candidate_modulus(cost, time, delta, lam1, lam2)
    return {"kind": "exact_finite_log_tower_algebraic_expression",
            "expression": "C^delta*prod_(j=1)^p L_j(t)^lambda_j/(1+t)",
            "C": str(cost), "delta": str(delta), "lambda": vector_text(lam),
            "t": str(time), "evaluated_numerically": False}


def recovery_modulus(cost, time, minimum_order, minimum_log_powers):
    cost = nonnegative_rational(cost, "total cost")
    time = nonnegative_rational(time, "common time")
    m = positive_rational(minimum_order, "minimum order")
    ell = canonical_powers(minimum_log_powers, "minimum log powers")
    if cost == 0:
        return {"kind": "rational", "value": "0"}
    if len(ell) <= 2:
        ell1 = ell[0] if ell else Fraction(0)
        ell2 = ell[1] if len(ell) == 2 else Fraction(0)
        return previous.recovery_modulus(cost, time, m, ell1, ell2)
    return {"kind": "exact_finite_log_tower_algebraic_expression",
            "expression": "C^(m+1)*prod_(j=1)^(q_*) L_j(t)^(ell_*j)/(1+t)",
            "C": str(cost), "m": str(m), "ell_*": vector_text(ell),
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
    """One of two explicit families covering every noncalibrated real parameter choice."""
    m, ell, _, _ = signature_values(components)
    d = m + 1
    delta = positive_rational(delta, "candidate cost exponent")
    lam = canonical_powers(log_powers, "candidate log powers")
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
                "cost_sequence":
                    "C_n=((1+n)/prod_(j=1)^(q_*) L_j(n)^(ell_*j))^(1/(m+1))",
                "calibrated_modulus_exact": "Rtower,n=1",
                "actual_ratio_limit": "K^(-1)", "actual_recovery": False,
                "candidate_modulus_exact":
                    "S_n=(1+n)^(delta/(m+1)-1)*prod_j L_j(n)^(lambda_j-ell_*j*delta/(m+1))",
                "candidate_polynomial_exponent": str(polynomial),
                "candidate_tower_exponents": vector_text(exponents),
                "first_negative_log_level": level,
                "candidate_modulus_limit": "0", "candidate_vanishing_mechanism": _vanishing_mechanism(level),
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
            "candidate_modulus_exact": "S_n=1", "candidate_modulus_limit": "1",
            "calibrated_modulus_exact":
                "Rtower,n=(1+n)^((m+1)/delta-1)*prod_j L_j(n)^(ell_*j-lambda_j*(m+1)/delta)",
            "calibrated_polynomial_exponent": str(polynomial),
            "calibrated_tower_exponents": vector_text(exponents),
            "first_negative_log_level": level,
            "calibrated_modulus_limit": "0", "calibrated_vanishing_mechanism": _vanishing_mechanism(level),
            "actual_ratio_limit": "0", "actual_recovery": True,
            "false_certificate": "candidate stays at one although the actual ratio tends to zero",
            "implicit_root_or_numeric_log_used": False}


def calibration_certificate(components, delta, log_powers):
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    delta = positive_rational(delta, "candidate cost exponent")
    lam = canonical_powers(log_powers, "candidate log powers")
    comparison = compare_vectors(lam, ell)
    calibrated = delta == d and comparison == 0
    lower = delta < d or (delta == d and comparison < 0)
    level = first_vector_difference(lam, ell) if delta == d and not calibrated else None
    if calibrated:
        classification = "calibrated"
        family = None
    elif lower:
        classification = "lower_parameters_false_zero_certificate"
        family = separation_family(components, delta, lam, "lower")
    else:
        classification = "upper_parameters_false_nonzero_certificate"
        family = separation_family(components, delta, lam, "upper")
    prefix_truncated = (delta == d and len(lam) < len(ell) and lam == ell[:len(lam)])
    round107_old = (delta == d and len(lam) <= 2 and
                    lam == ell[:len(lam)] and len(ell) > 2)
    return {"candidate_parameters": {"cost_exponent": str(delta), "log_powers": vector_text(lam)},
            "calibrated_parameters": {"cost_exponent": str(d), "log_powers": vector_text(ell)},
            "minimum_order": str(m), "minimum_log_powers": vector_text(ell),
            "dominant_multiplicity": multiplicity, "classification": classification,
            "first_different_log_level": level,
            "is_universal_zero_limit_certificate": calibrated,
            "uniqueness_rule":
                "S_(delta,lambda) is universal iff delta=m+1 and canonical zero-trimmed lambda=ell_*",
            "candidate_modulus_expression": "S=C^delta*prod_(j=1)^p L_j(t)^lambda_j/(1+t)",
            "calibrated_modulus_expression": "Rtower=C^(m+1)*prod_j L_j(t)^(ell_*j)/(1+t)",
            "calibrated_zero_limit_rule": "C_n/F(t_n)->0 iff Rtower,n->0",
            "explicit_separation_family": family,
            "round107_componentwise_embedding_exact":
                all(len(row["log_powers"]) <= 2 for row in components.values()) and len(lam) <= 2,
            "round107_law_embedding_exact": len(ell) <= 2 and len(lam) <= 2,
            "truncated_prefix_candidate_fails": prefix_truncated,
            "round107_best_candidate_fails_when_deeper_tail_positive": round107_old,
            "multiplicity_changes_calibration_exponents": False,
            "deeper_log_power_changes_constant_power_denominator": False,
            "uniqueness_scope": "only the declared finite-tower candidate family modulo trailing zeros",
            "finite_query_infers_sequence_limit": False,
            "classification_source": "proved global real-parameter theorem, not finite-point extrapolation",
            "solver_used": False, "floating_point_used": False}


def analyze_target(query):
    components, time, cost, delta, lam = normalize_query(query)
    m, ell, _, _ = signature_values(components)
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "components": [{"component": name, "order": str(row["order"]),
                            "log_powers": vector_text(row["log_powers"])}
                           for name, row in components.items()],
            "time": str(time), "total_cost": str(cost),
            "dominance_signature": dominance_signature(components),
            "component_envelope_asymptotics": [
                dict(component=name, **component_envelope_asymptotic(row["order"], row["log_powers"]))
                for name, row in components.items()],
            "asymptotic_transfer": asymptotic_transfer(components),
            "candidate_modulus_value": candidate_modulus(cost, time, delta, lam),
            "calibrated_modulus_value": recovery_modulus(cost, time, m, ell),
            "calibration_certificate": calibration_certificate(components, delta, lam),
            "mathematical_parameter_scope":
                "every real a>0, every finite vector of nonnegative real log powers, delta>0, and every finite nonnegative real candidate vector",
            "machine_exact_parameter_scope":
                "positive or nonnegative rational entries as appropriate; finite exact lists, rational cost and common time",
            "finite_query_infers_sequence_limit": False,
            "finite_stage_or_grid_limit_inference_used": False,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "solver_used": False,
            "independent_component_times_added": False,
            "infinite_depth_components_added": False,
            "old_17_regions_projection_tower_or_fibers_reproduced": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def _components(specification):
    query = make_query(components=specification)
    components, _, _, _, _ = normalize_query(query)
    return components


def tower_dominance_asymptotic_and_transfer_audit():
    specifications = [
        ("depth3_critical_a1", (("a", 1, (1, 1, 1)),), 2, "8", ["a"]),
        ("depth4_internal_zero", (("a", 1, (1, 0, 2, 3)),), 2, "8", ["a"]),
        ("round107_component_embedding", (("a", 1, (1, 1)), ("b", 2, ())), 2, "8", ["a"]),
        ("round106_component_embedding", (("a", 1, (1,)), ("b", 2, ())), 2, "8", ["a"]),
        ("pure_algebraic", (("a", 1, ()), ("b", 2, (9, 9, 9))), 2, "4", ["a"]),
        ("fractional_order_deep_tower", (("a", "1/2", (3, "5/2", "7/3")), ("b", 1, (0, 9))),
         3, "19683/256", ["a"]),
        ("first_level_dominance", (("a", 1, (2, 0, 9)), ("b", 1, (1, 99, 99)),
                                    ("c", 1, (1, 2))), 2, "8", ["c"]),
        ("second_level_dominance", (("a", 1, (0, 2, 5)), ("b", 1, (0, 1, 99)),
                                     ("c", 1, (1, 0))), 2, "4", ["b"]),
        ("third_and_fourth_level_dominance", (("a", 1, (1, 1, 3)),
                                               ("b", 1, (1, 1, 2, 9)),
                                               ("c", 1, (1, 1, 2, 4))), 2, "8", ["c"]),
        ("multiplicity_and_trailing_zeros", (("a", 1, (1, 1, 2)),
                                              ("b", 1, (1, 1, 2, 0, 0)),
                                              ("c", 1, (1, 1, 3)), ("d", 2, ())),
         2, "32", ["a", "b"]),
    ]
    rows, transfer_rows = [], []
    class_names, legacy_classes, levels = set(), set(), set()
    for name, specification, expected_power, expected_value, dominant in specifications:
        components = _components(specification)
        signature = dominance_signature(components)
        transfer = asymptotic_transfer(components)
        certificate = transfer["constant_power_certificate"]
        require(signature["dominant_components"] == dominant, name + " dominant")
        require(certificate["power"] == expected_power, name + " least power")
        require(certificate["value"] == expected_value, name + " exact power value")
        require(Fraction(certificate["value"]) > 0, name + " positive constant")
        require(certificate["least_positive_power_with_separately_integral_exponents"] and
                not certificate["least_positive_rational_K_power_claimed"] and
                not certificate["floating_point_used"], name)
        require(not certificate["deeper_log_denominators_enter_power"], name + " deeper-free constant")
        for row in signature["components"]:
            class_names.add(row["class"])
            legacy_classes.add(row["round107_compatible_class"])
            if row["first_different_log_level"] is not None:
                levels.add(row["first_different_log_level"])
        for endpoint in (0, 1, 2, "infinity"):
            row = transfer_limit(components, endpoint)
            expected_phase = ("zero" if endpoint == 0 else "infinity" if endpoint == "infinity"
                              else "finite_positive")
            require(row["actual_limit_phase"] == expected_phase, name + " phase")
            require(row["time_hypothesis"] == "t_n->infinity", name + " time hypothesis")
            transfer_rows.append({"family": name, "transfer": row})
        rows.append({"name": name, "dominance_signature": signature,
                     "asymptotic_transfer": transfer})
    require(class_names == {"dominant", "larger_algebraic_order",
                            "same_order_lexicographically_larger_log_tower"}, "all general dominance classes")
    require(levels == {1, 2, 3, 4}, "first four lexicographic difference levels")
    critical = transfer_limit(_components((("a", 1, (1, 1, 1, 5)),)), 1)
    embedded = transfer_limit(_components((("a", 1, (1, 1)),)), 1)
    require(critical["actual_ratio_limit"] == embedded["actual_ratio_limit"] == "1/(2*sqrt(2))",
            "critical K is independent of every level beyond the first")
    require(embedded["matches_round107_critical_counterexample"], "round107 exact critical regression")
    scope_counterexamples = []
    for order, canonical_power, smaller_power, smaller_value, reason in (
            (1, 2, 1, "2", "K=2 when m=1, ell_1=0 and s=1"),
            (8, 9, 3, "729/256", "K=(9/8)*8^(1/9), hence K^3=(9/8)^3*2")):
        certificate = mixed_constant_power_certificate(_components((("scope", order, ()),)))
        require(certificate["power"] == canonical_power and
                not certificate["least_positive_rational_K_power_claimed"],
                "canonical power scope")
        scope_counterexamples.append({
            "minimum_order": str(order), "minimum_log_powers": [],
            "canonical_power": certificate["power"], "smaller_power": smaller_power,
            "smaller_power_value": smaller_value, "reason": reason})
    all_rows = rows + [{"name": "endpoint_transfers", "rows": transfer_rows}]
    return {"rows": all_rows, "rows_sha256": _rows_digest(all_rows),
            "constant_rows_sha256": _rows_digest(rows),
            "endpoint_transfer_rows_sha256": _rows_digest(transfer_rows),
            "canonical_power_scope_counterexamples": scope_counterexamples,
            "canonical_power_scope_counterexamples_sha256": _rows_digest(scope_counterexamples),
            "counts": {"mixed_family_count": len(rows), "exact_constant_power_count": len(rows),
                       "endpoint_transfer_count": len(transfer_rows),
                       "general_dominance_class_count": len(class_names),
                       "round107_compatible_class_count": len(legacy_classes),
                       "observed_difference_level_count": len(levels),
                       "critical_round107_regression_count": 1,
                       "canonical_power_scope_counterexample_count": len(scope_counterexamples)},
            "violation_count": 0,
            "finite_tower_lexicographic_signature_is_complete_for_finite_mixtures": True,
            "deeper_levels_change_scale_but_not_K": True,
            "canonical_power_is_scoped_to_separately_integral_exponents": True,
            "absolute_least_rational_K_power_claimed": False,
            "limsup_transfer_covers_zero_finite_positive_and_infinity": True,
            "arbitrary_sequence_phase_proof_uses_bounded_and_unbounded_time_subsequences": True,
            "numeric_limits_or_roots_used": False,
            "finite_examples_replace_general_real_parameter_proof": False}


def finite_tower_uniqueness_audit():
    base = (("a", 1, (1, 1, 2, 1)), ("b", 2, (0, 9)))
    fractional = (("a", "1/2", ("3/2", "1/4", "5/6")), ("b", 2, ()))
    round107 = (("a", 1, (1, 2)), ("b", 2, ()))
    law_only = (("a", 1, (1, 1)), ("b", 1, (1, 2, 5)))
    specifications = [
        ("calibrated_deep", base, 2, (1, 1, 2, 1), "calibrated", None),
        ("calibrated_trailing_zero", base, 2, (1, 1, 2, 1, 0, 0), "calibrated", None),
        ("lower_delta", base, "3/2", (9, 9, 9, 9, 9), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_delta", base, 3, (), "upper_parameters_false_nonzero_certificate", "upper"),
        ("lower_level1", base, 2, (0, 99, 99), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_level1", base, 2, (2,), "upper_parameters_false_nonzero_certificate", "upper"),
        ("lower_level2", base, 2, (1, 0, 99), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_level2", base, 2, (1, 2), "upper_parameters_false_nonzero_certificate", "upper"),
        ("lower_level3", base, 2, (1, 1, 1, 99), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_level3", base, 2, (1, 1, 3), "upper_parameters_false_nonzero_certificate", "upper"),
        ("lower_level4", base, 2, (1, 1, 2, 0), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_level4", base, 2, (1, 1, 2, 2), "upper_parameters_false_nonzero_certificate", "upper"),
        ("lower_missing_depth", base, 2, (1, 1, 2), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_extra_depth", base, 2, (1, 1, 2, 1, 1), "upper_parameters_false_nonzero_certificate", "upper"),
        ("fractional_calibrated", fractional, "3/2", ("3/2", "1/4", "5/6"), "calibrated", None),
        ("fractional_lower_level3", fractional, "3/2", ("3/2", "1/4", 0),
         "lower_parameters_false_zero_certificate", "lower"),
        ("round107_calibrated", round107, 2, (1, 2), "calibrated", None),
        ("round107_law_only", law_only, 2, (1, 1), "calibrated", None),
    ]
    rows = []
    mechanisms = set()
    for name, specification, delta, lam, expected_class, side in specifications:
        components = _components(specification)
        certificate = calibration_certificate(components, delta, lam)
        require(certificate["classification"] == expected_class, name + " class")
        require(certificate["is_universal_zero_limit_certificate"] == (side is None), name + " validity")
        family = certificate["explicit_separation_family"]
        if side is None:
            require(family is None, name + " no counterexample")
        else:
            require(family["side"] == side, name + " side")
            require(not family["implicit_root_or_numeric_log_used"], name + " explicit proof")
            mechanisms.add(family["candidate_vanishing_mechanism" if side == "lower"
                                  else "calibrated_vanishing_mechanism"])
            if side == "lower":
                require(family["calibrated_modulus_exact"] == "Rtower,n=1" and
                        family["candidate_modulus_limit"] == "0" and
                        not family["actual_recovery"], name + " lower separation")
            else:
                require(family["candidate_modulus_exact"] == "S_n=1" and
                        family["calibrated_modulus_limit"] == "0" and
                        family["actual_recovery"], name + " upper separation")
            require(separation_family(components, delta, lam, side) == family, name + " direct family")
        rows.append({"name": name, "certificate": certificate})
    require(len(mechanisms) == 6, "polynomial and five successive log-level mechanisms")
    components = _components(base)
    m, ell, _, _ = signature_values(components)
    d = m + 1
    vectors = [(), (0,), (1,), (2,), (1, 0), (1, 1), (1, 1, 1), (1, 1, 2),
               (1, 1, 2, 0), (1, 1, 2, 1), (1, 1, 2, 2), (1, 1, 2, 1, 0), (1, 1, 2, 1, 1)]
    coverage = 0
    for delta in map(Fraction, ("1/2", 1, "3/2", 2, 3)):
        for raw_lam in vectors:
            lam = canonical_powers(raw_lam)
            if delta == d and lam == ell:
                continue
            comparison = compare_vectors(lam, ell)
            lower = delta < d or (delta == d and comparison < 0)
            upper = delta > d or (delta == d and comparison > 0)
            require(lower != upper, "exhaustive disjoint wrong-parameter split")
            certificate = calibration_certificate(components, delta, lam)
            expected = "lower_parameters_false_zero_certificate" if lower else "upper_parameters_false_nonzero_certificate"
            require(certificate["classification"] == expected, "grid agrees with proved partition")
            coverage += 1
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"parameter_certificate_count": len(rows), "calibrated_count": 5,
                       "lower_counterexample_count": 7, "upper_counterexample_count": 6,
                       "vanishing_mechanism_count": len(mechanisms),
                       "wrong_parameter_grid_coverage_check_count": coverage},
            "violation_count": 0,
            "all_real_wrong_parameters_covered_by_two_symbolic_families": True,
            "lower_family_has_Rtower_exactly_one": True,
            "upper_family_has_candidate_exactly_one": True,
            "trailing_zero_candidates_are_same_certificate_not_distinct_parameters": True,
            "uniqueness_limited_to_declared_finite_tower_family": True,
            "finite_grid_used_as_real_parameter_proof": False,
            "implicit_function_numerical_log_or_solver_used": False}


def round107_embedding_and_truncation_audit():
    rows = []
    for order in (1, 2):
        for ell in (0, 1, "1/2"):
            for r in (0, 1):
                for time in (0, 1, 8):
                    for cost in (0, 1, "2/3"):
                        components = _components((("a", order, (ell, r)),))
                        m, powers, _, _ = signature_values(components)
                        delta, lam = m + 1, powers
                        candidate = candidate_modulus(cost, time, delta, lam)
                        recovery = recovery_modulus(cost, time, m, powers)
                        old_query = previous.make_query(components=(("a", order, ell, r),), time=time,
                            cost=cost, cost_exponent=str(delta), log_exponent=str(ell), iter_log_exponent=str(r))
                        old_result = previous.analyze_target(old_query)
                        require(candidate == old_result["candidate_modulus_value"],
                                "exact round107 candidate embedding")
                        require(recovery == old_result["calibrated_modulus_value"],
                                "exact round107 calibrated-modulus embedding")
                        certificate = calibration_certificate(components, delta, lam)
                        require(certificate["classification"] ==
                                old_result["calibration_certificate"]["classification"] == "calibrated",
                                "round107 calibrated classification")
                        require(certificate["round107_componentwise_embedding_exact"] and
                                certificate["round107_law_embedding_exact"], "round107 embedding flags")
                        require(mixed_constant_power_certificate(components)["value"] ==
                                old_result["asymptotic_transfer"]["constant_power_certificate"]["value"],
                                "same complete constant power")
                        rows.append({"order": str(m), "log_powers": vector_text(powers),
                                     "time": str(Fraction(time)), "cost": str(Fraction(cost)),
                                     "candidate": candidate, "round107": old_result["candidate_modulus_value"],
                                     "constant_power": mixed_constant_power_certificate(components)["value"]})
    failures = []
    for depth in (3, 4, 5, 6):
        powers = tuple([1, 1] + list(range(2, depth)))
        components = _components((("a", 1, powers),))
        certificate = calibration_certificate(components, 2, (1, 1))
        require(certificate["classification"] == "lower_parameters_false_zero_certificate",
                "old round107 modulus fails")
        require(certificate["round107_best_candidate_fails_when_deeper_tail_positive"] and
                certificate["truncated_prefix_candidate_fails"], "positive deeper tail failure flags")
        family = certificate["explicit_separation_family"]
        require(family["calibrated_modulus_exact"] == "Rtower,n=1" and
                family["actual_ratio_limit"] == "K^(-1)" and
                family["candidate_modulus_limit"] == "0", "old modulus false zero certificate")
        failures.append({"depth": depth, "log_powers": vector_text(canonical_powers(powers)),
                         "certificate": certificate})
    fixed_depth = []
    for p in range(5):
        powers = tuple([0] * p + [1])
        components = _components((("a", 1, powers),))
        certificate = calibration_certificate(components, 2, powers[:p])
        require(certificate["classification"] == "lower_parameters_false_zero_certificate" and
                certificate["truncated_prefix_candidate_fails"], "no fixed depth covers every finite tower")
        fixed_depth.append({"candidate_depth": p, "required_depth": p + 1,
                            "first_different_log_level": certificate["first_different_log_level"],
                            "classification": certificate["classification"]})
    transfers = []
    new_components = _components((("a", 1, (1, 1)),))
    old_components, _, _, _, _, _ = previous.normalize_query(previous.make_query(
        components=(("a", 1, 1, 1),)))
    for endpoint in (0, 1, 2, "infinity"):
        new = transfer_limit(new_components, endpoint)
        old = previous.transfer_limit(old_components, endpoint)
        require(new["actual_ratio_limit"] == old["actual_ratio_limit"] and
                new["actual_limit_phase"] == old["actual_limit_phase"], "exact transfer embedding")
        transfers.append({"rho": str(endpoint), "actual_ratio_limit": new["actual_ratio_limit"],
                          "phase": new["actual_limit_phase"]})
    law_components = _components((("a", 1, (1, 1)), ("b", 1, (1, 2, 5))))
    law_certificate = calibration_certificate(law_components, 2, (1, 1))
    require(law_certificate["classification"] == "calibrated" and
            law_certificate["round107_law_embedding_exact"] and
            not law_certificate["round107_componentwise_embedding_exact"], "law-only embedding distinction")
    all_rows = rows + [{"name": "old_round107_modulus_failures", "rows": failures},
                       {"name": "fixed_depth_noncoverage", "rows": fixed_depth},
                       {"name": "transfer_embedding", "rows": transfers},
                       {"name": "law_only_embedding", "certificate": law_certificate}]
    return {"rows": all_rows, "rows_sha256": _rows_digest(all_rows),
            "exact_modulus_rows_sha256": _rows_digest(rows),
            "old_modulus_failure_rows_sha256": _rows_digest(failures),
            "fixed_depth_rows_sha256": _rows_digest(fixed_depth),
            "counts": {"exact_modulus_equality_count": len(rows),
                       "exact_constant_power_equality_count": len(rows),
                       "old_round107_failure_count": len(failures),
                       "fixed_depth_noncoverage_count": len(fixed_depth),
                       "exact_transfer_embedding_count": len(transfers),
                       "law_only_embedding_count": 1},
            "violation_count": 0,
            "round107_componentwise_law_exactly_embedded": True,
            "round107_modulus_cannot_absorb_positive_deeper_levels": True,
            "no_fixed_candidate_depth_covers_all_finite_towers": True,
            "dominant_law_embedding_distinguished_from_componentwise_embedding": True,
            "round107_witness_rewritten": False}


def finite_query_semantics_audit():
    queries = [
        ("sample", sample_query()),
        ("algebraic", make_query(components=(("a", 1, ()), ("b", 2, (3, 4))),
                                  cost_exponent=2, candidate_log_powers=())),
        ("deep_fractional", make_query(components=(("a", "1/3", ("2/3", "4/5", "6/7", "8/9")),),
                                        cost_exponent="4/3", candidate_log_powers=("2/3", "4/5", "6/7", "8/9"))),
        ("trailing_zero", make_query(components=(("a", 1, (1, 2, 0, 0)),), cost_exponent=2,
                                      candidate_log_powers=(1, 2, 0))),
        ("round107", make_query(components=(("a", 1, (1, 2)), ("b", 2, ())), cost_exponent=2,
                                 candidate_log_powers=(1, 2))),
        ("upper_extra", make_query(components=(("a", 1, (1, 2)),), cost_exponent=2,
                                    candidate_log_powers=(1, 2, 1))),
        ("zero_cost", make_query(cost=0)),
        ("rational_time", make_query(time="7/3", cost="5/4")),
    ]
    rows = []
    semantic_checks = 0
    for name, query in queries:
        result = analyze_target(query)
        require(result["schema"] == OUTPUT_SCHEMA and result["claim_ids"] == CLAIM_IDS, name)
        require(len(result["components"]) == len(query["components"]), name + " component count")
        require(not result["finite_query_infers_sequence_limit"] and
                not result["finite_stage_or_grid_limit_inference_used"], name + " no finite inference")
        require(not result["numeric_root_finding_used"] and not result["solver_used"] and
                not result["floating_point_accepted"], name + " symbolic scope")
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        require(canonical_bytes(analyze_target(reversed_query)) == canonical_bytes(result), name + " permutation")
        semantic_checks += 6
        rows.append({"name": name, "result": result})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"finite_query_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": semantic_checks},
            "violation_count": 0,
            "finite_query_is_a_symbolic_certificate_not_a_sequence": True,
            "trailing_zero_normalization_is_semantic_not_a_new_certificate": True,
            "arbitrary_real_text_or_float_accepted": False}


def failure_classification_audit():
    preserved = [
        "common-time finite component model and all previous formal witnesses remain frozen",
        "zero, finite-positive and infinity endpoint transfer remains exact when time tends to infinity",
        "arbitrary-sequence phase equivalence uses bounded and unbounded time subsequences",
        "all component depths <=2 and candidate depth <=2 embed the round107 component model and law",
        "only the first log level enters the full constant and its canonical separately integral power",
    ]
    refined = [
        "three scalar layers become a lexicographically ordered finite vector of arbitrary finite depth",
        "trailing zero representations are canonicalized before dominance and uniqueness comparisons",
        "first differing log level replaces separate second-layer-only reasoning",
        "two explicit families now cover polynomial errors and a first error at any finite log level",
        "fixed-depth prefix truncation is a lower-parameter false zero certificate",
        "extra positive candidate levels are upper-parameter false nonzero certificates",
    ]
    forbidden = [
        "use only (m,ell_*1,ell_*2) when deeper dominant powers differ",
        "treat different trailing-zero list lengths as different mathematical certificates",
        "let deeper log denominators change the canonical constant power",
        "claim the canonical separately integral power is the absolute least rational K power",
        "claim one fixed candidate depth covers every finite tower",
        "infer a sequence limit from finitely many queries or a finite grid",
        "use numeric logarithms, implicit root finding, floating point, or a solver as the general proof",
        "claim pointwise equality of actual ratio and calibrated modulus",
        "apply the exact K transfer constant to arbitrary bounded-time sequences",
        "add independent component times or infinite-depth components silently",
        "claim uniqueness against every conceivable observable",
        "rewrite the round107 witness or any earlier successful report",
        "start round109 without a separate explicit authorization",
    ]
    rows = ([{"class": "preserved", "text": text} for text in preserved] +
            [{"class": "requires_finite_tower_calibration", "text": text} for text in refined] +
            [{"class": "forbidden", "text": text} for text in forbidden])
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "preserved": preserved,
            "requires_finite_tower_calibration": refined, "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved), "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)},
            "violation_count": 0, "round107_zero_limit_theorem_replaced": False,
            "old_round107_counterexample_relabeled_as_new": False}


def external_examples():
    examples = [
        ("pure_round107", make_query(components=(("a", 1, (1, 1)), ("b", 2, ())), cost_exponent=2,
                                      candidate_log_powers=(1, 1))),
        ("deep3_calibrated", sample_query()),
        ("deep4_old_truncation", make_query(components=(("a", 1, (1, 1, 2, 3)),), cost_exponent=2,
                                             candidate_log_powers=(1, 1))),
        ("trailing_zero_same", make_query(components=(("a", 1, (1, 2, 0, 0)),), cost_exponent=2,
                                           candidate_log_powers=(1, 2, 0, 0, 0))),
        ("multiplicity_constant", make_query(components=(("a", 1, (1, 1, 2)),
                                                          ("b", 1, (1, 1, 2, 0)),
                                                          ("c", 2, ())), cost_exponent=2,
                                              candidate_log_powers=(1, 1, 2))),
        ("level4_dominance", make_query(components=(("a", 1, (1, 1, 2, 9)),
                                                     ("b", 1, (1, 1, 2, 4))), cost_exponent=2,
                                         candidate_log_powers=(1, 1, 2, 4))),
        ("general_rational_symbolic", make_query(components=(("a", "1/2", (3, "5/2", "7/3")),),
                                                  time="5/2", cost="7/4", cost_exponent="3/2",
                                                  candidate_log_powers=(3, "5/2", "7/3"))),
        ("algebraic", make_query(components=(("a", 1, ()), ("b", 2, (4, 5, 6))), cost_exponent=2,
                                  candidate_log_powers=())),
        ("upper_extra_depth", make_query(components=(("a", 1, (1, 2)),), cost_exponent=2,
                                          candidate_log_powers=(1, 2, 1))),
    ]
    rows = []
    semantic_checks = 0
    for name, query in examples:
        output = analyze_target(query)
        signature = output["dominance_signature"]
        certificate = output["calibration_certificate"]
        require(output["schema"] == OUTPUT_SCHEMA and output["claim_ids"] == CLAIM_IDS, name)
        require(signature["component_count"] == len(query["components"]), name)
        require(output["asymptotic_transfer"]["constant_power_certificate"]["power"] >= 1, name)
        if name == "deep4_old_truncation":
            require(certificate["round107_best_candidate_fails_when_deeper_tail_positive"] and
                    certificate["classification"] == "lower_parameters_false_zero_certificate", name)
        elif name == "upper_extra_depth":
            require(certificate["classification"] == "upper_parameters_false_nonzero_certificate", name)
        elif name == "level4_dominance":
            require(signature["dominant_components"] == ["b"] and
                    signature["observed_first_difference_levels"] == [4], name)
        elif name == "multiplicity_constant":
            require(output["asymptotic_transfer"]["constant_power_certificate"]["value"] == "32", name)
        elif name == "general_rational_symbolic":
            require(output["asymptotic_transfer"]["constant_power_certificate"]["value"] == "19683/256", name)
        else:
            require(certificate["classification"] == "calibrated", name)
        require(not output["finite_query_infers_sequence_limit"] and
                not output["numeric_root_finding_used"] and not output["solver_used"], name)
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        require(canonical_bytes(analyze_target(reversed_query)) == canonical_bytes(output), name + " permutation")
        semantic_checks += 5
        rows.append({"name": name, "output": output})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"external_example_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": semantic_checks},
            "violation_count": 0, "all_outputs_are_symbolic_exact_certificates": True,
            "finite_examples_used_as_uniqueness_proof": False}


_MISSING = object()


def alter(query, path, value=_MISSING, delete=False):
    target = query
    for key in path[:-1]:
        target = target[key]
    if delete:
        target.pop(path[-1])
    else:
        target[path[-1]] = value
    return query


def invalid_input_audit():
    cases = []

    def add(name, path, value=_MISSING, delete=False):
        cases.append((name, lambda q, path=path, value=value, delete=delete:
                      analyze_target(alter(q, path, value, delete))))

    add("wrong_schema", ("schema",), "x")
    add("query_extra_field", ("extra",), 0)
    add("missing_time", ("time",), delete=True)
    add("components_not_list", ("components",), {})
    add("empty_components", ("components",), [])
    add("component_not_object", ("components", 0), "x")
    add("component_extra_field", ("components", 0, "extra"), 0)
    add("component_missing_log_powers", ("components", 0, "log_powers"), delete=True)
    add("empty_component_name", ("components", 0, "component"), "")
    add("nonstring_component_name", ("components", 0, "component"), 1)
    add("duplicate_component", ("components", 1, "component"), "tower")
    for name, value in [("zero_order", 0), ("negative_order", "-1"), ("float_order", 0.5),
                        ("boolean_order", True), ("sqrt_order", "sqrt(2)"), ("pi_order", "pi"),
                        ("null_order", None), ("fraction_object_order", Fraction(1, 2))]:
        add(name, ("components", 0, "order"), value)
    for name, value in [("log_powers_object", {}), ("log_powers_tuple", (1, 1)),
                        ("log_powers_string", "1,1"), ("log_powers_null", None)]:
        add(name, ("components", 0, "log_powers"), value)
    bad_powers = [("negative_log_power", -1), ("float_log_power", 0.5), ("boolean_log_power", False),
                  ("sqrt_log_power", "sqrt(2)"), ("infinite_log_power", "infinity"),
                  ("null_log_power", None), ("decimal_log_power", "1.0"),
                  ("fraction_object_log_power", Fraction(1, 2)), ("nested_log_power", [1])]
    for name, value in bad_powers:
        add(name, ("components", 0, "log_powers", 0), value)
        add("deep_" + name, ("components", 0, "log_powers", 2), value)
    for name, value in [("zero_delta", 0), ("negative_delta", "-1"), ("float_delta", 0.5),
                        ("boolean_delta", True), ("sqrt_delta", "sqrt(2)"), ("null_delta", None),
                        ("fraction_object_delta", Fraction(2, 1))]:
        add(name, ("candidate_modulus", "cost_exponent"), value)
    add("candidate_extra_field", ("candidate_modulus", "extra"), 0)
    add("candidate_missing_log_powers", ("candidate_modulus", "log_powers"), delete=True)
    add("candidate_log_powers_not_list", ("candidate_modulus", "log_powers"), {})
    for name, value in bad_powers:
        add("candidate_" + name, ("candidate_modulus", "log_powers", 0), value)
    for field in ("time", "cost"):
        for name, value in [("negative", -1), ("float", 0.5), ("boolean", True),
                            ("sqrt", "sqrt(2)"), ("null", None), ("fraction_object", Fraction(1, 2))]:
            add(field + "_" + name, (field,), value)
    cases.append(("query_not_object", lambda q: analyze_target("x")))
    raw_cases = [
        ("duplicate_json_key", b'{"schema":"typeb.branch01.finite-log-tower-recovery-query.v1","schema":"x"}'),
        ("json_float", b'{"schema":"typeb.branch01.finite-log-tower-recovery-query.v1","x":0.5}'),
        ("json_nan", b'{"schema":"typeb.branch01.finite-log-tower-recovery-query.v1","x":NaN}'),
        ("json_infinity", b'{"schema":"typeb.branch01.finite-log-tower-recovery-query.v1","x":Infinity}'),
        ("invalid_utf8", b'\xff'), ("trailing_json", b'{} {}'),
    ]
    rows = []
    for name, function in cases:
        try:
            function(copy.deepcopy(sample_query()))
        except ValueError:
            rows.append({"name": name, "rejected": True})
        else:
            raise AssertionError("invalid input accepted: " + name)
    for name, raw in raw_cases:
        try:
            analyze_input_bytes(raw)
        except (ValueError, UnicodeDecodeError, json.JSONDecodeError):
            rows.append({"name": name, "rejected": True})
        else:
            raise AssertionError("invalid raw input accepted: " + name)
    require(len({row["name"] for row in rows}) == len(rows), "unique invalid case names")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "invalid_case_count": len(rows), "all_invalid_cases_rejected": True,
            "candidate_exponent_domain_strictly_checked": True,
            "arbitrary_depth_vector_entries_strictly_checked": True,
            "external_fraction_objects_rejected": True, "violation_count": 0}


def build_audit():
    dominance = tower_dominance_asymptotic_and_transfer_audit()
    uniqueness = finite_tower_uniqueness_audit()
    embedding = round107_embedding_and_truncation_audit()
    finite = finite_query_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    previous_path = ROOT / "见证/运输/branch01-iterated-log-tail-recovery.json"
    require(sha256(previous_path.read_bytes()) == PREVIOUS_WITNESS_SHA256, "round107 witness identity")
    sections = (dominance, uniqueness, embedding, finite, failures, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    return {"schema": AUDIT_SCHEMA, "branch": "01", "round": 108, "date": "2026-12-16",
            "claim_ids": CLAIM_IDS,
            "direct_predecessor": {"round": 107, "witness_path": path_label(previous_path),
                                   "witness_sha256": PREVIOUS_WITNESS_SHA256,
                                   "claims_recorded_as_direct_predecessor": ["B01-T254", "B01-T255"]},
            "construction": {
                "tail_family": "q_(a,ell,k)=(k+1)^(-a)*prod_(j=1)^q H_j(k+1)^(-ell_j), q finite",
                "log_tower": "H_1(x)=log(e*x), H_(j+1)(x)=log(e+H_j(x)); safe L_j uses the same recurrence with t",
                "reads_saved_round108_target": False, "solver_used": False,
                "numeric_root_finding_used": False, "floating_point_used": False,
                "independent_time_assumption_added": False, "infinite_depth_assumption_added": False,
                "main_uses_round107_only_for_frozen_embedding_and_exact_special_values": True,
                "finite_tower_signature_asymptotic_and_separation_constructed_locally": True,
                "independent_endpoint_imports_no_typeb_package": True,
                "strict_finite_vector_candidate_query_schema": True,
                "tower_dominance_asymptotic_and_transfer_audit_separately_named": True,
                "finite_tower_uniqueness_audit_separately_named": True,
                "round107_embedding_and_truncation_audit_separately_named": True,
                "finite_query_semantics_audit_separately_named": True,
                "failure_classification_audit_separately_named": True,
                "external_examples_and_invalid_input_audit_separately_named": True,
                "arbitrary_real_text_parsed_as_exact": False,
                "finite_samples_used_as_general_real_parameter_proof": False},
            "definitions": {
                "tail_model": "q_(a,ell,k)=(k+1)^(-a)*prod_(j=1)^q H_j(k+1)^(-ell_j), one common time",
                "canonical_vectors": "remove trailing zeros; compare all remaining finite vectors after zero extension",
                "signature": "m=min a; ell_* is lexicographically least zero-extended vector among a=m; s=multiplicity; d=m+1",
                "full_constant": "K=s*((m+1)/m)*m^(1/(m+1))*(m+1)^(ell_*1/(m+1)); independent of every level j>=2",
                "mixed_asymptotic": "F~K*t^(1/d)*prod_(j=1)^(q_*) log^[j](t)^(-ell_*j/d)",
                "constant_power": "canonical least N making N/(m+1) and N*ell_*1/(m+1) separately integral; all deeper denominators excluded; no absolute least rational-K-power claim",
                "calibrated_modulus": "Rtower=C^(m+1)*prod_(j=1)^(q_*) L_j(t)^(ell_*j)/(1+t)",
                "candidate_modulus": "S_(delta,lambda)=C^delta*prod_(j=1)^p L_j(t)^lambda_j/(1+t), p finite",
                "limsup_transfer": "if t_n->infinity, limsup C_n/F(t_n)=K^(-1)*(limsup Rtower,n)^(1/(m+1))",
                "arbitrary_sequence_phase": "phase(limsup actual ratio)=phase(limsup Rtower) without a time hypothesis",
                "lower_counterexample": "t_n=n,C_n=((1+n)/prod_j L_j(n)^(ell_*j))^(1/(m+1)); Rtower=1",
                "upper_counterexample": "t_n=n,C_n=((1+n)/prod_j L_j(n)^lambda_j)^(1/delta); S=1",
                "uniqueness": "universal zero-limit candidate iff delta=m+1 and canonical lambda=ell_*",
                "round107_embedding": "all depths <=2 and candidate depth <=2 give the exact round107 model and law",
                "fixed_depth_failure": "a proper prefix candidate is lower whenever a positive deeper dominant entry remains",
                "scope": "uniqueness is inside the declared finite-tower family modulo trailing zeros only"},
            "tower_dominance_asymptotic_and_transfer_audit": dominance,
            "finite_tower_uniqueness_audit": uniqueness,
            "round107_embedding_and_truncation_audit": embedding,
            "finite_query_semantics_audit": finite,
            "failure_classification_audit": failures,
            "external_examples": external, "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_finite_tower_calibration": failures["requires_finite_tower_calibration"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "boundaries": {
                "all_real_parameters_covered_by_theorem": True,
                "machine_parameters_restricted_to_exact_rational_syntax": True,
                "arbitrary_finite_depth_components_covered": True,
                "finite_mixture_lexicographic_tower_dominance_proved": True,
                "trailing_zero_canonicalization_proved": True,
                "deeper_log_scales_without_extra_constant_proved": True,
                "time_to_infinity_limsup_constant_transfer_proved": True,
                "arbitrary_sequence_three_phase_equivalence_proved": True,
                "finite_tower_candidate_unique_calibration_proved": True,
                "two_explicit_counterexample_families_cover_every_wrong_parameter_pair": True,
                "round107_componentwise_law_exactly_embedded_when_depth_at_most_two": True,
                "fixed_candidate_depth_cannot_cover_every_finite_tower": True,
                "multiplicity_changes_only_constant_not_calibration": True,
                "deeper_log_denominator_changes_constant_power": False,
                "absolute_least_rational_K_power_claimed": False,
                "constant_transfer_claimed_for_bounded_time": False,
                "pointwise_actual_ratio_and_modulus_equality_claimed": False,
                "uniqueness_against_every_conceivable_observable_claimed": False,
                "arbitrary_nonalgebraic_tails_covered": False,
                "infinite_depth_components_covered": False,
                "infinite_component_families_covered": False,
                "independent_component_times_covered": False,
                "complete_observational_equivalence_theory_covered": False,
                "old_17_phase_projection_tower_or_fibers_reproduced": False,
                "finite_grid_used_as_general_proof": False,
                "numeric_root_finding_or_solver_used": False,
                "round066_formal_objects_created": False,
                "round107_formal_objects_created": True, "round108_formal_objects_created": True,
                "round109_formal_objects_created": False},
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
