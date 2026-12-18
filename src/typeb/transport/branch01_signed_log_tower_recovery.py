"""Branch 01, round 111: strictly positive orders, arbitrary real log powers, and signed recovery."""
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

from typeb.transport import branch01_critical_log_tower_recovery as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-signed-log-tower-recovery.json"
INPUT_SCHEMA = "typeb.branch01.signed-log-tower-recovery-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.signed-log-tower-recovery.result.v1"
AUDIT_SCHEMA = "typeb.branch01.signed-log-tower-recovery.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T262", "B01-T263"]
PREVIOUS_WITNESS_SHA256 = "d9101461a1ba34a7a47d723608dde6bf6d4bf66d281c059639f6933c4a087b0d"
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
    """Finite exact signed vectors; only trailing zeros are noncanonical."""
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


def make_query(components=(("negative_first", 2, 1, (-1, 2, -1)),
                           ("negative_first_trailing", 4, 1, (-1, 2, -1, 0)),
                           ("positive_competitor", 100, 1, (0, -100)),
                           ("higher_order", 7, 2, (-5, -5))),
               time=3, cost=2, cost_exponent=2, candidate_log_powers=(-1, 2, -1)):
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
                            "order": positive_rational(row["order"], "order"),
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
    require(all(row["amplitude"] > 0 and row["order"] > 0 for row in components.values()),
            "positive amplitudes and strictly positive orders")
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
            reason = legacy = "larger_algebraic_order"
        else:
            require(a == m and compare_vectors(powers, ell) > 0, "complete finite-tower partition")
            reason = "same_order_lexicographically_larger_log_tower"
            level = first_vector_difference(powers, ell)
            difference_levels.add(level)
            legacy = ("same_order_larger_log_power" if level == 1 else
                      "same_order_same_log_larger_iter_log_power" if level == 2 else
                      "same_order_prefix_equal_larger_deeper_log_power")
        rows.append({"component": name, "amplitude": str(row["amplitude"]), "order": str(a),
                     "log_powers": vector_text(powers), "class": reason,
                     "round108_compatible_class": legacy, "first_different_log_level": level,
                     "envelope_over_unit_dominant_envelope_limit": "amplitude-dependent positive constant"
                     if name in dominant else "0"})
    ell1 = ell[0] if ell else Fraction(0)
    ell2 = ell[1] if len(ell) >= 2 else Fraction(0)
    return {"minimum_order": str(m), "minimum_log_powers": vector_text(ell),
            "dominant_tower_depth": len(ell), "minimum_log_power": str(ell1),
            "minimum_iter_log_power": str(ell2), "dominant_multiplicity": multiplicity,
            "component_count": len(components), "dominant_components": list(dominant),
            "components": rows, "observed_first_difference_levels": sorted(difference_levels),
            "signature_order": "minimum algebraic order, then lexicographic minimum of zero-extended signed log-power vectors",
            "trailing_zero_representations_canonicalized": True,
            "negative_log_powers_present": any(value < 0 for row in components.values() for value in row["log_powers"]),
            "negative_powers_reverse_or_weakens_lexicographic_dominance": False,
            "amplitudes_change_dominant_set": False,
            "amplitudes_change_leading_constant_only": True,
            "deeper_than_first_log_powers_change_leading_constant": False,
            "fixed_depth_signature_is_sufficient_for_every_finite_tower": False}


def signed_log_derivative_certificate():
    """General real-power asymptotic proof; no sign assumption is made on ell_j."""
    return {
        "P_definition": "P(x)=prod_(j=1)^q H_j(x)^(-ell_j), ell_j arbitrary real",
        "B_definition": "B=-P'/P=sum_j ell_j/(x*H_j(x)*prod_(i<j)(e+H_i(x)))",
        "A_definition": "A=-q'/q=a/x+B",
        "first_limit": "x*B(x)->0 for every finite real vector ell",
        "second_limit": "x*A(x)->a>0",
        "derivative_rate_limits": "B(x)=o(x^(-1)) and B'(x)=o(x^(-2))",
        "second_derivative_identity": "q''/q=A^2-A'=a*(a+1)/x^2+o(x^(-2))",
        "eventual_q_decreasing": True,
        "eventual_q_strictly_convex": True,
        "eventual_continuous_objective_strictly_convex": True,
        "large_time_continuous_global_minimizer_unique": True,
        "global_minimizer_argument": "on every fixed bounded interval the objective is Omega(t), while the tail optimum is o(t); choose the interval inside the eventually strictly convex tail",
        "integer_minimizer_uniqueness_claimed": False,
        "integer_rounding_changes_leading_asymptotic": False,
        "B_globally_positive_claimed": False,
        "B_globally_decreasing_claimed": False,
        "numerical_differentiation_or_root_finding_used": False,
    }

def component_envelope_asymptotic(amplitude, order, log_powers):
    c = positive_rational(amplitude, "amplitude")
    a = positive_rational(order, "order")
    powers = canonical_powers(log_powers)
    d = a + 1
    ell1 = powers[0] if powers else Fraction(0)
    return {"amplitude": str(c), "order": str(a), "log_powers": vector_text(powers), "depth": len(powers),
            "signed_log_derivative_certificate": signed_log_derivative_certificate(),
            "stationary_equation":
                "x^(a+1)*prod_(j=1)^q H_j(x)^ell_j=(1+t)*c*(a+sum_(j=1)^q ell_j/(H_j(x)*prod_(i<j)(e+H_i(x))))",
            "optimizer_log_asymptotics":
                "log x_*~log(t)/(a+1), H_1(x_*)~log(t)/(a+1), H_j(x_*)~log^[j](t) for j>=2",
            "optimizer_asymptotic":
                "x_*~(a*c)^(1/(a+1))*(a+1)^(ell_1/(a+1))*t^(1/(a+1))*prod_(j=1)^q log^[j](t)^(-ell_j/(a+1))",
            "envelope_asymptotic":
                "G_(c,a,ell)(t)~((a+1)/a)*(a*c)^(1/(a+1))*(a+1)^(ell_1/(a+1))*t^(1/(a+1))*prod_(j=1)^q log^[j](t)^(-ell_j/(a+1))",
            "time_exponent": str(1 / d), "log_tower_exponents": vector_text(tuple(-x / d for x in powers)),
            "constant_expression": "((a+1)/a)*(a*c)^(1/(a+1))*(a+1)^(ell_1/(a+1))",
            "amplitude_root_exponent": str(1 / d),
            "deeper_than_first_levels_contribute_multiplicative_constants": False,
            "discrete_integer_rounding_changes_asymptotic": False,
            "numeric_root_finding_used": False, "floating_point_used": False}



def dominant_root_terms(components):
    """Exact positive radical summands; no numerical root evaluation."""
    m, ell, _, dominant = signature_values(components)
    d = m + 1
    rows = []
    for name in dominant:
        c = components[name]["amplitude"]
        base = m * c
        rows.append({"component": name, "amplitude": str(c), "radicand": str(base),
                     "root_exponent": str(1 / d),
                     "expression": "(" + str(base) + ")^(1/(" + str(d) + "))"})
    return {"minimum_order": str(m), "minimum_log_powers": vector_text(ell), "d": str(d),
            "dominant_components": list(dominant), "terms": rows,
            "root_sum_expression": "U=" + "+".join(row["expression"] for row in rows),
            "definition": "U=sum_(alpha in D)(m*c_alpha)^(1/(m+1))",
            "nondominant_amplitudes_enter_root_sum": False,
            "radicals_numerically_evaluated": False, "floating_point_used": False}


def weighted_constant_certificate(components):
    """General radical-sum constant, with a rational power only in the equal-amplitude scope."""
    m, ell, multiplicity, dominant = signature_values(components)
    d = m + 1
    ell1 = ell[0] if ell else Fraction(0)
    roots = dominant_root_terms(components)
    amplitudes = [components[name]["amplitude"] for name in dominant]
    common = amplitudes[0] if len(set(amplitudes)) == 1 else None
    certificate = None
    if common is not None:
        time_exponent = 1 / d
        log_constant_exponent = ell1 / d
        power = (time_exponent.denominator * log_constant_exponent.denominator //
                 gcd(time_exponent.denominator, log_constant_exponent.denominator))
        first = power * time_exponent
        second = power * log_constant_exponent
        require(first.denominator == second.denominator == 1, "integral constant exponents")
        value = (multiplicity ** power * (d / m) ** power *
                 (m * common) ** first.numerator * d ** second.numerator)
        certificate = {
            "power": power, "value": str(value),
            "identity": "K^N=s^N*((m+1)/m)^N*(m*c)^(N/(m+1))*(m+1)^(N*ell_*1/(m+1))",
            "constant_expression": "K=s*((m+1)/m)*(m*c)^(1/(m+1))*(m+1)^(ell_*1/(m+1))",
            "minimum_order": str(m), "minimum_log_powers": vector_text(ell),
            "minimum_first_log_power": str(ell1), "s": multiplicity,
            "common_amplitude": str(common), "first_integral_exponent": str(first),
            "second_integral_exponent": str(second),
            "least_positive_power_with_separately_integral_exponents": True,
            "least_positive_rational_K_power_claimed": False,
            "power_scope": "equal positive amplitude on every dominant component; least positive N with N/(m+1) and N*ell_*1/(m+1) integral; not an absolute least rational-K-power claim",
            "deeper_log_denominators_enter_power": False, "floating_point_used": False}
    return {"minimum_order": str(m), "minimum_log_powers": vector_text(ell), "d": str(d),
            "dominant_multiplicity": multiplicity,
            "dominant_amplitudes": [str(value) for value in amplitudes],
            "dominant_common_amplitude": None if common is None else str(common),
            "equal_amplitude_dominant_group": common is not None,
            "root_sum": roots, "root_sum_expression": roots["root_sum_expression"],
            "constant_expression": "K=((m+1)/m)*(m+1)^(ell_*1/(m+1))*U",
            "expanded_constant_expression": "K=((m+1)/m)*(m+1)^(ell_*1/(m+1))*sum_(alpha in D)(m*c_alpha)^(1/(m+1))",
            "same_amplitude_constant_power_certificate": certificate,
            "general_certificate_representation": "exact finite sum of positive algebraic radicals",
            "general_nonuniform_power_certificate_status": "not derived from the equal-amplitude formula",
            "general_nonuniform_rational_power_nonexistence_claimed": False,
            "unit_amplitude_reduces_to_round108": all(value == 1 for value in amplitudes) and all(
                power >= 0 for row in components.values() for power in row["log_powers"]),
            "strict_positive_nonnegative_vector_reduces_to_round110": all(
                power >= 0 for row in components.values() for power in row["log_powers"]),
            "negative_first_power_uses_reciprocal_exact_factor": ell1 < 0,
            "numeric_root_finding_used": False, "floating_point_used": False}


def mixed_envelope_asymptotic(components):
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    constant = weighted_constant_certificate(components)
    ell1 = ell[0] if ell else Fraction(0)
    return {"expression": "F(t)~sum_(alpha in D)G_(c_alpha,m,ell_*)(t)",
            "expanded_expression":
                "K*t^(1/(m+1))*prod_(j=1)^(q_*) log^[j](t)^(-ell_*j/(m+1)); empty products equal one",
            "minimum_order": str(m), "minimum_log_powers": vector_text(ell),
            "minimum_first_log_power": str(ell1), "s": multiplicity,
            "time_exponent": str(1 / d),
            "log_tower_exponents": vector_text(tuple(-x / d for x in ell)),
            "constant_expression": constant["constant_expression"],
            "weighted_constant_certificate": constant,
            "F_over_sum_of_dominant_envelopes_limit": 1,
            "all_nondominant_components_are_little_o_of_each_dominant_envelope": True,
            "amplitudes_change_time_or_log_exponents": False}


def asymptotic_transfer(components):
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    mixed = mixed_envelope_asymptotic(components)
    return {"minimum_order": str(m), "minimum_log_powers": vector_text(ell), "d": str(d),
            "dominant_multiplicity": multiplicity, "mixed_envelope_asymptotic": mixed,
            "constant_expression": mixed["constant_expression"],
            "weighted_constant_certificate": mixed["weighted_constant_certificate"],
            "calibrated_modulus_expression":
                "Rtower=C^(m+1)*prod_(j=1)^(q_*) L_j(t)^(ell_*j)/(1+t), L_1=log(e+t), L_(j+1)=log(e+L_j)",
            "calibrated_modulus_depends_on_amplitudes": False,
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
        rho_text = kind = actual = "infinity"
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
              "weighted_constant_certificate": weighted_constant_certificate(components),
              "time_hypothesis": "t_n->infinity", "floating_point_used": False}
    if rho_value == 1:
        result["actual_ratio_limit"] = "K^(-1)"
        ell1 = ell[0] if ell else Fraction(0)
        if (m == 1 and ell1 == 1 and multiplicity == 1 and
                all(row["amplitude"] == 1 for row in components.values())):
            result["actual_ratio_limit"] = "1/(2*sqrt(2))"
            result["same_K_as_round108_critical_counterexample"] = True
            if len(ell) <= 2:
                result["matches_round108_critical_counterexample"] = True
    return result


def candidate_modulus(cost, time, delta, log_powers):
    """Amplitude-blind exact candidate; rational special cases use the frozen predecessor."""
    cost = nonnegative_rational(cost, "total cost")
    time = nonnegative_rational(time, "common time")
    delta = positive_rational(delta, "candidate cost exponent")
    lam = canonical_powers(log_powers, "candidate log powers")
    if cost == 0:
        return {"kind": "rational", "value": "0"}
    if len(lam) <= 2 and all(value >= 0 for value in lam):
        return previous.candidate_modulus(cost, time, delta, lam)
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
    if len(ell) <= 2 and all(value >= 0 for value in ell):
        return previous.recovery_modulus(cost, time, m, ell)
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
    """Two amplitude-independent families covering every noncalibrated real parameter choice."""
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
                "cost_sequence": "C_n=((1+n)/prod_(j=1)^(q_*) L_j(n)^(ell_*j))^(1/(m+1))",
                "cost_sequence_depends_on_amplitudes": False,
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
            "cost_sequence_depends_on_amplitudes": False,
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
    round108_old = (delta == d and len(lam) <= 2 and
                    lam == ell[:len(lam)] and len(ell) > 2 and all(value >= 0 for value in ell))
    return {"candidate_parameters": {"cost_exponent": str(delta), "log_powers": vector_text(lam)},
            "calibrated_parameters": {"cost_exponent": str(d), "log_powers": vector_text(ell)},
            "minimum_order": str(m), "minimum_log_powers": vector_text(ell),
            "dominant_multiplicity": multiplicity, "classification": classification,
            "first_different_log_level": level,
            "is_universal_zero_limit_certificate": calibrated,
            "uniqueness_rule":
                "S_(delta,lambda) is universal iff delta=m+1 and canonical zero-trimmed signed lambda=ell_*",
            "candidate_modulus_expression": "S=C^delta*prod_(j=1)^p L_j(t)^lambda_j/(1+t)",
            "calibrated_modulus_expression": "Rtower=C^(m+1)*prod_j L_j(t)^(ell_*j)/(1+t)",
            "calibrated_zero_limit_rule": "C_n/F(t_n)->0 iff Rtower,n->0",
            "explicit_separation_family": family,
            "round110_componentwise_embedding_exact": all(
                value >= 0 for row in components.values() for value in row["log_powers"]) and all(
                value >= 0 for value in lam),
            "round110_law_embedding_exact": all(value >= 0 for value in ell),
            "round108_componentwise_embedding_exact":
                all(row["amplitude"] == 1 for row in components.values()) and all(
                    value >= 0 for row in components.values() for value in row["log_powers"]) and all(
                    value >= 0 for value in lam),
            "round108_law_embedding_exact": all(value == 1 for value in
                (components[name]["amplitude"] for name in signature_values(components)[3])) and all(
                    value >= 0 for value in ell),
            "truncated_prefix_candidate_fails": prefix_truncated,
            "round108_best_candidate_fails_when_deeper_tail_positive": round108_old,
            "amplitudes_change_calibration_exponents": False,
            "multiplicity_changes_calibration_exponents": False,
            "deeper_log_power_changes_constant_power_denominator": False,
            "negative_candidate_powers_rejected": False,
            "uniqueness_scope": "only the declared finite-tower candidate family modulo trailing zeros",
            "finite_query_infers_sequence_limit": False,
            "classification_source": "proved global real-parameter theorem, not finite-point extrapolation",
            "solver_used": False, "floating_point_used": False}


def nonidentifiability_certificate():
    """Root-sum nonidentifiability in both the old positive and the new signed regimes."""
    pairs = []
    for tag, powers, shared_K, shared_square, shared_modulus in (
            ("positive_round109", (1,), "6*sqrt(2)", "72", "Rtower=C^2*L_1(t)/(1+t)"),
            ("signed_deep", (-1, 2, -3), "3*sqrt(2)", "18",
             "Rtower=C^2*L_1(t)^(-1)*L_2(t)^2*L_3(t)^(-3)/(1+t)")):
        split = _components((("amplitude_one", 1, 1, powers), ("amplitude_four", 4, 1, powers + (0,))))
        single = _components((("amplitude_nine", 9, 1, powers),))
        split_constant = weighted_constant_certificate(split)
        single_constant = weighted_constant_certificate(single)
        require(split_constant["same_amplitude_constant_power_certificate"] is None,
                tag + " split is genuinely nonuniform")
        require(single_constant["same_amplitude_constant_power_certificate"]["value"] == shared_square,
                tag + " single exact square")
        rows = []
        for name, components, decomposition, root_sum in (
                ("split_1_plus_4", split, ["1", "4"], "sqrt(1)+sqrt(4)=3"),
                ("single_9", single, ["9"], "sqrt(9)=3")):
            m, ell, _, _ = signature_values(components)
            rows.append({"name": name, "dominant_amplitudes": decomposition,
                         "minimum_order": str(m), "minimum_log_powers": vector_text(ell),
                         "root_sum_exact_value": root_sum, "K_expression": shared_K,
                         "K_squared": shared_square, "recovery_modulus": shared_modulus,
                         "weighted_constant_certificate": weighted_constant_certificate(components)})
        require(rows[0]["K_squared"] == rows[1]["K_squared"] and
                rows[0]["recovery_modulus"] == rows[1]["recovery_modulus"] and
                rows[0]["dominant_amplitudes"] != rows[1]["dominant_amplitudes"], tag + " nonidentifiability")
        pairs.append({"name": tag, "rows": rows, "shared_K_expression": shared_K,
                      "shared_K_squared": shared_square, "shared_recovery_modulus": shared_modulus})
    return {"pairs": pairs, "rows": pairs[0]["rows"], "signed_rows": pairs[1]["rows"],
            "shared_observations": ["K", "K^2", "Rtower", "delta", "canonical signed lambda"],
            "shared_K_expression": "6*sqrt(2)", "shared_K_squared": "72",
            "shared_recovery_modulus": "Rtower=C^2*L_1(t)/(1+t)",
            "signed_shared_K_expression": "3*sqrt(2)", "signed_shared_K_squared": "18",
            "signed_shared_recovery_modulus": pairs[1]["shared_recovery_modulus"],
            "component_count_recoverable": False, "individual_amplitudes_recoverable": False,
            "root_sum_recoverable_from_K": True,
            "sign_pattern_recoverable_from_K_and_modulus_when_vector_fixed": False,
            "identification_scope": "only the leading asymptotic constant K and the declared recovery modulus",
            "full_component_functions_claimed_indistinguishable": False,
            "other_observables_claimed_nonidentifying": False}

def analyze_target(query):
    components, time, cost, delta, lam = normalize_query(query)
    m, ell, _, _ = signature_values(components)
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "components": [{"component": name, "amplitude": str(row["amplitude"]),
                            "order": str(row["order"]), "log_powers": vector_text(row["log_powers"])}
                           for name, row in components.items()],
            "time": str(time), "total_cost": str(cost),
            "dominance_signature": dominance_signature(components),
            "component_envelope_asymptotics": [
                dict(component=name, **component_envelope_asymptotic(
                    row["amplitude"], row["order"], row["log_powers"]))
                for name, row in components.items()],
            "asymptotic_transfer": asymptotic_transfer(components),
            "candidate_modulus_value": candidate_modulus(cost, time, delta, lam),
            "calibrated_modulus_value": recovery_modulus(cost, time, m, ell),
            "calibration_certificate": calibration_certificate(components, delta, lam),
            "mathematical_parameter_scope":
                "every real c_alpha>0, a_alpha>0, every finite vector of arbitrary real log powers, delta>0, and every finite arbitrary real candidate vector",
            "machine_exact_parameter_scope":
                "positive rational amplitude/order, arbitrary signed rational log powers, positive rational delta, nonnegative rational cost/time; finite exact lists",
            "finite_query_infers_sequence_limit": False,
            "finite_stage_or_grid_limit_inference_used": False,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "solver_used": False,
            "independent_component_times_added": False,
            "zero_or_negative_algebraic_order_admitted": False,
            "negative_log_powers_admitted": True,
            "infinite_depth_components_added": False,
            "general_radical_sum_replaced_by_single_radical": False,
            "component_decomposition_inferred_from_constant_and_modulus": False,
            "old_17_regions_projection_tower_or_fibers_reproduced": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def _components(specification):
    query = make_query(components=specification)
    components, _, _, _, _ = normalize_query(query)
    return components






def signed_analytic_core_audit():
    certificate = signed_log_derivative_certificate()
    require(certificate["eventual_q_decreasing"] and certificate["eventual_q_strictly_convex"], "eventual shape")
    require(certificate["large_time_continuous_global_minimizer_unique"], "large-time uniqueness")
    require(not certificate["B_globally_positive_claimed"] and
            not certificate["B_globally_decreasing_claimed"], "no false global sign claim")
    samples = [
        ("negative_first", (("a", 1, 1, (-1, 2, -3)),)),
        ("negative_deep", (("a", 1, 1, (1, -2, 3)),)),
        ("mixed", (("a", 1, "1/2", ("-3/2", "5/2", "-7/3")),)),
        ("empty", (("a", 1, 1, ()),)),
    ]
    rows = []
    for name, specification in samples:
        components = _components(specification)
        row = component_envelope_asymptotic(1, specification[0][2], specification[0][3])
        require(row["signed_log_derivative_certificate"] == certificate, name)
        require("x^(a+1)" in row["stationary_equation"] and
                "H_1(x_*)~log(t)/(a+1)" in row["optimizer_log_asymptotics"], name + " formulas")
        rows.append({"name": name, "component_envelope": row})
    return {"proof_certificate": certificate, "rows": rows, "rows_sha256": _rows_digest(rows),
            "violation_count": 0, "finite_samples_replace_general_proof": False,
            "negative_log_growth_can_overcome_positive_algebraic_decay": False,
            "first_log_level_has_reciprocal_d_factor": True,
            "deeper_log_levels_have_extra_d_factor": False}


def signed_tower_dominance_asymptotic_and_transfer_audit():
    specifications = [
        ("negative_first_unit", (("a", 1, 1, (-1, 2, -3)),), 2, "2", ["a"]),
        ("negative_first_amplitude9", (("a", 9, 1, (-1, 2, -3, 0)),), 2, "18", ["a"]),
        ("negative_deep_only", (("a", 1, 1, (1, -2, 3)),), 2, "8", ["a"]),
        ("all_negative_fractional", (("a", 2, "1/2", ("-3/2", "-5/2", "-7/3")),), 3, "8", ["a"]),
        ("negative_first_cancels_constant_square", (("a", 1, 1, (-2, 4)),), 2, "1", ["a"]),
        ("signed_equal_amplitude_multiplicity",
         (("a", 2, 1, (-1, 1, 2)), ("b", 2, 1, (-1, 1, 2, 0)),
          ("c", 500, 1, (0, -100)), ("d", 700, 2, ())), 2, "16", ["a", "b"]),
        ("signed_nonuniform_root_sum",
         (("a", 1, 1, (-1, 2)), ("b", 4, 1, (-1, 2, 0)), ("c", 1000, 2, ())), None, None, ["a", "b"]),
        ("negative_first_level_dominance",
         (("a", 7, 1, (-2, 3, 9)), ("b", 11, 1, (-1, -99, -99)),
          ("c", 13, 1, (-2, 2))), 2, "13", ["c"]),
        ("signed_second_level_dominance",
         (("a", 3, 1, (0, 2, -5)), ("b", 5, 1, (0, 1, -99)),
          ("c", 7, 1, (1, 0))), 2, "20", ["b"]),
        ("signed_third_and_fourth_level_dominance",
         (("a", 2, 1, (1, 1, 3)), ("b", 3, 1, (1, 1, 2, 9)),
          ("c", 4, 1, (1, 1, 2, -4))), 2, "32", ["c"]),
        ("nonnegative_frozen_embedding",
         (("a", 2, 1, (1, 1, 2)), ("b", 2, 1, (1, 1, 2, 0))), 2, "64", ["a", "b"]),
    ]
    rows, transfer_rows, invariance_rows = [], [], []
    class_names, legacy_classes, levels = set(), set(), set()
    for name, specification, expected_power, expected_value, dominant in specifications:
        components = _components(specification)
        signature = dominance_signature(components)
        transfer = asymptotic_transfer(components)
        certificate = transfer["weighted_constant_certificate"]
        same = certificate["same_amplitude_constant_power_certificate"]
        require(signature["dominant_components"] == dominant, name + " dominant")
        require(len(certificate["root_sum"]["terms"]) == len(dominant), name + " root terms")
        if expected_power is None:
            require(same is None and not certificate["equal_amplitude_dominant_group"], name + " radical sum")
        else:
            require(same["power"] == expected_power and same["value"] == expected_value,
                    name + " exact signed constant power")
            require(Fraction(same["value"]) > 0, name + " positive power")
            if signature["minimum_log_powers"][0].startswith("-"):
                require(certificate["negative_first_power_uses_reciprocal_exact_factor"], name + " reciprocal")
        for component_row in signature["components"]:
            class_names.add(component_row["class"])
            legacy_classes.add(component_row["round108_compatible_class"])
            if component_row["first_different_log_level"] is not None:
                levels.add(component_row["first_different_log_level"])
        for endpoint in (0, 1, 2, "infinity"):
            transferred = transfer_limit(components, endpoint)
            expected_phase = ("zero" if endpoint == 0 else "infinity" if endpoint == "infinity"
                              else "finite_positive")
            require(transferred["actual_limit_phase"] == expected_phase, name + " phase")
            transfer_rows.append({"family": name, "transfer": transferred})
        scaled_spec = tuple((component, str(Fraction(amplitude) * 5), order, powers)
                            for component, amplitude, order, powers in specification)
        scaled = _components(scaled_spec)
        require(signature_values(scaled) == signature_values(components), name + " amplitude blindness")
        m, ell, _, _ = signature_values(components)
        original = calibration_certificate(components, m + 1, ell)
        scaled_certificate = calibration_certificate(scaled, m + 1, ell)
        for key in ("candidate_parameters", "calibrated_parameters", "classification",
                    "is_universal_zero_limit_certificate", "explicit_separation_family"):
            require(scaled_certificate[key] == original[key], name + " blind calibration")
        invariance_rows.append({"family": name, "scale_factor": "5", "unchanged": True})
        rows.append({"name": name, "dominance_signature": signature, "asymptotic_transfer": transfer})
    require(class_names == {"dominant", "larger_algebraic_order",
                            "same_order_lexicographically_larger_log_tower"}, "complete dominance classes")
    require(levels == {1, 2, 3, 4}, "four signed lexicographic difference levels")
    all_rows = rows + [{"name": "endpoint_transfers", "rows": transfer_rows},
                       {"name": "amplitude_invariance", "rows": invariance_rows}]
    return {"rows": all_rows, "rows_sha256": _rows_digest(all_rows),
            "constant_rows_sha256": _rows_digest(rows),
            "endpoint_transfer_rows_sha256": _rows_digest(transfer_rows),
            "amplitude_invariance_rows_sha256": _rows_digest(invariance_rows),
            "counts": {"mixed_family_count": len(rows),
                       "equal_amplitude_power_certificate_count": sum(row[2] is not None for row in specifications),
                       "negative_first_power_certificate_count": sum(
                           Fraction(next(p for p in row[1][0][3] if p != 0)) < 0
                           if any(p != 0 for p in row[1][0][3]) else False for row in specifications),
                       "nonuniform_radical_sum_count": sum(row[2] is None for row in specifications),
                       "endpoint_transfer_count": len(transfer_rows),
                       "amplitude_invariance_count": len(invariance_rows),
                       "general_dominance_class_count": len(class_names),
                       "round108_compatible_class_count": len(legacy_classes),
                       "observed_difference_level_count": len(levels)},
            "violation_count": 0,
            "signed_finite_tower_lexicographic_signature_is_complete": True,
            "negative_powers_do_not_change_the_lexicographic_rule": True,
            "deeper_levels_change_scale_but_not_K": True,
            "negative_first_power_gives_an_exact_reciprocal_factor": True,
            "limsup_transfer_covers_zero_finite_positive_and_infinity": True,
            "numeric_limits_or_roots_used": False,
            "finite_examples_replace_general_real_parameter_proof": False}


def signed_uniqueness_audit():
    base = (("a", 1, 1, (-1, 2, -1, 1)), ("b", 4, 1, (-1, 2, -1, 1, 0)),
            ("c", 9, 2, (0, 9)))
    fractional = (("a", "2/3", "1/2", ("-3/2", "1/4", "-5/6")), ("b", 7, 2, ()))
    specifications = [
        ("calibrated_signed", base, 2, (-1, 2, -1, 1), "calibrated", None),
        ("calibrated_signed_trailing_zero", base, 2, (-1, 2, -1, 1, 0, 0), "calibrated", None),
        ("lower_delta", base, "3/2", (-9, -9, -9), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_delta", base, 3, (), "upper_parameters_false_nonzero_certificate", "upper"),
        ("lower_negative_level1", base, 2, (-2, 99, 99), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_level1", base, 2, (0,), "upper_parameters_false_nonzero_certificate", "upper"),
        ("lower_level2", base, 2, (-1, 1, 99), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_level2", base, 2, (-1, 3), "upper_parameters_false_nonzero_certificate", "upper"),
        ("lower_negative_level3", base, 2, (-1, 2, -2, 99), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_level3", base, 2, (-1, 2, 0), "upper_parameters_false_nonzero_certificate", "upper"),
        ("lower_level4", base, 2, (-1, 2, -1, 0), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_level4", base, 2, (-1, 2, -1, 2), "upper_parameters_false_nonzero_certificate", "upper"),
        ("lower_missing_depth", base, 2, (-1, 2, -1), "lower_parameters_false_zero_certificate", "lower"),
        ("lower_negative_extra_depth", base, 2, (-1, 2, -1, 1, -5), "lower_parameters_false_zero_certificate", "lower"),
        ("upper_extra_depth", base, 2, (-1, 2, -1, 1, 1), "upper_parameters_false_nonzero_certificate", "upper"),
        ("fractional_signed_calibrated", fractional, "3/2", ("-3/2", "1/4", "-5/6"), "calibrated", None),
        ("fractional_signed_lower", fractional, "3/2", ("-3/2", "1/4", -1),
         "lower_parameters_false_zero_certificate", "lower"),
        ("nonnegative_embedding_calibrated", (("a", 5, 1, (1, 2)),), 2, (1, 2), "calibrated", None),
    ]
    rows, mechanisms = [], set()
    calibrated_count = lower_count = upper_count = 0
    for name, specification, delta, lam, expected_class, side in specifications:
        components = _components(specification)
        certificate = calibration_certificate(components, delta, lam)
        require(certificate["classification"] == expected_class, name + " class")
        require(certificate["is_universal_zero_limit_certificate"] == (side is None), name + " validity")
        require(not certificate["negative_candidate_powers_rejected"], name + " signed candidate")
        scaled = _components(tuple((component, str(Fraction(amplitude) * 7), order, powers)
                                   for component, amplitude, order, powers in specification))
        other = calibration_certificate(scaled, delta, lam)
        for key in ("candidate_parameters", "calibrated_parameters", "classification",
                    "first_different_log_level", "is_universal_zero_limit_certificate",
                    "explicit_separation_family"):
            require(other[key] == certificate[key], name + " amplitude blindness")
        family = certificate["explicit_separation_family"]
        if side is None:
            calibrated_count += 1
            require(family is None, name + " no counterexample")
        else:
            lower_count += side == "lower"
            upper_count += side == "upper"
            require(family["side"] == side and not family["cost_sequence_depends_on_amplitudes"], name)
            mechanisms.add(family["candidate_vanishing_mechanism" if side == "lower"
                                  else "calibrated_vanishing_mechanism"])
            if side == "lower":
                require(family["calibrated_modulus_exact"] == "Rtower,n=1" and
                        family["candidate_modulus_limit"] == "0" and not family["actual_recovery"], name)
            else:
                require(family["candidate_modulus_exact"] == "S_n=1" and
                        family["calibrated_modulus_limit"] == "0" and family["actual_recovery"], name)
        rows.append({"name": name, "certificate": certificate})
    require(len(mechanisms) == 6, "polynomial and five log-level mechanisms")
    components = _components(base)
    m, ell, _, _ = signature_values(components)
    d = m + 1
    vectors = [(), (-2,), (-1,), (0,), (-1, 0), (-1, 1), (-1, 2), (-1, 2, -2),
               (-1, 2, -1), (-1, 2, -1, 0), (-1, 2, -1, 1),
               (-1, 2, -1, 2), (-1, 2, -1, 1, -1), (-1, 2, -1, 1, 1)]
    coverage = 0
    for delta in map(Fraction, ("1/2", 1, "3/2", 2, 3)):
        for raw_lam in vectors:
            lam = canonical_powers(raw_lam)
            if delta == d and lam == ell:
                continue
            comparison = compare_vectors(lam, ell)
            lower = delta < d or (delta == d and comparison < 0)
            upper = delta > d or (delta == d and comparison > 0)
            require(lower != upper, "exhaustive disjoint signed split")
            certificate = calibration_certificate(components, delta, lam)
            expected = "lower_parameters_false_zero_certificate" if lower else "upper_parameters_false_nonzero_certificate"
            require(certificate["classification"] == expected, "grid agrees with proved signed partition")
            coverage += 1
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"parameter_certificate_count": len(rows), "calibrated_count": calibrated_count,
                       "lower_counterexample_count": lower_count, "upper_counterexample_count": upper_count,
                       "amplitude_blindness_check_count": len(rows),
                       "vanishing_mechanism_count": len(mechanisms),
                       "wrong_parameter_grid_coverage_check_count": coverage},
            "violation_count": 0,
            "all_real_wrong_signed_parameters_covered_by_two_symbolic_families": True,
            "lower_family_has_Rtower_exactly_one": True,
            "upper_family_has_candidate_exactly_one": True,
            "candidate_construction_uses_amplitudes": False,
            "negative_candidate_powers_rejected": False,
            "trailing_zero_candidates_are_same_certificate_not_distinct_parameters": True,
            "finite_grid_used_as_real_parameter_proof": False,
            "implicit_function_numerical_log_or_solver_used": False}


def round110_embedding_and_signed_nonidentifiability_audit():
    rows = []
    for order in (1, 2):
        for amplitude in (1, 4):
            for ell in (0, 1, "1/2"):
                for r in (0, 1):
                    for time in (0, 8):
                        for cost in (0, "2/3"):
                            specification = (("a", amplitude, order, (ell, r)),)
                            components = _components(specification)
                            m, powers, _, _ = signature_values(components)
                            delta, lam = m + 1, powers
                            candidate = candidate_modulus(cost, time, delta, lam)
                            recovery = recovery_modulus(cost, time, m, powers)
                            old_query = previous.make_query(
                                components=specification, time=time, cost=cost,
                                cost_exponent=str(delta), candidate_log_powers=(ell, r))
                            old_result = previous.analyze_target(old_query)
                            require(candidate == old_result["candidate_modulus_value"],
                                    "exact round110 candidate embedding")
                            require(recovery == old_result["calibrated_modulus_value"],
                                    "exact round110 recovery embedding")
                            certificate = calibration_certificate(components, delta, lam)
                            require(certificate["classification"] ==
                                    old_result["calibration_certificate"]["classification"] == "calibrated" and
                                    certificate["round110_componentwise_embedding_exact"] and
                                    certificate["round110_law_embedding_exact"], "round110 calibration embedding")
                            new_signature = dominance_signature(components)
                            old_signature = old_result["dominance_signature"]
                            for key in ("minimum_order", "minimum_log_powers", "dominant_multiplicity",
                                        "dominant_components", "dominant_tower_depth"):
                                require(new_signature[key] == old_signature[key], "round110 signature embedding")
                            constant = weighted_constant_certificate(components)
                            old_constant = old_result["asymptotic_transfer"]["weighted_constant_certificate"]
                            for key in ("root_sum_expression", "constant_expression",
                                        "same_amplitude_constant_power_certificate"):
                                require(constant[key] == old_constant[key], "round110 constant embedding")
                            new_component = component_envelope_asymptotic(amplitude, order, (ell, r))
                            old_component = old_result["component_envelope_asymptotics"][0]
                            for key in ("stationary_equation", "optimizer_log_asymptotics",
                                        "optimizer_asymptotic", "envelope_asymptotic"):
                                require(new_component[key] == old_component[key], "round110 component formula embedding")
                            rows.append({"order": str(m), "amplitude": str(Fraction(amplitude)),
                                         "log_powers": vector_text(powers), "time": str(Fraction(time)),
                                         "cost": str(Fraction(cost)), "candidate": candidate,
                                         "round110": old_result["candidate_modulus_value"],
                                         "constant_power": constant["same_amplitude_constant_power_certificate"]})
    transfers = []
    new_components = _components((("a", 4, 1, (1, 1)),))
    old_components, _, _, _, _ = previous.normalize_query(previous.make_query(
        components=(("a", 4, 1, (1, 1)),)))
    for endpoint in (0, 1, 2, "infinity"):
        new = transfer_limit(new_components, endpoint)
        old = previous.transfer_limit(old_components, endpoint)
        require(new["actual_ratio_limit"] == old["actual_ratio_limit"] and
                new["actual_limit_phase"] == old["actual_limit_phase"], "exact transfer embedding")
        transfers.append({"rho": str(endpoint), "actual_ratio_limit": new["actual_ratio_limit"],
                          "phase": new["actual_limit_phase"]})
    rejection_rows = []
    for label, module in (("round110", previous), ("round109", previous.previous)):
        try:
            module.normalize_query(module.make_query(components=(("a", 1, 1, (-1,)),)))
        except ValueError:
            rejected = True
        else:
            raise AssertionError(label + " silently accepted a negative log power")
        rejection_rows.append({"schema": label, "negative_log_power_rejected": rejected})
    for bad_order in (0, -1):
        try:
            normalize_query(make_query(components=(("a", 1, bad_order, (-1,)),)))
        except ValueError:
            pass
        else:
            raise AssertionError("round111 accepted a nonpositive algebraic order")
    nonidentifiability = nonidentifiability_certificate()
    require(nonidentifiability["shared_K_squared"] == "72" and
            nonidentifiability["signed_shared_K_squared"] == "18", "both nonidentifiability pairs")
    signed_modulus = recovery_modulus("5/4", "7/3", 1, (-1, 2))
    require(signed_modulus["kind"] == "exact_finite_log_tower_algebraic_expression" and
            signed_modulus["ell_*"] == ["-1", "2"], "negative recovery stays local")
    signed_candidate = candidate_modulus("5/4", "7/3", 2, (-1, 2))
    require(signed_candidate["kind"] == "exact_finite_log_tower_algebraic_expression" and
            signed_candidate["lambda"] == ["-1", "2"], "negative candidate stays local")
    all_rows = rows + [{"name": "transfer_embedding", "rows": transfers},
                       {"name": "old_schema_signed_rejections", "rows": rejection_rows},
                       {"name": "signed_local_moduli", "recovery": signed_modulus, "candidate": signed_candidate},
                       {"name": "nonidentifiability", "certificate": nonidentifiability}]
    return {"rows": all_rows, "rows_sha256": _rows_digest(all_rows),
            "exact_modulus_rows_sha256": _rows_digest(rows),
            "nonidentifiability_sha256": _rows_digest(nonidentifiability),
            "counts": {"exact_modulus_equality_count": len(rows),
                       "exact_constant_power_equality_count": len(rows),
                       "exact_signature_equality_count": len(rows),
                       "exact_component_formula_equality_count": len(rows),
                       "exact_transfer_embedding_count": len(transfers),
                       "old_schema_negative_power_rejection_count": len(rejection_rows),
                       "new_schema_nonpositive_order_rejection_count": 2,
                       "explicit_nonidentifiability_pair_count": 2,
                       "signed_local_modulus_check_count": 2},
            "violation_count": 0,
            "round110_strictly_positive_nonnegative_model_and_law_exactly_embedded": True,
            "round110_entire_external_schema_byte_identity_claimed": False,
            "round109_and_round110_negative_power_schemas_remain_unchanged_and_rejecting": True,
            "zero_order_or_negative_order_admitted": False,
            "positive_order_formula_substituted_at_zero_order": False,
            "signed_moduli_delegated_to_sign_restricted_old_functions": False,
            "nonidentifiability_extended_to_all_observables": False,
            "full_component_functions_claimed_identical": False,
            "round110_witness_rewritten": False}


def finite_target_semantics_audit():
    queries = [
        ("sample", sample_query()),
        ("negative_first", make_query(components=(("a", 3, 1, (-1, 2)),), cost_exponent=2,
                                      candidate_log_powers=(-1, 2))),
        ("negative_deep", make_query(components=(("a", "2/3", "1/3", (2, "-4/5", "-6/7", "8/9")),),
                                      cost_exponent="4/3", candidate_log_powers=(2, "-4/5", "-6/7", "8/9"))),
        ("signed_trailing_zero", make_query(components=(("a", 5, 1, (-1, -2, 0, 0)),), cost_exponent=2,
                                             candidate_log_powers=(-1, -2, 0))),
        ("negative_candidate_extra", make_query(components=(("a", 1, 1, (1, 2)),), cost_exponent=2,
                                                 candidate_log_powers=(1, 2, -1))),
        ("nonnegative_round110", make_query(components=(("a", 1, 1, (1, 2)), ("b", 4, 2, ())),
                                             cost_exponent=2, candidate_log_powers=(1, 2))),
        ("zero_cost_signed", make_query(cost=0)),
        ("rational_time_signed", make_query(time="7/3", cost="5/4")),
    ]
    rows = []
    semantic_checks = 0
    for name, query in queries:
        result = analyze_target(query)
        require(result["schema"] == OUTPUT_SCHEMA and result["claim_ids"] == CLAIM_IDS, name)
        require(len(result["components"]) == len(query["components"]), name + " component count")
        require(result["negative_log_powers_admitted"] and not result["zero_or_negative_algebraic_order_admitted"], name)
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
            "finite_target_audit_separately_named": True,
            "finite_query_is_a_symbolic_certificate_not_a_sequence": True,
            "trailing_zero_normalization_is_semantic_not_a_new_certificate": True,
            "arbitrary_real_text_or_float_accepted": False}


def failure_classification_audit():
    preserved = [
        "strictly positive algebraic orders and common-time finite mixtures remain the round109 backbone",
        "all strictly positive-order nonnegative-vector cases embed the frozen round110 law",
        "the dominant root sum, amplitude-blind recovery exponents and endpoint transfer remain exact",
        "the positive-order amplitudes 1 and 4 versus 9 nonidentifiability pair remains valid",
        "trailing zeros are canonicalized and finite queries never infer sequence limits",
        "all earlier witnesses and reports remain frozen",
    ]
    refined = [
        "every finite log-power and candidate vector now ranges over arbitrary real values mathematically",
        "xB(x)->0 and B=o(1/x), B'=o(1/x^2) replace any global sign claim about B",
        "q is eventually decreasing and strictly convex even when negative powers produce logarithmic growth",
        "the continuous large-time global minimizer is unique; integer minimizer uniqueness is not claimed",
        "lexicographic dominance is unchanged for signed vectors and the first difference controls the ratio",
        "a negative first power contributes an exact reciprocal factor in the canonical constant power",
        "negative candidate powers enter both explicit separation families without amplitude information",
        "the signed amplitudes 1 and 4 versus 9 example gives K^2=18 and the same signed recovery modulus",
    ]
    forbidden = [
        "claim B is globally positive or globally decreasing for arbitrary real powers",
        "claim negative log powers make q eventually increasing or destroy eventual strict convexity",
        "drop the reciprocal 1/(a+1) factor in H_1(x_*) or add it to deeper H_j(x_*)",
        "delegate a negative-power modulus to a sign-restricted predecessor",
        "admit zero or negative algebraic order, or substitute m=0 into the positive-order formula",
        "claim byte identity between the new external result schema and round110",
        "claim integer minimizer uniqueness at every time or pointwise ratio equality",
        "claim uniqueness or nonidentifiability against every conceivable observable",
        "infer a sequence limit from finite queries or a finite grid",
        "use numerical powers, numerical logarithms, implicit root finding or a solver as the general proof",
        "add independent component times, infinite-depth components, infinite mixtures or nonalgebraic tails silently",
        "rewrite round110 or any earlier witness, report, source or research record",
        "start round112 without a separate explicit authorization",
    ]
    rows = ([{"class": "preserved", "text": text} for text in preserved] +
            [{"class": "requires_signed_real_power_proof", "text": text} for text in refined] +
            [{"class": "forbidden", "text": text} for text in forbidden])
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "preserved": preserved,
            "requires_signed_real_power_proof": refined, "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved), "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)},
            "violation_count": 0, "round110_zero_limit_theorem_replaced": False,
            "old_round110_counterexample_relabeled_as_new": False}


def external_examples():
    examples = [
        ("signed_sample", sample_query()),
        ("negative_first_unit", make_query(components=(("a", 1, 1, (-1, 2, -3)),), cost_exponent=2,
                                            candidate_log_powers=(-1, 2, -3))),
        ("negative_deep_only", make_query(components=(("a", 7, 1, (1, -2, 3)),), cost_exponent=2,
                                           candidate_log_powers=(1, -2, 3))),
        ("all_negative", make_query(components=(("a", 4, 1, (-1, -2, -3)),), cost_exponent=2,
                                     candidate_log_powers=(-1, -2, -3))),
        ("signed_trailing_zero_same", make_query(components=(("a", 4, 1, (-1, -2, 0, 0)),), cost_exponent=2,
                                                  candidate_log_powers=(-1, -2, 0, 0, 0))),
        ("signed_equal_amplitude_multiplicity", make_query(
            components=(("a", 2, 1, (-1, 1, 2)), ("b", 2, 1, (-1, 1, 2, 0)), ("c", 9, 2, ())),
            cost_exponent=2, candidate_log_powers=(-1, 1, 2))),
        ("signed_nonidentifiability_split", make_query(
            components=(("a", 1, 1, (-1, 2, -3)), ("b", 4, 1, (-1, 2, -3))), cost_exponent=2,
            candidate_log_powers=(-1, 2, -3))),
        ("signed_nonidentifiability_single", make_query(
            components=(("a", 9, 1, (-1, 2, -3)),), cost_exponent=2, candidate_log_powers=(-1, 2, -3))),
        ("negative_extra_candidate", make_query(
            components=(("a", 2, 1, (-1, 2)),), cost_exponent=2, candidate_log_powers=(-1, 2, -1))),
        ("positive_extra_candidate", make_query(
            components=(("a", 2, 1, (-1, 2)),), cost_exponent=2, candidate_log_powers=(-1, 2, 1))),
        ("general_signed_rational_symbolic", make_query(
            components=(("a", "1/2", "1/2", (-3, "-5/2", "7/3")),), time="5/2", cost="7/4",
            cost_exponent="3/2", candidate_log_powers=(-3, "-5/2", "7/3"))),
        ("nonnegative_round110_embedding", make_query(
            components=(("a", 4, 1, (1, 2)),), cost_exponent=2, candidate_log_powers=(1, 2))),
    ]
    rows = []
    semantic_checks = 0
    for name, query in examples:
        output = analyze_target(query)
        certificate = output["calibration_certificate"]
        require(output["schema"] == OUTPUT_SCHEMA and output["claim_ids"] == CLAIM_IDS, name)
        require(output["dominance_signature"]["component_count"] == len(query["components"]), name)
        if name in ("negative_extra_candidate", "positive_extra_candidate"):
            expected = ("lower_parameters_false_zero_certificate" if name == "negative_extra_candidate"
                        else "upper_parameters_false_nonzero_certificate")
            require(certificate["classification"] == expected, name)
        else:
            require(certificate["classification"] == "calibrated", name)
        if name == "signed_nonidentifiability_single":
            require(output["asymptotic_transfer"]["weighted_constant_certificate"]
                    ["same_amplitude_constant_power_certificate"]["value"] == "18", name)
        if name == "signed_nonidentifiability_split":
            require(output["asymptotic_transfer"]["weighted_constant_certificate"]
                    ["same_amplitude_constant_power_certificate"] is None, name)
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
    add("component_missing_amplitude", ("components", 0, "amplitude"), delete=True)
    add("component_missing_log_powers", ("components", 0, "log_powers"), delete=True)
    add("empty_component_name", ("components", 0, "component"), "")
    add("nonstring_component_name", ("components", 0, "component"), 1)
    add("duplicate_component", ("components", 1, "component"), "negative_first")
    for field in ("amplitude", "order"):
        for name, value in [("zero", 0), ("negative", "-1"), ("float", 0.5),
                            ("boolean", True), ("sqrt", "sqrt(2)"), ("pi", "pi"),
                            ("null", None), ("fraction_object", Fraction(1, 2))]:
            add(field + "_" + name, ("components", 0, field), value)
    for name, value in [("log_powers_object", {}), ("log_powers_tuple", (1, 1)),
                        ("log_powers_string", "1,1"), ("log_powers_null", None)]:
        add(name, ("components", 0, "log_powers"), value)
    bad_powers = [("float_log_power", 0.5), ("boolean_log_power", False),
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
        ("duplicate_json_key", b'{"schema":"typeb.branch01.signed-log-tower-recovery-query.v1","schema":"x"}'),
        ("json_float", b'{"schema":"typeb.branch01.signed-log-tower-recovery-query.v1","x":0.5}'),
        ("json_nan", b'{"schema":"typeb.branch01.signed-log-tower-recovery-query.v1","x":NaN}'),
        ("json_infinity", b'{"schema":"typeb.branch01.signed-log-tower-recovery-query.v1","x":Infinity}'),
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
    accepted_signed = []
    for value in (-1, "-2/3", 0, "5/7"):
        query = copy.deepcopy(sample_query())
        query["components"][0]["log_powers"][0] = value
        query["candidate_modulus"]["log_powers"][0] = value
        try:
            analyze_target(query)
        except ValueError as exc:
            raise AssertionError("valid signed rational rejected") from exc
        accepted_signed.append(str(Fraction(value)))
    require(len({row["name"] for row in rows}) == len(rows), "unique invalid case names")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "invalid_case_count": len(rows), "all_invalid_cases_rejected": True,
            "accepted_signed_examples": accepted_signed, "signed_rational_powers_accepted": True,
            "amplitude_domain_strictly_checked": True, "strictly_positive_order_checked": True,
            "candidate_exponent_domain_strictly_checked": True,
            "arbitrary_depth_vector_entries_strictly_checked": True,
            "external_fraction_objects_rejected": True, "violation_count": 0}


def build_audit():
    analytic = signed_analytic_core_audit()
    dominance = signed_tower_dominance_asymptotic_and_transfer_audit()
    uniqueness = signed_uniqueness_audit()
    embedding = round110_embedding_and_signed_nonidentifiability_audit()
    finite = finite_target_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    previous_path = ROOT / "见证/运输/branch01-critical-log-tower-recovery.json"
    require(sha256(previous_path.read_bytes()) == PREVIOUS_WITNESS_SHA256, "round110 witness identity")
    sections = (analytic, dominance, uniqueness, embedding, finite, failures, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    return {"schema": AUDIT_SCHEMA, "branch": "01", "round": 111, "date": "2026-12-16",
            "claim_ids": CLAIM_IDS,
            "direct_predecessor": {"round": 110, "witness_path": path_label(previous_path),
                                   "witness_sha256": PREVIOUS_WITNESS_SHA256,
                                   "claims_recorded_as_direct_predecessor": ["B01-T260", "B01-T261"]},
            "construction": {
                "tail_family": "q_(c,a,ell,k)=c*(k+1)^(-a)*prod_(j=1)^q H_j(k+1)^(-ell_j), c>0,a>0,q finite,ell_j real",
                "log_tower": "H_1(x)=log(e*x), H_(j+1)=log(e+H_j(x)); safe L_j uses the same recurrence with t",
                "reads_saved_round111_target": False, "solver_used": False,
                "numeric_root_finding_used": False, "floating_point_used": False,
                "independent_time_assumption_added": False, "infinite_depth_assumption_added": False,
                "zero_or_negative_algebraic_order_admitted": False,
                "main_uses_round110_only_for_nonnegative_vector_frozen_embedding_and_exact_special_values": True,
                "signed_dominance_asymptotic_recovery_and_nonidentifiability_constructed_locally": True,
                "signed_moduli_never_delegated_to_nonnegative_predecessors": True,
                "independent_endpoint_imports_no_typeb_package": True,
                "independent_endpoint_loads_only_round110_independent_for_nonnegative_embedding": True,
                "signed_analytic_core_audit_separately_named": True,
                "signed_tower_dominance_asymptotic_and_transfer_audit_separately_named": True,
                "signed_uniqueness_audit_separately_named": True,
                "round110_embedding_and_signed_nonidentifiability_audit_separately_named": True,
                "finite_target_semantics_audit_separately_named": True,
                "failure_classification_audit_separately_named": True,
                "external_examples_and_invalid_input_audit_separately_named": True,
                "arbitrary_real_text_parsed_as_exact": False,
                "finite_samples_used_as_general_real_parameter_proof": False},
            "definitions": {
                "tail_model": "q_(c,a,ell,k)=c*(k+1)^(-a)*prod H_j(k+1)^(-ell_j), c>0,a>0,ell_j real, one common time",
                "eventual_shape": "xB->0, xA->a>0 and q''/q=a(a+1)/x^2+o(x^-2); q is eventually decreasing and strictly convex",
                "unique_optimizer": "for all large t the continuous global minimizer is unique and lies in the eventually strictly convex tail",
                "canonical_vectors": "remove trailing zeros; compare arbitrary signed finite vectors after zero extension",
                "signature": "m=min a>0; ell_* is lexicographically least zero-extended signed vector among a=m; D is its dominant set; d=m+1",
                "root_sum": "U=sum_(alpha in D)(m*c_alpha)^(1/d), with exact positive algebraic radical terms",
                "full_constant": "K=(d/m)*d^(ell_*1/d)*U for every real ell_*1, including negative values",
                "mixed_asymptotic": "F~K*t^(1/d)*prod_(j=1)^(q_*) log^[j](t)^(-ell_*j/d)",
                "equal_amplitude_constant_power": "if every dominant c_alpha=c, canonical least N makes N/d and N*ell_*1/d separately integral; K^N=s^N*(d/m)^N*(m*c)^(N/d)*d^(N*ell_*1/d), with reciprocal factors when the last exponent is negative",
                "calibrated_modulus": "Rtower=C^(m+1)*prod_(j=1)^(q_*) L_j(t)^(ell_*j)/(1+t), L_j>=1, arbitrary real ell_*j",
                "candidate_modulus": "S_(delta,lambda)=C^delta*prod_(j=1)^p L_j(t)^lambda_j/(1+t), delta>0 and arbitrary real lambda_j",
                "limsup_transfer": "if t_n->infinity, limsup C_n/F(t_n)=K^(-1)*(limsup Rtower,n)^(1/(m+1))",
                "arbitrary_sequence_phase": "phase(limsup actual ratio)=phase(limsup Rtower) without a time hypothesis",
                "lower_counterexample": "t_n=n,C_n=((1+n)/prod_j L_j(n)^(ell_*j))^(1/(m+1)); Rtower=1",
                "upper_counterexample": "t_n=n,C_n=((1+n)/prod_j L_j(n)^lambda_j)^(1/delta); S=1",
                "uniqueness": "universal zero-limit candidate iff delta=m+1 and canonical signed lambda=ell_*",
                "round110_embedding": "strictly positive-order nonnegative-vector queries exactly recover round110 semantic fields and exact special values",
                "nonidentifiability": "m=1: amplitudes 1 and 4 versus 9 give U=3; ell_*1=1 gives K^2=72, while signed vector (-1,2,-3) gives K^2=18 and the same signed Rtower",
                "identification_scope": "K and Rtower determine U but not component count or amplitudes; no claim about other observables",
                "scope": "strictly positive algebraic orders, finite signed log towers and finite mixtures only"},
            "signed_analytic_core_audit": analytic,
            "signed_tower_dominance_asymptotic_and_transfer_audit": dominance,
            "signed_uniqueness_audit": uniqueness,
            "round110_embedding_and_signed_nonidentifiability_audit": embedding,
            "finite_target_semantics_audit": finite,
            "failure_classification_audit": failures,
            "external_examples": external, "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_signed_real_power_proof": failures["requires_signed_real_power_proof"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "boundaries": {
                "all_real_parameters_covered_by_theorem": True,
                "arbitrary_real_log_powers_covered": True,
                "arbitrary_real_candidate_log_powers_covered": True,
                "machine_parameters_restricted_to_exact_rational_syntax": True,
                "strictly_positive_algebraic_order_only": True,
                "zero_order_covered": False, "negative_order_covered": False,
                "eventual_monotonicity_and_strict_convexity_proved": True,
                "large_time_unique_continuous_global_minimizer_proved": True,
                "integer_minimizer_uniqueness_claimed": False,
                "arbitrary_finite_depth_components_covered": True,
                "finite_mixture_signed_lexicographic_tower_dominance_proved": True,
                "weighted_dominant_root_sum_proved": True,
                "negative_first_power_exact_reciprocal_constant_certificate_proved": True,
                "amplitude_blind_recovery_exponents_proved": True,
                "time_to_infinity_limsup_constant_transfer_proved": True,
                "arbitrary_sequence_three_phase_equivalence_proved": True,
                "signed_finite_tower_candidate_unique_calibration_proved": True,
                "two_explicit_counterexample_families_cover_every_wrong_signed_parameter_pair": True,
                "round110_strictly_positive_nonnegative_model_and_law_exactly_embedded": True,
                "round109_and_round110_signed_schema_acceptance_claimed": False,
                "component_decomposition_nonidentifiable_from_constant_and_modulus_proved": True,
                "nonidentifiability_claimed_for_every_observable": False,
                "constant_transfer_claimed_for_bounded_time": False,
                "pointwise_actual_ratio_and_modulus_equality_claimed": False,
                "arbitrary_nonalgebraic_tails_covered": False,
                "infinite_depth_components_covered": False,
                "infinite_component_families_covered": False,
                "independent_component_times_covered": False,
                "finite_grid_used_as_general_proof": False,
                "numeric_root_finding_or_solver_used": False,
                "round066_formal_objects_created": False,
                "round110_formal_objects_created": True, "round111_formal_objects_created": False,
                "round112_formal_objects_created": False},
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
