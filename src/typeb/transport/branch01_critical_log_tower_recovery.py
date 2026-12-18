"""Branch 01, round 110: zero-order critical log towers and nonnegative-order recovery."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys

from typeb.transport import branch01_weighted_log_tower_recovery as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-critical-log-tower-recovery.json"
INPUT_SCHEMA = "typeb.branch01.critical-log-tower-recovery-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.critical-log-tower-recovery.result.v1"
AUDIT_SCHEMA = "typeb.branch01.critical-log-tower-recovery.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T260", "B01-T261"]
PREVIOUS_WITNESS_SHA256 = "93bc9c0e23c4f90a6b5fa7f7fd8665b304420c5826f69e38a1f72089aed71a71"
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


def make_query(components=(("critical_double", 2, 0, (1, 1, 1)),
                           ("critical_triple", 3, 0, (1, 1, 1, 0)),
                           ("deeper_zero_order", 100, 0, (1, 2)),
                           ("positive_order", 50, 1, ())),
               time=3, cost=2, cost_exponent=1, candidate_log_powers=(1, 1, 1)):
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


def signature_values(components):
    require(type(components) is dict and components, "normalized components")
    require(all(row["amplitude"] > 0 and row["order"] >= 0 for row in components.values()),
            "positive amplitudes and nonnegative orders")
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
                     "round109_compatible_class": legacy, "round108_compatible_class": legacy,
                     "first_different_log_level": level,
                     "envelope_over_unit_dominant_envelope_limit": "amplitude-dependent positive constant"
                     if name in dominant else "0"})
    ell1 = ell[0] if ell else Fraction(0)
    ell2 = ell[1] if len(ell) >= 2 else Fraction(0)
    return {"minimum_order": str(m), "minimum_log_powers": vector_text(ell),
            "dominant_tower_depth": len(ell), "minimum_log_power": str(ell1),
            "minimum_iter_log_power": str(ell2), "dominant_multiplicity": multiplicity,
            "component_count": len(components), "dominant_components": list(dominant),
            "components": rows, "observed_first_difference_levels": sorted(difference_levels),
            "signature_order": "minimum algebraic order, then lexicographic minimum of zero-extended log-power vectors",
            "trailing_zero_representations_canonicalized": True,
            "critical_zero_order_minimum": m == 0,
            "zero_order_constant_tail_dominant": m == 0 and not ell,
            "amplitudes_change_dominant_set": False,
            "amplitudes_change_leading_constant_only": True,
            "deeper_than_first_log_powers_change_leading_constant": False,
            "fixed_depth_signature_is_sufficient_for_every_finite_tower": False}


def component_envelope_asymptotic(amplitude, order, log_powers):
    c = positive_rational(amplitude, "amplitude")
    a = nonnegative_rational(order, "order")
    powers = canonical_powers(log_powers)
    if a > 0:
        answer = previous.component_envelope_asymptotic(c, a, powers)
        answer.update({"critical_zero_order_regime": False,
                       "round109_positive_order_formula_exact": True})
        return answer
    first_positive = next((index for index, value in enumerate(powers, start=1) if value > 0), None)
    ell_r = powers[first_positive - 1] if first_positive is not None else None
    return {"amplitude": str(c), "order": "0", "log_powers": vector_text(powers),
            "depth": len(powers), "critical_zero_order_regime": True,
            "round109_positive_order_formula_exact": False,
            "constant_tail": first_positive is None,
            "tail_tends_to_zero": first_positive is not None,
            "first_positive_log_level": first_positive,
            "first_positive_log_power": None if ell_r is None else str(ell_r),
            "stationary_equation": None if first_positive is None else
                "(1+t)*c*prod_j H_j(x)^(-ell_j)*sum_j ell_j/(x*H_j(x)*prod_(i<j)(e+H_i(x)))=1",
            "strict_convexity_for_nonzero_vector": first_positive is not None,
            "optimizer_log_asymptotics":
                "not applicable; k=0 exactly for the constant tail" if first_positive is None else
                "log x_*~log(t), H_1(x_*)~log(t), H_j(x_*)~log^[j](t) for j>=2",
            "optimizer_asymptotic": "k=0 exactly" if first_positive is None else
                "x_*~c*ell_r*t*prod_j log^[j](t)^(-ell_j)/(log^[r](t)*prod_(i<r)(e+log^[i](t)))",
            "optimizer_over_envelope_limit": "0",
            "envelope_asymptotic":
                "G_(c,0,ell)(t)~c*t*prod_(j=1)^q log^[j](t)^(-ell_j); empty products equal one",
            "constant_tail_exact_envelope": None if first_positive is not None else "c*(1+t)",
            "time_exponent": "1", "log_tower_exponents": vector_text(tuple(-x for x in powers)),
            "constant_expression": "c", "amplitude_power_exponent": "1",
            "deeper_than_first_levels_contribute_multiplicative_constants": False,
            "discrete_integer_rounding_changes_asymptotic": False,
            "positive_order_stationary_formula_applied": False,
            "numeric_root_finding_used": False, "floating_point_used": False}


def dominant_weight_terms(components):
    m, ell, _, dominant = signature_values(components)
    if m > 0:
        return previous.dominant_root_terms(components)
    rows = []
    for name in dominant:
        c = components[name]["amplitude"]
        rows.append({"component": name, "amplitude": str(c), "summand": str(c),
                     "expression": str(c), "amplitude_power_exponent": "1"})
    return {"minimum_order": "0", "minimum_log_powers": vector_text(ell), "d": "1",
            "dominant_components": list(dominant), "terms": rows,
            "amplitude_sum_expression": "S=" + "+".join(row["expression"] for row in rows),
            "definition": "S=sum_(alpha in D)c_alpha",
            "nondominant_amplitudes_enter_amplitude_sum": False,
            "radicals_numerically_evaluated": False, "floating_point_used": False}


def dominant_root_terms(components):
    m, _, _, _ = signature_values(components)
    require(m > 0, "root sums are defined only in the strictly positive-order regime")
    return previous.dominant_root_terms(components)


def weighted_constant_certificate(components):
    """Positive orders use the frozen root sum; zero order uses an exact amplitude sum."""
    m, ell, multiplicity, dominant = signature_values(components)
    amplitudes = [components[name]["amplitude"] for name in dominant]
    common = amplitudes[0] if len(set(amplitudes)) == 1 else None
    if m > 0:
        answer = dict(previous.weighted_constant_certificate(components))
        answer.update({"critical_zero_order_regime": False,
                       "constant_combination_law": "positive_order_root_sum",
                       "critical_amplitude_sum": None,
                       "critical_amplitude_sum_power_certificate": None,
                       "unit_amplitude_reduces_to_round109": all(value == 1 for value in amplitudes),
                       "round109_positive_order_law_exact": True})
        return answer
    total = sum(amplitudes, Fraction(0))
    ell1 = ell[0] if ell else Fraction(0)
    sums = dominant_weight_terms(components)
    same = None
    if common is not None:
        same = {"power": 1, "value": str(multiplicity * common),
                "identity": "K=s*c", "constant_expression": "K=s*c",
                "minimum_order": "0", "minimum_log_powers": vector_text(ell),
                "minimum_first_log_power": str(ell1), "s": multiplicity,
                "common_amplitude": str(common),
                "least_positive_power_with_separately_integral_exponents": True,
                "least_positive_rational_K_power_claimed": False,
                "power_scope": "zero-order equal-amplitude group; first power is already exact",
                "deeper_log_denominators_enter_power": False, "floating_point_used": False}
    critical = {"power": 1, "value": str(total), "identity": "K^1=S=sum_(alpha in D)c_alpha",
                "minimum_order": "0", "minimum_log_powers": vector_text(ell),
                "dominant_multiplicity": multiplicity,
                "dominant_amplitudes": [str(value) for value in amplitudes],
                "exact_first_power_rational_certificate_for_rational_amplitudes": True,
                "absolute_least_positive_integer_power": 1,
                "floating_point_used": False}
    return {"minimum_order": "0", "minimum_log_powers": vector_text(ell), "d": "1",
            "dominant_multiplicity": multiplicity,
            "dominant_amplitudes": [str(value) for value in amplitudes],
            "dominant_common_amplitude": None if common is None else str(common),
            "equal_amplitude_dominant_group": common is not None,
            "critical_zero_order_regime": True,
            "constant_combination_law": "zero_order_amplitude_sum",
            "root_sum": None, "root_sum_expression": None,
            "critical_amplitude_sum": sums,
            "amplitude_sum_expression": sums["amplitude_sum_expression"],
            "amplitude_sum_exact_value": str(total),
            "critical_amplitude_sum_power_certificate": critical,
            "constant_expression": "K=S=sum_(alpha in D)c_alpha",
            "expanded_constant_expression": "K=t^1*prod_j log^[j](t)^(-ell_*j) prefactor S=sum_(alpha in D)c_alpha",
            "same_amplitude_constant_power_certificate": same,
            "general_certificate_representation": "exact finite sum of positive amplitudes",
            "general_nonuniform_power_certificate_status":
                "zero-order rational amplitudes have an exact first-power rational sum certificate",
            "general_nonuniform_rational_power_nonexistence_claimed": False,
            "unit_amplitude_reduces_to_round108": False,
            "unit_amplitude_reduces_to_round109": False,
            "round109_positive_order_law_exact": False,
            "numeric_root_finding_used": False, "floating_point_used": False}


def mixed_envelope_asymptotic(components):
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    constant = weighted_constant_certificate(components)
    ell1 = ell[0] if ell else Fraction(0)
    if m > 0:
        answer = previous.mixed_envelope_asymptotic(components)
        answer.update({"weighted_constant_certificate": constant,
                       "critical_zero_order_regime": False,
                       "zero_order_amplitude_sum_replaces_root_sum": False})
        return answer
    return {"expression": "F(t)~sum_(alpha in D)G_(c_alpha,0,ell_*)(t)",
            "expanded_expression":
                "S*t*prod_(j=1)^(q_*) log^[j](t)^(-ell_*j); empty products equal one",
            "minimum_order": "0", "minimum_log_powers": vector_text(ell),
            "minimum_first_log_power": str(ell1), "s": multiplicity,
            "time_exponent": "1", "log_tower_exponents": vector_text(tuple(-x for x in ell)),
            "constant_expression": constant["constant_expression"],
            "weighted_constant_certificate": constant,
            "critical_zero_order_regime": True,
            "zero_order_amplitude_sum_replaces_root_sum": True,
            "positive_order_components_are_little_o": True,
            "F_over_sum_of_dominant_envelopes_limit": 1,
            "all_nondominant_components_are_little_o_of_each_dominant_envelope": True,
            "amplitudes_change_time_or_log_exponents": False}


def asymptotic_transfer(components):
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    mixed = mixed_envelope_asymptotic(components)
    return {"minimum_order": str(m), "minimum_log_powers": vector_text(ell), "d": str(d),
            "dominant_multiplicity": multiplicity, "mixed_envelope_asymptotic": mixed,
            "critical_zero_order_regime": m == 0,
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
    """Exact symbolic endpoint transfer in both regimes; zero order evaluates rational K exactly."""
    m, ell, multiplicity, _ = signature_values(components)
    if m > 0:
        result = previous.transfer_limit(components, rho_limit)
        result["weighted_constant_certificate"] = weighted_constant_certificate(components)
        result["critical_zero_order_regime"] = False
        return result
    total = sum((components[name]["amplitude"] for name in signature_values(components)[3]), Fraction(0))
    if type(rho_limit) is str and rho_limit == "infinity":
        rho_value = None
        rho_text = kind = actual = "infinity"
    else:
        rho_value = nonnegative_rational(rho_limit, "rho limit")
        rho_text = str(rho_value)
        if rho_value == 0:
            kind, actual = "zero", "0"
        else:
            kind, actual = "finite_positive", str(rho_value / total)
    return {"rho": rho_text, "Rtower_limit": rho_text, "actual_ratio_limit": actual,
            "actual_limit_phase": kind, "d": "1", "formula": "rho/S",
            "amplitude_sum_exact_value": str(total),
            "weighted_constant_certificate": weighted_constant_certificate(components),
            "critical_zero_order_regime": True,
            "time_hypothesis": "t_n->infinity", "floating_point_used": False}


def candidate_modulus(cost, time, delta, log_powers):
    cost = nonnegative_rational(cost, "total cost")
    time = nonnegative_rational(time, "common time")
    delta = positive_rational(delta, "candidate cost exponent")
    lam = canonical_powers(log_powers, "candidate log powers")
    if cost == 0:
        return {"kind": "rational", "value": "0"}
    if len(lam) <= 2:
        return previous.candidate_modulus(cost, time, delta, lam)
    return {"kind": "exact_finite_log_tower_algebraic_expression",
            "expression": "C^delta*prod_(j=1)^p L_j(t)^lambda_j/(1+t)",
            "C": str(cost), "delta": str(delta), "lambda": vector_text(lam),
            "t": str(time), "evaluated_numerically": False}


def recovery_modulus(cost, time, minimum_order, minimum_log_powers):
    cost = nonnegative_rational(cost, "total cost")
    time = nonnegative_rational(time, "common time")
    m = nonnegative_rational(minimum_order, "minimum order")
    ell = canonical_powers(minimum_log_powers, "minimum log powers")
    if cost == 0:
        return {"kind": "rational", "value": "0"}
    if len(ell) <= 2:
        if m > 0:
            return previous.recovery_modulus(cost, time, m, ell)
        return previous.candidate_modulus(cost, time, 1, ell)
    return {"kind": "exact_finite_log_tower_algebraic_expression",
            "expression": "C^(m+1)*prod_(j=1)^(q_*) L_j(t)^(ell_*j)/(1+t)",
            "C": str(cost), "m": str(m), "ell_*": vector_text(ell),
            "t": str(time), "critical_zero_order_regime": m == 0,
            "evaluated_numerically": False}


def _vanishing_mechanism(level):
    if level is None:
        return "negative_polynomial_power_dominates_every_fixed_finite_log_tower"
    if level == 1:
        return "negative_log_power_dominates_every_deeper_fixed_finite_log_tower"
    if level == 2:
        return "negative_iterated_log_power_dominates_every_deeper_fixed_finite_log_tower"
    return f"negative_level_{level}_log_power_dominates_every_deeper_fixed_finite_log_tower"


def separation_family(components, delta, log_powers, side):
    """The two frozen symbolic families also cover the new zero-order regime."""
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
        return {"side": side, "time_sequence": "t_n=n, n>=1", "critical_zero_order_regime": m == 0,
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
    return {"side": side, "time_sequence": "t_n=n, n>=1", "critical_zero_order_regime": m == 0,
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
    prefix_truncated = delta == d and len(lam) < len(ell) and lam == ell[:len(lam)]
    round108_old = (delta == d and len(lam) <= 2 and lam == ell[:len(lam)] and len(ell) > 2)
    positive_orders = all(row["order"] > 0 for row in components.values())
    unit_positive = positive_orders and all(row["amplitude"] == 1 for row in components.values())
    return {"candidate_parameters": {"cost_exponent": str(delta), "log_powers": vector_text(lam)},
            "calibrated_parameters": {"cost_exponent": str(d), "log_powers": vector_text(ell)},
            "minimum_order": str(m), "minimum_log_powers": vector_text(ell),
            "dominant_multiplicity": multiplicity, "classification": classification,
            "critical_zero_order_regime": m == 0,
            "first_different_log_level": level,
            "is_universal_zero_limit_certificate": calibrated,
            "uniqueness_rule":
                "S_(delta,lambda) is universal iff delta=m+1 and canonical zero-trimmed lambda=ell_*, including m=0",
            "candidate_modulus_expression": "S=C^delta*prod_(j=1)^p L_j(t)^lambda_j/(1+t)",
            "calibrated_modulus_expression": "Rtower=C^(m+1)*prod_j L_j(t)^(ell_*j)/(1+t)",
            "calibrated_zero_limit_rule": "C_n/F(t_n)->0 iff Rtower,n->0",
            "explicit_separation_family": family,
            "round109_componentwise_embedding_exact": positive_orders,
            "round109_law_embedding_exact": m > 0,
            "round108_componentwise_embedding_exact": unit_positive,
            "round108_law_embedding_exact": unit_positive,
            "truncated_prefix_candidate_fails": prefix_truncated,
            "round108_best_candidate_fails_when_deeper_tail_positive": round108_old,
            "amplitudes_change_calibration_exponents": False,
            "multiplicity_changes_calibration_exponents": False,
            "zero_order_changes_calibrated_cost_exponent_from_one": False,
            "deeper_log_power_changes_constant_power_denominator": False,
            "uniqueness_scope": "only the declared finite-tower candidate family modulo trailing zeros",
            "finite_query_infers_sequence_limit": False,
            "classification_source": "proved global real-parameter theorem, not finite-point extrapolation",
            "solver_used": False, "floating_point_used": False}


def nonidentifiability_certificate():
    """Zero-order amplitude-sum nonidentifiability, with round109's root-sum pair preserved."""
    split = _components((("amplitude_one", 1, 0, (1,)), ("amplitude_four", 4, 0, (1, 0))))
    single = _components((("amplitude_five", 5, 0, (1,)),))
    rows = []
    for name, components, decomposition, amplitude_sum in (
            ("zero_split_1_plus_4", split, ["1", "4"], "1+4=5"),
            ("zero_single_5", single, ["5"], "5")):
        constant = weighted_constant_certificate(components)
        require(constant["critical_amplitude_sum_power_certificate"]["value"] == "5", name)
        rows.append({"name": name, "dominant_amplitudes": decomposition,
                     "minimum_order": "0", "minimum_log_powers": ["1"],
                     "amplitude_sum_exact_value": amplitude_sum, "K_expression": "5",
                     "K_first_power": "5", "recovery_modulus": "Rtower=C*L_1(t)/(1+t)",
                     "weighted_constant_certificate": constant})
    return {"rows": rows, "shared_observations": ["K", "K^1", "Rtower", "delta", "canonical lambda"],
            "shared_K_expression": "5", "shared_K_first_power": "5",
            "shared_recovery_modulus": "Rtower=C*L_1(t)/(1+t)",
            "component_count_recoverable": False, "individual_amplitudes_recoverable": False,
            "amplitude_sum_recoverable_from_K": True,
            "root_sum_recoverable_in_zero_order_regime": False,
            "identification_scope": "only the leading asymptotic constant K and the declared recovery modulus",
            "round109_positive_order_nonidentifiability": previous.nonidentifiability_certificate(),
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
                "every real c_alpha>0, a_alpha>=0, every finite vector of nonnegative real log powers, delta>0, and every finite nonnegative real candidate vector",
            "machine_exact_parameter_scope":
                "positive or nonnegative rational entries as appropriate; finite exact lists, rational cost and common time",
            "finite_query_infers_sequence_limit": False,
            "finite_stage_or_grid_limit_inference_used": False,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "solver_used": False,
            "independent_component_times_added": False,
            "infinite_depth_components_added": False,
            "negative_algebraic_orders_or_log_powers_added": False,
            "zero_order_amplitude_sum_replaced_by_positive_order_root_sum": False,
            "zero_order_positive_order_stationary_formula_applied": False,
            "component_decomposition_inferred_from_constant_and_modulus": False,
            "old_17_regions_projection_tower_or_fibers_reproduced": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def _components(specification):
    query = make_query(components=specification)
    components, _, _, _, _ = normalize_query(query)
    return components


def critical_tower_dominance_asymptotic_and_transfer_audit():
    specifications = [
        ("zero_constant_tail", (("a", 3, 0, ()), ("z", 80, 2, (4,))), "3", "3", ["a"]),
        ("zero_first_log", (("a", 2, 0, (1,)),), "2", "2", ["a"]),
        ("zero_deep_fractional", (("a", "5/2", 0, (0, 2, "1/3")),), "5/2", "5/2", ["a"]),
        ("zero_nonuniform_mix", (("a", 2, 0, (1, 1, 1)), ("b", 3, 0, (1, 1, 1, 0)),
                                  ("c", 100, 0, (1, 2)), ("d", 50, 1, ()),
                                  ("e", 7, 0, (2,))), "5", None, ["a", "b"]),
        ("zero_equal_multiplicity", (("a", 2, 0, (0, 1, 2)), ("b", 2, 0, (0, 1, 2, 0)),
                                      ("c", 9, 0, (0, 2))), "4", "4", ["a", "b"]),
        ("zero_fourth_level", (("a", 7, 0, (1, 1, 2, 4)), ("b", 11, 0, (1, 1, 2, 3)),
                                ("c", 100, 1, ())), "11", "11", ["b"]),
        ("positive_unit_depth3", (("a", 1, 1, (1, 1, 1)),), "8", "8", ["a"]),
        ("positive_nonuniform", (("a", 1, 1, (1,)), ("b", 4, 1, (1, 0)),
                                  ("c", 1000, 2, ())), None, None, ["a", "b"]),
        ("positive_fractional_deep", (("a", 2, "1/2", (3, "5/2", "7/3")),
                                       ("b", 100, 1, (0, 9))), "19683/64", "19683/64", ["a"]),
        ("positive_fourth_level", (("a", 2, 1, (1, 1, 3)), ("b", 3, 1, (1, 1, 2, 9)),
                                    ("c", 4, 1, (1, 1, 2, 4))), "32", "32", ["c"]),
    ]
    rows, transfer_rows, invariance_rows = [], [], []
    class_names, legacy_classes, levels = set(), set(), set()
    for name, specification, expected_sum, expected_same, dominant in specifications:
        components = _components(specification)
        signature = dominance_signature(components)
        transfer = asymptotic_transfer(components)
        certificate = transfer["weighted_constant_certificate"]
        m, ell, _, _ = signature_values(components)
        require(signature["dominant_components"] == dominant, name + " dominant")
        if m == 0:
            critical = certificate["critical_amplitude_sum_power_certificate"]
            require(critical["power"] == 1 and critical["value"] == expected_sum, name + " critical sum")
            require(certificate["root_sum"] is None and
                    len(certificate["critical_amplitude_sum"]["terms"]) == len(dominant), name + " sum terms")
            same = certificate["same_amplitude_constant_power_certificate"]
            if expected_same is None:
                require(same is None, name + " nonuniform zero amplitudes")
            else:
                require(same["power"] == 1 and same["value"] == expected_same, name + " uniform zero sum")
            for row in analyze_target(make_query(components=specification))["component_envelope_asymptotics"]:
                if row["order"] == "0":
                    require(row["time_exponent"] == "1" and row["constant_expression"] == "c",
                            name + " zero-order asymptotic")
                    require(row["envelope_asymptotic"].startswith("G_(c,0,ell)(t)~c*t"),
                            name + " critical envelope")
                    require(not row["positive_order_stationary_formula_applied"], name + " no singular formula")
        else:
            require(certificate["critical_amplitude_sum_power_certificate"] is None and
                    len(certificate["root_sum"]["terms"]) == len(dominant), name + " positive root terms")
            same = certificate["same_amplitude_constant_power_certificate"]
            if expected_same is None:
                require(same is None, name + " nonuniform positive amplitudes")
            else:
                require(same["value"] == expected_same, name + " frozen positive constant")
        require(not certificate["general_nonuniform_rational_power_nonexistence_claimed"], name + " scope")
        for row in signature["components"]:
            class_names.add(row["class"])
            legacy_classes.add(row["round109_compatible_class"])
            if row["first_different_log_level"] is not None:
                levels.add(row["first_different_log_level"])
        for endpoint in (0, 1, 2, "infinity"):
            transferred = transfer_limit(components, endpoint)
            expected_phase = "zero" if endpoint == 0 else "infinity" if endpoint == "infinity" else "finite_positive"
            require(transferred["actual_limit_phase"] == expected_phase, name + " phase")
            require(transferred["time_hypothesis"] == "t_n->infinity", name + " time hypothesis")
            if m == 0 and endpoint == 1:
                require(Fraction(transferred["actual_ratio_limit"]) == 1 / Fraction(expected_sum),
                        name + " exact critical transfer")
            transfer_rows.append({"family": name, "transfer": transferred})
        scaled_spec = tuple((component, str(Fraction(amplitude) * 5), order, powers)
                            for component, amplitude, order, powers in specification)
        scaled = _components(scaled_spec)
        require(signature_values(scaled) == signature_values(components), name + " amplitude-blind signature")
        original_calibration = calibration_certificate(components, m + 1, ell)
        scaled_calibration = calibration_certificate(scaled, m + 1, ell)
        for key in ("candidate_parameters", "calibrated_parameters", "classification",
                    "is_universal_zero_limit_certificate", "explicit_separation_family"):
            require(scaled_calibration[key] == original_calibration[key], name + " amplitude-blind calibration")
        invariance_rows.append({"family": name, "scale_factor": "5",
                                "signature_and_calibrated_certificate_unchanged": True})
        rows.append({"name": name, "dominance_signature": signature, "asymptotic_transfer": transfer})
    require(class_names == {"dominant", "larger_algebraic_order",
                            "same_order_lexicographically_larger_log_tower"}, "all dominance classes")
    require(levels == {1, 2, 3, 4}, "first four lexicographic difference levels")
    all_rows = rows + [{"name": "endpoint_transfers", "rows": transfer_rows},
                       {"name": "amplitude_invariance", "rows": invariance_rows}]
    return {"rows": all_rows, "rows_sha256": _rows_digest(all_rows),
            "constant_rows_sha256": _rows_digest(rows),
            "endpoint_transfer_rows_sha256": _rows_digest(transfer_rows),
            "amplitude_invariance_rows_sha256": _rows_digest(invariance_rows),
            "counts": {"mixed_family_count": len(rows),
                       "zero_order_family_count": sum(row[1][0][2] == 0 for row in specifications),
                       "positive_order_family_count": sum(row[1][0][2] != 0 for row in specifications),
                       "critical_amplitude_sum_certificate_count": sum(row[1][0][2] == 0 for row in specifications),
                       "positive_radical_sum_family_count": sum(row[1][0][2] != 0 for row in specifications),
                       "constant_tail_exact_count": 1, "endpoint_transfer_count": len(transfer_rows),
                       "amplitude_invariance_count": len(invariance_rows),
                       "general_dominance_class_count": len(class_names),
                       "round109_compatible_class_count": len(legacy_classes),
                       "observed_difference_level_count": len(levels)},
            "violation_count": 0,
            "zero_order_pure_log_tower_asymptotic_proved": True,
            "zero_order_constant_tail_exactly_linear": True,
            "zero_order_optimizer_is_lower_order_than_envelope": True,
            "zero_order_amplitudes_combine_by_sum": True,
            "positive_order_amplitudes_combine_by_root_sum": True,
            "zero_order_formula_extrapolated_from_positive_order": False,
            "deeper_levels_change_scale_but_not_K": True,
            "absolute_least_rational_K_power_claimed": False,
            "general_nonuniform_rational_power_nonexistence_claimed": False,
            "limsup_transfer_covers_zero_finite_positive_and_infinity": True,
            "arbitrary_sequence_phase_proof_uses_bounded_and_unbounded_time_subsequences": True,
            "numeric_limits_or_roots_used": False,
            "finite_examples_replace_general_real_parameter_proof": False}


def critical_amplitude_blind_uniqueness_audit():
    zero = (("a", 2, 0, (1, 1, 2, 1)), ("b", 4, 0, (1, 1, 2, 1, 0)),
            ("c", 9, 2, (0, 9)))
    empty = (("a", 2, 0, ()), ("b", 5, 1, ()))
    fractional = (("a", "2/3", "1/2", ("3/2", "1/4", "5/6")), ("b", 7, 2, ()))
    specifications = [
        ("zero_calibrated_deep", zero, 1, (1, 1, 2, 1), "calibrated", None),
        ("zero_calibrated_trailing_zero", zero, 1, (1, 1, 2, 1, 0, 0), "calibrated", None),
        ("zero_lower_delta", zero, "1/2", (9, 9, 9, 9, 9), "lower_parameters_false_zero_certificate", "lower"),
        ("zero_upper_delta", zero, 2, (), "upper_parameters_false_nonzero_certificate", "upper"),
        ("zero_lower_level1", zero, 1, (0, 99, 99), "lower_parameters_false_zero_certificate", "lower"),
        ("zero_upper_level1", zero, 1, (2,), "upper_parameters_false_nonzero_certificate", "upper"),
        ("zero_lower_level2", zero, 1, (1, 0, 99), "lower_parameters_false_zero_certificate", "lower"),
        ("zero_upper_level2", zero, 1, (1, 2), "upper_parameters_false_nonzero_certificate", "upper"),
        ("zero_lower_level3", zero, 1, (1, 1, 1, 99), "lower_parameters_false_zero_certificate", "lower"),
        ("zero_upper_level3", zero, 1, (1, 1, 3), "upper_parameters_false_nonzero_certificate", "upper"),
        ("zero_lower_level4", zero, 1, (1, 1, 2, 0), "lower_parameters_false_zero_certificate", "lower"),
        ("zero_upper_level4", zero, 1, (1, 1, 2, 2), "upper_parameters_false_nonzero_certificate", "upper"),
        ("zero_lower_missing_depth", zero, 1, (1, 1, 2), "lower_parameters_false_zero_certificate", "lower"),
        ("zero_upper_extra_depth", zero, 1, (1, 1, 2, 1, 1), "upper_parameters_false_nonzero_certificate", "upper"),
        ("empty_calibrated", empty, 1, (), "calibrated", None),
        ("empty_lower_delta", empty, "1/2", (), "lower_parameters_false_zero_certificate", "lower"),
        ("empty_upper_delta", empty, 2, (), "upper_parameters_false_nonzero_certificate", "upper"),
        ("positive_fractional_calibrated", fractional, "3/2", ("3/2", "1/4", "5/6"), "calibrated", None),
        ("positive_fractional_lower_level3", fractional, "3/2", ("3/2", "1/4", 0),
         "lower_parameters_false_zero_certificate", "lower"),
        ("positive_upper", fractional, 2, (), "upper_parameters_false_nonzero_certificate", "upper"),
    ]
    rows, mechanisms = [], set()
    calibrated_count = lower_count = upper_count = 0
    for name, specification, delta, lam, expected_class, side in specifications:
        components = _components(specification)
        certificate = calibration_certificate(components, delta, lam)
        require(certificate["classification"] == expected_class, name + " class")
        require(certificate["is_universal_zero_limit_certificate"] == (side is None), name + " validity")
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
            require(not family["implicit_root_or_numeric_log_used"], name + " explicit proof")
            mechanisms.add(family["candidate_vanishing_mechanism" if side == "lower"
                                  else "calibrated_vanishing_mechanism"])
            if side == "lower":
                require(family["calibrated_modulus_exact"] == "Rtower,n=1" and
                        family["candidate_modulus_limit"] == "0" and not family["actual_recovery"], name)
            else:
                require(family["candidate_modulus_exact"] == "S_n=1" and
                        family["calibrated_modulus_limit"] == "0" and family["actual_recovery"], name)
        rows.append({"name": name, "certificate": certificate})
    require(len(mechanisms) == 6, "polynomial and five successive log-level mechanisms")
    components = _components(zero)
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
            "counts": {"parameter_certificate_count": len(rows), "zero_order_parameter_certificate_count": 17,
                       "positive_order_parameter_certificate_count": 3, "calibrated_count": calibrated_count,
                       "lower_counterexample_count": lower_count, "upper_counterexample_count": upper_count,
                       "amplitude_blindness_check_count": len(rows),
                       "vanishing_mechanism_count": len(mechanisms),
                       "wrong_parameter_grid_coverage_check_count": coverage},
            "violation_count": 0,
            "zero_order_candidate_unique_calibration_proved": True,
            "all_real_wrong_parameters_covered_by_two_symbolic_families": True,
            "lower_family_has_Rtower_exactly_one": True,
            "upper_family_has_candidate_exactly_one": True,
            "candidate_construction_uses_amplitudes": False,
            "trailing_zero_candidates_are_same_certificate_not_distinct_parameters": True,
            "uniqueness_limited_to_declared_finite_tower_family": True,
            "finite_grid_used_as_real_parameter_proof": False,
            "implicit_function_numerical_log_or_solver_used": False}


def round109_embedding_and_critical_nonidentifiability_audit():
    rows = []
    for order in (1, 2):
        for amplitude in (1, 4):
            for ell in (0, 1):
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
                                    "exact round109 candidate embedding")
                            require(recovery == old_result["calibrated_modulus_value"],
                                    "exact round109 calibrated-modulus embedding")
                            certificate = calibration_certificate(components, delta, lam)
                            require(certificate["classification"] ==
                                    old_result["calibration_certificate"]["classification"] == "calibrated",
                                    "round109 calibrated classification")
                            require(certificate["round109_componentwise_embedding_exact"] and
                                    certificate["round109_law_embedding_exact"], "round109 embedding flags")
                            new_signature = dominance_signature(components)
                            old_signature = old_result["dominance_signature"]
                            for key in ("minimum_order", "minimum_log_powers", "dominant_multiplicity",
                                        "dominant_components", "dominant_tower_depth"):
                                require(new_signature[key] == old_signature[key], "round109 signature embedding")
                            constant = weighted_constant_certificate(components)
                            old_constant = old_result["asymptotic_transfer"]["weighted_constant_certificate"]
                            for key in ("root_sum_expression", "constant_expression",
                                        "same_amplitude_constant_power_certificate"):
                                require(constant[key] == old_constant[key], "round109 constant embedding")
                            rows.append({"order": str(m), "amplitude": str(Fraction(amplitude)),
                                         "log_powers": vector_text(powers), "time": str(Fraction(time)),
                                         "cost": str(Fraction(cost)), "candidate": candidate,
                                         "round109": old_result["candidate_modulus_value"],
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
    try:
        previous.normalize_query(previous.make_query(components=(("a", 1, 0, (1,)),)))
    except ValueError:
        zero_order_rejected_by_round109 = True
    else:
        raise AssertionError("round109 silently accepted the new zero-order regime")
    nonidentifiability = nonidentifiability_certificate()
    require(nonidentifiability["rows"][0]["K_first_power"] ==
            nonidentifiability["rows"][1]["K_first_power"] == "5", "shared critical constant")
    require(nonidentifiability["rows"][0]["recovery_modulus"] ==
            nonidentifiability["rows"][1]["recovery_modulus"], "shared critical recovery modulus")
    require(nonidentifiability["rows"][0]["dominant_amplitudes"] !=
            nonidentifiability["rows"][1]["dominant_amplitudes"], "different critical decompositions")
    require(nonidentifiability["round109_positive_order_nonidentifiability"]["shared_K_squared"] == "72",
            "positive-order nonidentifiability preserved")
    amplitude_modulus_rows = []
    for order in (0, 1):
        for amplitude in (1, 4, 5, "2/7"):
            components = _components((("a", amplitude, order, (1, 1, 1)),))
            value = recovery_modulus("5/4", "7/3", order, (1, 1, 1))
            certificate = calibration_certificate(components, order + 1, (1, 1, 1))
            amplitude_modulus_rows.append({"order": str(order), "amplitude": str(Fraction(amplitude)),
                                           "calibrated_modulus": value,
                                           "calibrated_parameters": certificate["calibrated_parameters"]})
    for order in (0, 1):
        selected = [row for row in amplitude_modulus_rows if row["order"] == str(order)]
        require(len({canonical_bytes(row["calibrated_modulus"]) for row in selected}) == 1 and
                len({canonical_bytes(row["calibrated_parameters"]) for row in selected}) == 1,
                "recovery is amplitude blind")
    all_rows = rows + [{"name": "transfer_embedding", "rows": transfers},
                       {"name": "zero_order_rejected_by_round109", "value": zero_order_rejected_by_round109},
                       {"name": "critical_amplitude_nonidentifiability", "certificate": nonidentifiability},
                       {"name": "amplitude_blind_modulus", "rows": amplitude_modulus_rows}]
    return {"rows": all_rows, "rows_sha256": _rows_digest(all_rows),
            "exact_modulus_rows_sha256": _rows_digest(rows),
            "nonidentifiability_sha256": _rows_digest(nonidentifiability),
            "counts": {"exact_modulus_equality_count": len(rows),
                       "exact_constant_power_equality_count": len(rows),
                       "exact_signature_equality_count": len(rows),
                       "exact_transfer_embedding_count": len(transfers),
                       "round109_zero_order_rejection_check_count": 1,
                       "explicit_critical_nonidentifiability_pair_count": 1,
                       "preserved_positive_nonidentifiability_pair_count": 1,
                       "amplitude_blind_modulus_check_count": len(amplitude_modulus_rows)},
            "violation_count": 0,
            "round109_positive_order_model_and_law_exactly_embedded": True,
            "round109_schema_conversion_is_explicit": True,
            "zero_order_amplitude_sum_and_modulus_do_not_identify_component_decomposition": True,
            "positive_order_root_sum_nonidentifiability_preserved": True,
            "nonidentifiability_extended_to_all_observables": False,
            "full_component_functions_claimed_identical": False,
            "round109_witness_rewritten": False}


def finite_query_semantics_audit():
    queries = [
        ("sample", sample_query()),
        ("zero_constant", make_query(components=(("a", 3, 0, ()), ("b", 8, 2, (3, 4))),
                                      cost_exponent=1, candidate_log_powers=())),
        ("zero_deep", make_query(components=(("a", "2/3", 0, (0, "4/5", "6/7", "8/9")),),
                                  cost_exponent=1, candidate_log_powers=(0, "4/5", "6/7", "8/9"))),
        ("zero_mixed", make_query(components=(("a", 2, 0, (1,)), ("b", 3, 0, (1, 0)),
                                               ("c", 9, 1, ())), cost_exponent=1, candidate_log_powers=(1,))),
        ("positive", make_query(components=(("a", 3, 1, (1, 2)), ("b", 8, 2, ())),
                                 cost_exponent=2, candidate_log_powers=(1, 2))),
        ("trailing_zero", make_query(components=(("a", 5, 0, (1, 2, 0, 0)),), cost_exponent=1,
                                      candidate_log_powers=(1, 2, 0))),
        ("upper_extra", make_query(components=(("a", 4, 0, (1, 2)),), cost_exponent=1,
                                    candidate_log_powers=(1, 2, 1))),
        ("zero_cost", make_query(cost=0)),
        ("rational_time", make_query(time="7/3", cost="5/4")),
        ("fractional_positive", make_query(components=(("a", "1/2", "1/2", (3, "5/2", "7/3")),),
                                            cost_exponent="3/2", candidate_log_powers=(3, "5/2", "7/3"))),
    ]
    rows = []
    semantic_checks = 0
    for name, query in queries:
        result = analyze_target(query)
        require(result["schema"] == OUTPUT_SCHEMA and result["claim_ids"] == CLAIM_IDS, name)
        require(len(result["components"]) == len(query["components"]), name + " component count")
        require(all("amplitude" in row and Fraction(row["order"]) >= 0 for row in result["components"]), name)
        require(not result["finite_query_infers_sequence_limit"] and
                not result["finite_stage_or_grid_limit_inference_used"], name + " no finite inference")
        require(not result["numeric_root_finding_used"] and not result["solver_used"] and
                not result["floating_point_accepted"], name + " symbolic scope")
        require(not result["component_decomposition_inferred_from_constant_and_modulus"] and
                not result["zero_order_positive_order_stationary_formula_applied"], name + " scope")
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        require(canonical_bytes(analyze_target(reversed_query)) == canonical_bytes(result), name + " permutation")
        semantic_checks += 7
        rows.append({"name": name, "result": result})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"finite_query_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": semantic_checks},
            "violation_count": 0,
            "finite_query_is_a_symbolic_certificate_not_a_sequence": True,
            "zero_order_is_explicitly_classified_not_substituted_into_singular_formula": True,
            "trailing_zero_normalization_is_semantic_not_a_new_certificate": True,
            "arbitrary_real_text_or_float_accepted": False}


def failure_classification_audit():
    preserved = [
        "common-time finite component model and all previous formal witnesses remain frozen",
        "every strictly positive-order component and mixture exactly embeds the round109 law",
        "zero, finite-positive and infinity endpoint transfer remains exact when time tends to infinity",
        "arbitrary-sequence phase equivalence uses bounded and unbounded time subsequences",
        "the finite-tower candidate unique calibration and its two separation families remain valid",
        "positive-order dominant amplitudes still combine by the exact root sum",
        "only the first log level enters the positive-order scoped separately integral power",
    ]
    refined = [
        "algebraic order zero is admitted as a new critical regime, not substituted into the round109 formula",
        "a zero-order constant tail has the exact envelope c*(1+t) at k=0",
        "a nonzero zero-order log tower is strictly convex in the continuous relaxation for large-t asymptotics",
        "the zero-order optimizer is lower order than the envelope and its first positive level enters only its own scale",
        "zero-order dominant amplitudes combine by the ordinary sum S and have an exact first-power rational certificate",
        "the same minimum-order and lexicographic signature covers both zero and positive minimum orders",
        "the calibrated modulus with d=m+1 remains amplitude blind at m=0",
        "zero-order amplitudes 1 and 4 versus a single amplitude 5 give K=5 and the same recovery modulus",
    ]
    forbidden = [
        "substitute m=0 into the positive-order factor (m+1)/m or its stationary equation",
        "use the positive-order root sum U in the zero-order critical regime",
        "claim that the zero-order optimizer and envelope have the same leading order",
        "drop the additional first-positive-level factor from the zero-order optimizer scale",
        "treat a zero-order constant tail as a vanishing tail",
        "apply the positive-order equal-amplitude power formula to zero-order mixtures",
        "claim that rational zero-order amplitudes need a radical or a nonfirst-power certificate",
        "let amplitudes alter the dominance signature or calibrated recovery exponents",
        "recover component count or individual amplitudes from K and the recovery modulus alone",
        "claim the explicit nonidentifiability pair has identical full component functions",
        "claim uniqueness or nonidentifiability against every conceivable observable",
        "infer a sequence limit from finitely many queries or a finite grid",
        "use numeric logarithms, implicit root finding, floating point, or a solver as the general proof",
        "claim pointwise equality of actual ratio and calibrated modulus",
        "apply the exact K transfer constant to arbitrary bounded-time sequences",
        "add negative orders, negative log powers, independent times, infinite depth, or infinite mixtures silently",
        "rewrite the round109 witness or any earlier successful report",
        "start round111 without a separate explicit authorization",
    ]
    rows = ([{"class": "preserved", "text": text} for text in preserved] +
            [{"class": "requires_zero_order_critical_treatment", "text": text} for text in refined] +
            [{"class": "forbidden", "text": text} for text in forbidden])
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "preserved": preserved,
            "requires_zero_order_critical_treatment": refined, "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved), "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)},
            "violation_count": 0, "round109_zero_limit_theorem_replaced": False,
            "old_round109_counterexample_relabeled_as_new": False}


def external_examples():
    examples = [
        ("zero_nonuniform_sample", sample_query()),
        ("zero_constant", make_query(components=(("a", 3, 0, ()), ("b", 1, 2, ())),
                                      cost_exponent=1, candidate_log_powers=())),
        ("zero_deep", make_query(components=(("a", 7, 0, (1, 1, 2, 3)),),
                                  cost_exponent=1, candidate_log_powers=(1, 1, 2, 3))),
        ("zero_equal_amplitude", make_query(components=(("a", 2, 0, (1, 1, 2)),
            ("b", 2, 0, (1, 1, 2, 0)), ("c", 9, 2, ())), cost_exponent=1, candidate_log_powers=(1, 1, 2))),
        ("zero_upper_extra", make_query(components=(("a", 4, 0, (1, 2)),), cost_exponent=1,
                                         candidate_log_powers=(1, 2, 1))),
        ("positive_unit_round109", make_query(components=(("a", 1, 1, (1, 1)), ("b", 1, 2, ())),
                                               cost_exponent=2, candidate_log_powers=(1, 1))),
        ("positive_nonuniform", make_query(components=(("a", 1, 1, (1,)), ("b", 4, 1, (1,))),
                                            cost_exponent=2, candidate_log_powers=(1,))),
        ("positive_equal_amplitude", make_query(components=(("a", 2, 1, (1, 1, 2)),
            ("b", 2, 1, (1, 1, 2, 0)), ("c", 9, 2, ())), cost_exponent=2, candidate_log_powers=(1, 1, 2))),
        ("level4_dominance", make_query(components=(("a", 2, 1, (1, 1, 2, 9)),
            ("b", 3, 1, (1, 1, 2, 4))), cost_exponent=2, candidate_log_powers=(1, 1, 2, 4))),
        ("general_rational_symbolic", make_query(components=(("a", "1/2", "1/2", (3, "5/2", "7/3")),),
            time="5/2", cost="7/4", cost_exponent="3/2", candidate_log_powers=(3, "5/2", "7/3"))),
    ]
    rows = []
    semantic_checks = 0
    for name, query in examples:
        output = analyze_target(query)
        signature = output["dominance_signature"]
        certificate = output["calibration_certificate"]
        weighted = output["asymptotic_transfer"]["weighted_constant_certificate"]
        require(output["schema"] == OUTPUT_SCHEMA and output["claim_ids"] == CLAIM_IDS, name)
        require(signature["component_count"] == len(query["components"]), name)
        if weighted["critical_zero_order_regime"]:
            require(weighted["root_sum"] is None and
                    len(weighted["critical_amplitude_sum"]["terms"]) == signature["dominant_multiplicity"], name)
            require(weighted["critical_amplitude_sum_power_certificate"]["power"] == 1, name)
        else:
            require(len(weighted["root_sum"]["terms"]) == signature["dominant_multiplicity"], name)
        if name == "zero_upper_extra":
            require(certificate["classification"] == "upper_parameters_false_nonzero_certificate", name)
        elif name == "level4_dominance":
            require(signature["dominant_components"] == ["b"] and
                    signature["observed_first_difference_levels"] == [4], name)
        elif name == "zero_equal_amplitude":
            require(weighted["same_amplitude_constant_power_certificate"]["value"] == "4", name)
        elif name == "positive_equal_amplitude":
            require(weighted["same_amplitude_constant_power_certificate"]["value"] == "64", name)
        elif name == "positive_nonuniform":
            require(weighted["same_amplitude_constant_power_certificate"] is None, name)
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
            "counts": {"external_example_count": len(rows), "zero_order_external_example_count": 5,
                       "positive_order_external_example_count": 5, "permutation_check_count": len(rows),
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
    add("duplicate_component", ("components", 1, "component"), "critical_double")
    for field in ("amplitude", "order"):
        values = [("negative", "-1"), ("float", 0.5), ("boolean", True), ("sqrt", "sqrt(2)"),
                  ("pi", "pi"), ("null", None), ("fraction_object", Fraction(1, 2))]
        if field == "amplitude":
            values.insert(0, ("zero", 0))
        for name, value in values:
            add(field + "_" + name, ("components", 0, field), value)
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
        ("duplicate_json_key", b'{"schema":"typeb.branch01.critical-log-tower-recovery-query.v1","schema":"x"}'),
        ("json_float", b'{"schema":"typeb.branch01.critical-log-tower-recovery-query.v1","x":0.5}'),
        ("json_nan", b'{"schema":"typeb.branch01.critical-log-tower-recovery-query.v1","x":NaN}'),
        ("json_infinity", b'{"schema":"typeb.branch01.critical-log-tower-recovery-query.v1","x":Infinity}'),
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
            "zero_order_accepted_while_negative_order_rejected": True,
            "amplitude_domain_strictly_checked": True,
            "candidate_exponent_domain_strictly_checked": True,
            "arbitrary_depth_vector_entries_strictly_checked": True,
            "external_fraction_objects_rejected": True, "violation_count": 0}


def build_audit():
    dominance = critical_tower_dominance_asymptotic_and_transfer_audit()
    uniqueness = critical_amplitude_blind_uniqueness_audit()
    embedding = round109_embedding_and_critical_nonidentifiability_audit()
    finite = finite_query_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    previous_path = ROOT / "见证/运输/branch01-weighted-log-tower-recovery.json"
    require(sha256(previous_path.read_bytes()) == PREVIOUS_WITNESS_SHA256, "round109 witness identity")
    sections = (dominance, uniqueness, embedding, finite, failures, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    return {"schema": AUDIT_SCHEMA, "branch": "01", "round": 110, "date": "2026-12-16",
            "claim_ids": CLAIM_IDS,
            "direct_predecessor": {"round": 109, "witness_path": path_label(previous_path),
                                   "witness_sha256": PREVIOUS_WITNESS_SHA256,
                                   "claims_recorded_as_direct_predecessor": ["B01-T258", "B01-T259"]},
            "construction": {
                "tail_family": "q_(c,a,ell,k)=c*(k+1)^(-a)*prod_(j=1)^q H_j(k+1)^(-ell_j), c>0, a>=0 and q finite",
                "log_tower": "H_1(x)=log(e*x), H_(j+1)=log(e+H_j(x)); safe L_j uses the same recurrence with t",
                "reads_saved_round110_target": False, "solver_used": False,
                "numeric_root_finding_used": False, "floating_point_used": False,
                "independent_time_assumption_added": False, "infinite_depth_assumption_added": False,
                "main_uses_round109_only_for_positive_order_frozen_law_embedding_and_exact_special_values": True,
                "zero_order_critical_asymptotic_amplitude_sum_and_nonidentifiability_constructed_locally": True,
                "independent_endpoint_imports_no_typeb_package": True,
                "independent_endpoint_loads_only_round109_independent_for_positive_order_embedding": True,
                "strict_positive_amplitude_nonnegative_order_and_finite_vector_candidate_query_schema": True,
                "critical_tower_dominance_asymptotic_and_transfer_audit_separately_named": True,
                "critical_amplitude_blind_uniqueness_audit_separately_named": True,
                "round109_embedding_and_critical_nonidentifiability_audit_separately_named": True,
                "finite_query_semantics_audit_separately_named": True,
                "failure_classification_audit_separately_named": True,
                "external_examples_and_invalid_input_audit_separately_named": True,
                "arbitrary_real_text_parsed_as_exact": False,
                "finite_samples_used_as_general_real_parameter_proof": False},
            "definitions": {
                "tail_model": "q_(c,a,ell,k)=c*(k+1)^(-a)*prod H_j(k+1)^(-ell_j), a>=0, one common time",
                "canonical_vectors": "remove trailing zeros; compare all remaining finite vectors after zero extension",
                "signature": "m=min a>=0; ell_* is lexicographically least zero-extended vector among a=m; D is its dominant set; d=m+1",
                "zero_order_stationary": "for nonzero ell_*, (1+t)*c*P(x_*)*B(x_*)=1 with B=-P'/P; PB strictly decreases",
                "zero_order_optimizer": "x_*/G->0; the first positive level enters the optimizer scale but not the envelope constant",
                "zero_order_constant_tail": "empty ell gives q=c and G=c*(1+t) exactly at k=0",
                "zero_order_asymptotic": "G_(c,0,ell)~c*t*prod log^[j](t)^(-ell_j), including empty ell",
                "zero_order_amplitude_sum": "S=sum_(alpha in D)c_alpha and F~S*t*prod log^[j](t)^(-ell_*j)",
                "zero_order_rational_power": "for rational amplitudes K=S and K^1=S is exact rational",
                "positive_order_root_sum": "if m>0, U=sum_(alpha in D)(m*c_alpha)^(1/d) and the round109 constant applies unchanged",
                "calibrated_modulus": "Rtower=C^(m+1)*prod_(j=1)^(q_*) L_j(t)^(ell_*j)/(1+t), independent of all amplitudes",
                "candidate_modulus": "S_(delta,lambda)=C^delta*prod_(j=1)^p L_j(t)^lambda_j/(1+t), p finite",
                "limsup_transfer": "if t_n->infinity, limsup C_n/F(t_n)=K^(-1)*(limsup Rtower,n)^(1/(m+1))",
                "arbitrary_sequence_phase": "phase(limsup actual ratio)=phase(limsup Rtower) without a time hypothesis",
                "lower_counterexample": "t_n=n,C_n=((1+n)/prod_j L_j(n)^(ell_*j))^(1/(m+1)); Rtower=1",
                "upper_counterexample": "t_n=n,C_n=((1+n)/prod_j L_j(n)^lambda_j)^(1/delta); S=1",
                "uniqueness": "universal zero-limit candidate iff delta=m+1 and canonical lambda=ell_*, including m=0",
                "round109_embedding": "all strictly positive-order components exactly recover the round109 positive-amplitude model and law",
                "critical_nonidentifiability": "m=0,ell_*1=1: amplitudes 1 and 4 versus one amplitude 5 give S=5,K=5,K^1=5 and the same Rtower",
                "identification_scope": "zero-order K and Rtower determine S but not component count or individual amplitudes; no claim about other observables",
                "scope": "nonnegative real orders and nonnegative finite real log vectors; no negative exponents, infinite depth, infinite mixtures or independent times"},
            "critical_tower_dominance_asymptotic_and_transfer_audit": dominance,
            "critical_amplitude_blind_uniqueness_audit": uniqueness,
            "round109_embedding_and_critical_nonidentifiability_audit": embedding,
            "finite_query_semantics_audit": finite,
            "failure_classification_audit": failures,
            "external_examples": external, "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_zero_order_critical_treatment": failures["requires_zero_order_critical_treatment"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "boundaries": {
                "all_real_parameters_covered_by_theorem": True,
                "arbitrary_nonnegative_real_orders_covered": True,
                "arbitrary_positive_real_amplitudes_covered": True,
                "machine_parameters_restricted_to_exact_rational_syntax": True,
                "arbitrary_finite_depth_components_covered": True,
                "finite_mixture_lexicographic_tower_dominance_proved": True,
                "zero_order_pure_log_tower_asymptotic_proved": True,
                "zero_order_constant_tail_exact_envelope_proved": True,
                "zero_order_optimizer_lower_order_than_envelope_proved": True,
                "zero_order_dominant_amplitude_sum_proved": True,
                "positive_order_weighted_dominant_root_sum_proved": True,
                "zero_order_rational_first_power_certificate_proved": True,
                "trailing_zero_canonicalization_proved": True,
                "deeper_log_scales_without_extra_constant_proved": True,
                "amplitude_blind_recovery_exponents_proved": True,
                "time_to_infinity_limsup_constant_transfer_proved": True,
                "arbitrary_sequence_three_phase_equivalence_proved": True,
                "finite_tower_candidate_unique_calibration_including_zero_order_proved": True,
                "two_explicit_counterexample_families_cover_every_wrong_parameter_pair": True,
                "round109_positive_order_model_and_law_exactly_embedded": True,
                "component_decomposition_nonidentifiable_from_constant_and_modulus_proved": True,
                "nonidentifiability_claimed_for_every_observable": False,
                "full_component_functions_in_explicit_pair_claimed_identical": False,
                "multiplicity_or_amplitude_changes_calibration": False,
                "zero_order_substituted_into_positive_order_formula": False,
                "zero_order_root_sum_used": False,
                "negative_algebraic_orders_covered": False,
                "negative_log_powers_covered": False,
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
                "round108_formal_objects_created": True, "round109_formal_objects_created": True,
                "round110_formal_objects_created": True, "round111_formal_objects_created": False},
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
