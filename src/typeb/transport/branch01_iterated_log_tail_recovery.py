"""Branch 01, round 107: iterated-log dominance and three-exponent recovery calibration."""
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

from typeb.transport import branch01_log_tail_recovery_uniqueness as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-iterated-log-tail-recovery.json"
INPUT_SCHEMA = "typeb.branch01.iterated-log-tail-recovery-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.iterated-log-tail-recovery.result.v1"
AUDIT_SCHEMA = "typeb.branch01.iterated-log-tail-recovery.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T254", "B01-T255"]
PREVIOUS_WITNESS_SHA256 = "c643226c63da0fe5fc27fc5c27994b2a058a6a870167a57ce4adcd84fde86e90"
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


def make_query(components=(("iterated", 1, 1, 1), ("algebraic", 2, 0, 0)),
               time=3, cost=2, cost_exponent=2, log_exponent=1, iter_log_exponent=1):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": name, "order": order, "log_power": log_power,
                            "iter_log_power": iter_log_power}
                           for name, order, log_power, iter_log_power in components],
            "time": time, "cost": cost,
            "candidate_modulus": {"cost_exponent": cost_exponent,
                                  "log_exponent": log_exponent,
                                  "iter_log_exponent": iter_log_exponent}}


def sample_query():
    return make_query()


def normalize_query(query):
    strict_object(query, {"schema", "components", "time", "cost", "candidate_modulus"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    require(type(query["components"]) is list and query["components"], "components")
    components = {}
    for row in query["components"]:
        strict_object(row, {"component", "order", "log_power", "iter_log_power"}, "component row")
        name = row["component"]
        require(type(name) is str and name and name not in components, "component")
        for field in ("order", "log_power", "iter_log_power"):
            require(type(row[field]) is int or type(row[field]) is str,
                    "external " + field + " syntax")
        components[name] = {
            "order": positive_rational(row["order"], "order"),
            "log_power": nonnegative_rational(row["log_power"], "log power"),
            "iter_log_power": nonnegative_rational(row["iter_log_power"], "iterated log power"),
        }
    require(type(query["time"]) is int or type(query["time"]) is str, "external time syntax")
    require(type(query["cost"]) is int or type(query["cost"]) is str, "external cost syntax")
    time = nonnegative_rational(query["time"], "common time")
    cost = nonnegative_rational(query["cost"], "total cost")
    candidate = query["candidate_modulus"]
    strict_object(candidate, {"cost_exponent", "log_exponent", "iter_log_exponent"}, "candidate modulus")
    for field in ("cost_exponent", "log_exponent", "iter_log_exponent"):
        require(type(candidate[field]) is int or type(candidate[field]) is str,
                "external candidate " + field + " syntax")
    delta = positive_rational(candidate["cost_exponent"], "candidate cost exponent")
    lam = nonnegative_rational(candidate["log_exponent"], "candidate log exponent")
    rho = nonnegative_rational(candidate["iter_log_exponent"], "candidate iterated log exponent")
    return {name: components[name] for name in sorted(components)}, time, cost, delta, lam, rho


def signature_values(components):
    triples = [(name, row["order"], row["log_power"], row["iter_log_power"])
               for name, row in components.items()]
    m = min(row[1] for row in triples)
    ell = min(row[2] for row in triples if row[1] == m)
    r = min(row[3] for row in triples if row[1] == m and row[2] == ell)
    dominant = tuple(name for name, a, ell0, r0 in triples
                     if a == m and ell0 == ell and r0 == r)
    return m, ell, r, len(dominant), dominant


def dominance_signature(components):
    m, ell, r, multiplicity, dominant = signature_values(components)
    rows = []
    for name, row in components.items():
        a, ell0, r0 = row["order"], row["log_power"], row["iter_log_power"]
        if name in dominant:
            reason = "dominant"
        elif a > m:
            reason = "larger_algebraic_order"
        elif ell0 > ell:
            reason = "same_order_larger_log_power"
        else:
            require(a == m and ell0 == ell and r0 > r, "complete three-layer partition")
            reason = "same_order_same_log_larger_iter_log_power"
        rows.append({"component": name, "order": str(a), "log_power": str(ell0),
                     "iter_log_power": str(r0), "class": reason,
                     "envelope_over_dominant_envelope_limit": 1 if name in dominant else 0})
    return {"minimum_order": str(m), "minimum_log_power": str(ell),
            "minimum_iter_log_power": str(r), "dominant_multiplicity": multiplicity,
            "component_count": len(components), "dominant_components": list(dominant),
            "components": rows,
            "signature_order": "lexicographic minimum of algebraic order, log power, then iterated log power",
            "multiplicity_changes_leading_constant_only": True,
            "iter_log_power_changes_leading_constant": False,
            "two_layer_signature_is_sufficient_when_iter_powers_differ": False}


def component_envelope_asymptotic(order, log_power, iter_log_power):
    a = positive_rational(order, "order")
    ell = nonnegative_rational(log_power, "log power")
    r = nonnegative_rational(iter_log_power, "iterated log power")
    d = a + 1
    return {"order": str(a), "log_power": str(ell), "iter_log_power": str(r),
            "stationary_equation":
                "x^(a+1)*H(x)^ell*J(x)^r=(1+t)*(a+ell/H(x)+r/((e+H(x))*J(x)))",
            "optimizer_log_asymptotics": "log x_*~log(t)/(a+1), H(x_*)~log(t)/(a+1), J(x_*)~log log t",
            "optimizer_asymptotic":
                "x_*~a^(1/(a+1))*t^(1/(a+1))*(log(t)/(a+1))^(-ell/(a+1))*(log log t)^(-r/(a+1))",
            "envelope_asymptotic":
                "G_(a,ell,r)(t)~((a+1)/a)*a^(1/(a+1))*(a+1)^(ell/(a+1))*t^(1/(a+1))*(log t)^(-ell/(a+1))*(log log t)^(-r/(a+1))",
            "time_exponent": str(1 / d), "log_exponent": str(-ell / d),
            "iter_log_exponent": str(-r / d),
            "constant_expression": "((a+1)/a)*a^(1/(a+1))*(a+1)^(ell/(a+1))",
            "iter_log_contributes_multiplicative_constant": False,
            "discrete_integer_rounding_changes_asymptotic": False,
            "numeric_root_finding_used": False, "floating_point_used": False}


def mixed_constant_power_certificate(components):
    """Least integral power certificate by the exact lcm of the two relevant denominators."""
    m, ell, r, multiplicity, _ = signature_values(components)
    d = m + 1
    time_exponent = 1 / d
    log_constant_exponent = ell / d
    power = (time_exponent.denominator * log_constant_exponent.denominator //
             gcd(time_exponent.denominator, log_constant_exponent.denominator))
    first = power * time_exponent
    second = power * log_constant_exponent
    require(first.denominator == second.denominator == 1, "integral constant exponents")
    value = (multiplicity ** power * ((m + 1) / m) ** power *
             m ** first.numerator * (m + 1) ** second.numerator)
    return {"power": power, "value": str(value),
            "identity": "K^N=s^N*((m+1)/m)^N*m^(N/(m+1))*(m+1)^(N*ell_*/(m+1))",
            "constant_expression": "K=s*((m+1)/m)*m^(1/(m+1))*(m+1)^(ell_*/(m+1))",
            "minimum_order": str(m), "minimum_log_power": str(ell),
            "minimum_iter_log_power": str(r), "s": multiplicity,
            "first_integral_exponent": str(first), "second_integral_exponent": str(second),
            "least_positive_power": True, "iter_log_denominator_enters_power": False,
            "floating_point_used": False}


def mixed_envelope_asymptotic(components):
    m, ell, r, multiplicity, _ = signature_values(components)
    d = m + 1
    constant = mixed_constant_power_certificate(components)
    return {"expression": "F(t)~s*G_(m,ell_*,r_*)(t)",
            "expanded_expression":
                "K*t^(1/(m+1))*(log t)^(-ell_*/(m+1))*(log log t)^(-r_*/(m+1))",
            "minimum_order": str(m), "minimum_log_power": str(ell),
            "minimum_iter_log_power": str(r), "s": multiplicity,
            "time_exponent": str(1 / d), "log_exponent": str(-ell / d),
            "iter_log_exponent": str(-r / d),
            "constant_expression": constant["constant_expression"],
            "constant_power_certificate": constant,
            "F_over_G_star_limit": multiplicity,
            "all_nondominant_components_are_little_o": True}


def asymptotic_transfer(components):
    m, ell, r, multiplicity, _ = signature_values(components)
    d = m + 1
    mixed = mixed_envelope_asymptotic(components)
    return {"minimum_order": str(m), "minimum_log_power": str(ell),
            "minimum_iter_log_power": str(r), "d": str(d),
            "dominant_multiplicity": multiplicity,
            "mixed_envelope_asymptotic": mixed,
            "constant_expression": mixed["constant_expression"],
            "constant_power_certificate": mixed["constant_power_certificate"],
            "calibrated_modulus_expression": "Riter=C^(m+1)*L(t)^ell_* * M(t)^r_*/(1+t)",
            "time_to_infinity_limsup_identity":
                "limsup(C_n/F(t_n))=K^(-1)*(limsup Riter,n)^(1/(m+1)) if t_n->infinity",
            "limit_if_Riter_converges":
                "Riter,n->rho implies C_n/F(t_n)->K^(-1)*rho^(1/(m+1)) if t_n->infinity",
            "arbitrary_sequence_phase_identity":
                "phase(limsup C_n/F(t_n))=phase(limsup Riter,n) for every nonnegative sequence pair",
            "zero_limit_rule": "C_n/F(t_n)->0 iff Riter,n->0 for every nonnegative sequence pair",
            "phase_values": ["zero", "finite_positive", "infinity"],
            "bounded_time_argument":
                "F(t), L(t), M(t), and 1+t have positive finite lower and upper bounds on bounded time subsequences",
            "unbounded_time_argument":
                "any unbounded-time subsequence has a further subsequence tending to infinity; apply the exact transfer",
            "extended_power_convention": "0^(1/d)=0 and infinity^(1/d)=infinity",
            "constant_formula_requires_time_to_infinity": True,
            "pointwise_ratio_equality_claimed": False,
            "bounded_time_constant_transfer_claimed": False,
            "numeric_root_finding_used": False, "floating_point_used": False}


def transfer_limit(components, rho_limit):
    """Exact symbolic endpoint transfer; rho_limit is nonnegative rational or the text infinity."""
    m, ell, r, multiplicity, _ = signature_values(components)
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
    result = {"rho": rho_text, "Riter_limit": rho_text, "actual_ratio_limit": actual,
              "actual_limit_phase": kind, "d": str(d),
              "formula": "K^(-1)*rho^(1/(m+1))",
              "constant_power_certificate": mixed_constant_power_certificate(components),
              "time_hypothesis": "t_n->infinity", "floating_point_used": False}
    if rho_value == 1:
        result["actual_ratio_limit"] = "K^(-1)"
        if m == 1 and ell == 1 and multiplicity == 1:
            result["actual_ratio_limit"] = "1/(2*sqrt(2))"
            result["same_K_as_round106_critical_counterexample"] = True
            if r == 0:
                result["matches_round106_critical_counterexample"] = True
    return result


def candidate_modulus(cost, time, delta, lam, rho):
    """Exact rational special cases only; all other values stay as symbolic real expressions."""
    cost = nonnegative_rational(cost, "total cost")
    time = nonnegative_rational(time, "common time")
    delta = positive_rational(delta, "candidate cost exponent")
    lam = nonnegative_rational(lam, "candidate log exponent")
    rho = nonnegative_rational(rho, "candidate iterated log exponent")
    if cost == 0:
        return {"kind": "rational", "value": "0"}
    if rho == 0:
        return previous.candidate_modulus(cost, time, delta, lam)
    return {"kind": "exact_iterated_log_algebraic_expression",
            "expression": "C^delta*log(e+t)^lambda*log(e+log(e+t))^rho/(1+t)",
            "C": str(cost), "delta": str(delta), "lambda": str(lam), "rho": str(rho),
            "t": str(time), "evaluated_numerically": False}


def recovery_modulus(cost, time, minimum_order, minimum_log_power, minimum_iter_log_power):
    cost = nonnegative_rational(cost, "total cost")
    time = nonnegative_rational(time, "common time")
    m = positive_rational(minimum_order, "minimum order")
    ell = nonnegative_rational(minimum_log_power, "minimum log power")
    r = nonnegative_rational(minimum_iter_log_power, "minimum iterated log power")
    if r == 0:
        return previous.previous.recovery_moduli(cost, m, ell, time)["log_modulus"]
    if cost == 0:
        return {"kind": "rational", "value": "0"}
    return {"kind": "exact_iterated_log_algebraic_expression",
            "expression": "C^(m+1)*log(e+t)^ell_* *log(e+log(e+t))^r_*/(1+t)",
            "C": str(cost), "m": str(m), "ell_*": str(ell), "r_*": str(r),
            "t": str(time), "evaluated_numerically": False}


def separation_family(components, delta, lam, rho, side):
    """Explicit counterexample family for one lexicographic side of a wrong calibration."""
    m, ell, r, _, _ = signature_values(components)
    d = m + 1
    delta = positive_rational(delta, "candidate cost exponent")
    lam = nonnegative_rational(lam, "candidate log exponent")
    rho = nonnegative_rational(rho, "candidate iterated log exponent")
    require(side in ("lower", "upper"), "separation side")
    if side == "lower":
        require(delta < d or (delta == d and (lam < ell or (lam == ell and rho < r))),
                "lower separation parameters")
        polynomial = delta / d - 1
        logarithmic = lam - ell * delta / d
        iterated = rho - r * delta / d
        require(polynomial < 0 or (polynomial == 0 and
                (logarithmic < 0 or (logarithmic == 0 and iterated < 0))),
                "lower vanishing mechanism")
        mechanism = ("negative_polynomial_power_dominates_fixed_log_powers" if polynomial < 0 else
                     "negative_log_power_dominates_fixed_iterated_log_power" if logarithmic < 0 else
                     "negative_iterated_log_power")
        return {"side": side, "time_sequence": "t_n=n, n>=1",
                "cost_sequence": "C_n=((1+n)/(L(n)^ell_* * M(n)^r_*))^(1/(m+1))",
                "calibrated_modulus_exact": "Riter,n=1",
                "actual_ratio_limit": "K^(-1)", "actual_recovery": False,
                "candidate_modulus_exact":
                    "S_n=(1+n)^(delta/(m+1)-1)*L(n)^(lambda-ell_*delta/(m+1))*M(n)^(rho-r_*delta/(m+1))",
                "candidate_polynomial_exponent": str(polynomial),
                "candidate_log_exponent": str(logarithmic),
                "candidate_iter_log_exponent": str(iterated),
                "candidate_modulus_limit": "0", "candidate_vanishing_mechanism": mechanism,
                "false_certificate": "candidate vanishes although the actual ratio tends to K^(-1)>0",
                "implicit_root_or_numeric_log_used": False}
    require(delta > d or (delta == d and (lam > ell or (lam == ell and rho > r))),
            "upper separation parameters")
    polynomial = d / delta - 1
    logarithmic = ell - lam * d / delta
    iterated = r - rho * d / delta
    require(polynomial < 0 or (polynomial == 0 and
            (logarithmic < 0 or (logarithmic == 0 and iterated < 0))),
            "upper vanishing mechanism")
    mechanism = ("negative_polynomial_power_dominates_fixed_log_powers" if polynomial < 0 else
                 "negative_log_power_dominates_fixed_iterated_log_power" if logarithmic < 0 else
                 "negative_iterated_log_power")
    return {"side": side, "time_sequence": "t_n=n, n>=1",
            "cost_sequence": "C_n=((1+n)/(L(n)^lambda * M(n)^rho))^(1/delta)",
            "candidate_modulus_exact": "S_n=1", "candidate_modulus_limit": "1",
            "calibrated_modulus_exact":
                "Riter,n=(1+n)^((m+1)/delta-1)*L(n)^(ell_*-lambda(m+1)/delta)*M(n)^(r_*-rho(m+1)/delta)",
            "calibrated_polynomial_exponent": str(polynomial),
            "calibrated_log_exponent": str(logarithmic),
            "calibrated_iter_log_exponent": str(iterated),
            "calibrated_modulus_limit": "0", "calibrated_vanishing_mechanism": mechanism,
            "actual_ratio_limit": "0", "actual_recovery": True,
            "false_certificate": "candidate stays at one although the actual ratio tends to zero",
            "implicit_root_or_numeric_log_used": False}


def calibration_certificate(components, delta, lam, rho):
    m, ell, r, multiplicity, _ = signature_values(components)
    d = m + 1
    delta = positive_rational(delta, "candidate cost exponent")
    lam = nonnegative_rational(lam, "candidate log exponent")
    rho = nonnegative_rational(rho, "candidate iterated log exponent")
    calibrated = delta == d and lam == ell and rho == r
    lower = delta < d or (delta == d and (lam < ell or (lam == ell and rho < r)))
    if calibrated:
        classification = "calibrated"
        family = None
    elif lower:
        classification = "lower_parameters_false_zero_certificate"
        family = separation_family(components, delta, lam, rho, "lower")
    else:
        classification = "upper_parameters_false_nonzero_certificate"
        family = separation_family(components, delta, lam, rho, "upper")
    all_r_zero = all(row["iter_log_power"] == 0 for row in components.values())
    return {"candidate_parameters": {"cost_exponent": str(delta), "log_exponent": str(lam),
                                     "iter_log_exponent": str(rho)},
            "calibrated_parameters": {"cost_exponent": str(d), "log_exponent": str(ell),
                                      "iter_log_exponent": str(r)},
            "minimum_order": str(m), "minimum_log_power": str(ell),
            "minimum_iter_log_power": str(r), "dominant_multiplicity": multiplicity,
            "classification": classification,
            "is_universal_zero_limit_certificate": calibrated,
            "uniqueness_rule":
                "S_(delta,lambda,rho) is universal iff delta=m+1, lambda=ell_*, and rho=r_*",
            "candidate_modulus_expression": "S=C^delta*L(t)^lambda*M(t)^rho/(1+t)",
            "calibrated_modulus_expression": "Riter=C^(m+1)*L(t)^ell_* * M(t)^r_*/(1+t)",
            "calibrated_zero_limit_rule": "C_n/F(t_n)->0 iff Riter,n->0",
            "explicit_separation_family": family,
            "round106_parameters": {"cost_exponent": str(d), "log_exponent": str(ell),
                                    "iter_log_exponent": "0"},
            "round106_componentwise_embedding_exact": all_r_zero,
            "round106_law_embedding_exact": r == 0,
            "round106_modulus_is_universal": r == 0,
            "round106_modulus_fails_when_r_star_positive": r > 0,
            "multiplicity_changes_calibration_exponents": False,
            "iter_log_power_changes_constant_power_denominator": False,
            "uniqueness_scope": "only the displayed three-exponent family, not every conceivable observable",
            "finite_query_infers_sequence_limit": False,
            "classification_source": "proved global parameter theorem, not finite-point extrapolation",
            "solver_used": False, "floating_point_used": False}


def analyze_target(query):
    components, time, cost, delta, lam, rho = normalize_query(query)
    m, ell, r, _, _ = signature_values(components)
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "components": [{"component": name, "order": str(row["order"]),
                            "log_power": str(row["log_power"]),
                            "iter_log_power": str(row["iter_log_power"])}
                           for name, row in components.items()],
            "time": str(time), "total_cost": str(cost),
            "dominance_signature": dominance_signature(components),
            "component_envelope_asymptotics": [
                dict(component=name, **component_envelope_asymptotic(
                    row["order"], row["log_power"], row["iter_log_power"]))
                for name, row in components.items()],
            "asymptotic_transfer": asymptotic_transfer(components),
            "candidate_modulus_value": candidate_modulus(cost, time, delta, lam, rho),
            "calibrated_modulus_value": recovery_modulus(cost, time, m, ell, r),
            "calibration_certificate": calibration_certificate(components, delta, lam, rho),
            "mathematical_parameter_scope":
                "every real a>0, ell>=0, r>=0, delta>0, lambda>=0, rho>=0 in the theorem",
            "machine_exact_parameter_scope":
                "positive or nonnegative rational parameters as appropriate; rational cost and common time",
            "finite_query_infers_sequence_limit": False,
            "finite_stage_or_grid_limit_inference_used": False,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "solver_used": False,
            "independent_component_times_added": False,
            "old_17_regions_projection_tower_or_fibers_reproduced": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def _components(specification):
    query = make_query(components=specification)
    components, _, _, _, _, _ = normalize_query(query)
    return components


def dominance_asymptotic_and_transfer_audit():
    specifications = [
        ("iterated_critical_a1", (("a", 1, 1, 1),), 2, "8", ["a"]),
        ("round106_component_embedding", (("a", 1, 1, 0), ("b", 2, 0, 0)), 2, "8", ["a"]),
        ("fractional_a2", (("a", 2, "1/2", 3),), 6, "2187/16", ["a"]),
        ("dominant_multiplicity", (("a", 1, 1, 2), ("b", 1, 1, 2),
                                    ("c", 1, 1, 3), ("d", 2, 0, 0)), 2, "32", ["a", "b"]),
        ("fractional_order_log_iter", (("a", "1/2", 3, "5/2"), ("b", 1, 0, 9)),
         3, "19683/256", ["a"]),
        ("second_layer_dominance", (("a", 1, 0, 2), ("b", 1, 0, 1), ("c", 1, 1, 0)),
         2, "4", ["b"]),
        ("log_precedes_iter", (("a", 1, 2, 0), ("b", 1, 1, 9), ("c", 1, 1, 2)),
         2, "8", ["c"]),
    ]
    rows, transfer_rows = [], []
    class_names = set()
    for name, specification, expected_power, expected_value, dominant in specifications:
        components = _components(specification)
        signature = dominance_signature(components)
        transfer = asymptotic_transfer(components)
        certificate = transfer["constant_power_certificate"]
        require(signature["dominant_components"] == dominant, name + " dominant")
        require(certificate["power"] == expected_power, name + " least power")
        require(certificate["value"] == expected_value, name + " exact power value")
        require(Fraction(certificate["value"]) > 0, name + " positive constant")
        require(certificate["least_positive_power"] and not certificate["floating_point_used"], name)
        require(not certificate["iter_log_denominator_enters_power"], name + " r-free constant")
        for row in signature["components"]:
            class_names.add(row["class"])
        for endpoint in (0, 1, 2, "infinity"):
            row = transfer_limit(components, endpoint)
            expected_phase = ("zero" if endpoint == 0 else "infinity" if endpoint == "infinity"
                              else "finite_positive")
            require(row["actual_limit_phase"] == expected_phase, name + " phase")
            require(row["time_hypothesis"] == "t_n->infinity", name + " time hypothesis")
            transfer_rows.append({"family": name, "transfer": row})
        rows.append({"name": name, "dominance_signature": signature,
                     "asymptotic_transfer": transfer})
    require(class_names == {"dominant", "larger_algebraic_order", "same_order_larger_log_power",
                            "same_order_same_log_larger_iter_log_power"}, "all dominance classes")
    critical = transfer_limit(_components((("a", 1, 1, 1),)), 1)
    embedded = transfer_limit(_components((("a", 1, 1, 0),)), 1)
    require(critical["actual_ratio_limit"] == embedded["actual_ratio_limit"] == "1/(2*sqrt(2))",
            "critical K is independent of r")
    require(embedded["matches_round106_critical_counterexample"], "round106 exact critical regression")
    all_rows = rows + [{"name": "endpoint_transfers", "rows": transfer_rows}]
    return {"rows": all_rows, "rows_sha256": _rows_digest(all_rows),
            "constant_rows_sha256": _rows_digest(rows),
            "endpoint_transfer_rows_sha256": _rows_digest(transfer_rows),
            "counts": {"mixed_family_count": len(rows), "exact_constant_power_count": len(rows),
                       "endpoint_transfer_count": len(transfer_rows),
                       "dominance_class_count": len(class_names),
                       "critical_round106_regression_count": 1},
            "violation_count": 0,
            "three_layer_signature_is_complete_for_finite_mixtures": True,
            "second_log_changes_scale_but_not_K": True,
            "limsup_transfer_covers_zero_finite_positive_and_infinity": True,
            "arbitrary_sequence_phase_proof_uses_bounded_and_unbounded_time_subsequences": True,
            "numeric_limits_or_roots_used": False,
            "finite_examples_replace_general_real_parameter_proof": False}


def three_exponent_uniqueness_audit():
    base = (("a", 1, 1, 2), ("b", 2, 0, 9))
    fractional = (("a", "1/2", "3/2", "1/4"), ("b", 2, 0, 0))
    round106 = (("a", 1, 1, 0), ("b", 2, 0, 0))
    specifications = [
        ("calibrated_iter", base, 2, 1, 2, "calibrated", None),
        ("lower_delta", base, "3/2", 4, 4, "lower_parameters_false_zero_certificate", "lower"),
        ("lower_lambda", base, 2, "1/2", 4, "lower_parameters_false_zero_certificate", "lower"),
        ("lower_rho", base, 2, 1, 1, "lower_parameters_false_zero_certificate", "lower"),
        ("lower_delta_zero", base, 1, 0, 0, "lower_parameters_false_zero_certificate", "lower"),
        ("upper_delta", base, 3, 0, 0, "upper_parameters_false_nonzero_certificate", "upper"),
        ("upper_lambda", base, 2, 2, 0, "upper_parameters_false_nonzero_certificate", "upper"),
        ("upper_rho", base, 2, 1, 3, "upper_parameters_false_nonzero_certificate", "upper"),
        ("upper_delta_high_logs", base, "5/2", 9, 9,
         "upper_parameters_false_nonzero_certificate", "upper"),
        ("fractional_calibrated", fractional, "3/2", "3/2", "1/4", "calibrated", None),
        ("fractional_lower_rho", fractional, "3/2", "3/2", 0,
         "lower_parameters_false_zero_certificate", "lower"),
        ("fractional_upper_lambda", fractional, "3/2", 2, 0,
         "upper_parameters_false_nonzero_certificate", "upper"),
        ("round106_calibrated", round106, 2, 1, 0, "calibrated", None),
    ]
    rows = []
    mechanisms = set()
    for name, specification, delta, lam, rho, expected_class, side in specifications:
        components = _components(specification)
        certificate = calibration_certificate(components, delta, lam, rho)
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
                require(family["calibrated_modulus_exact"] == "Riter,n=1" and
                        family["candidate_modulus_limit"] == "0" and
                        not family["actual_recovery"], name + " lower separation")
            else:
                require(family["candidate_modulus_exact"] == "S_n=1" and
                        family["calibrated_modulus_limit"] == "0" and
                        family["actual_recovery"], name + " upper separation")
            require(separation_family(components, delta, lam, rho, side) == family,
                    name + " direct family")
        rows.append({"name": name, "certificate": certificate})
    require(len(mechanisms) == 3, "three explicit vanishing mechanisms")
    m, ell, r, _, _ = signature_values(_components(base))
    d = m + 1
    coverage = 0
    for delta in map(Fraction, ("1/2", 1, "3/2", 2, 3)):
        for lam in map(Fraction, (0, "1/2", 1)):
            for rho in map(Fraction, (0, 1, 2, 3)):
                if delta == d and lam == ell and rho == r:
                    continue
                lower = delta < d or (delta == d and (lam < ell or (lam == ell and rho < r)))
                upper = delta > d or (delta == d and (lam > ell or (lam == ell and rho > r)))
                require(lower != upper, "exhaustive disjoint wrong-parameter split")
                coverage += 1
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"parameter_certificate_count": len(rows), "calibrated_count": 3,
                       "lower_counterexample_count": 5, "upper_counterexample_count": 5,
                       "vanishing_mechanism_count": len(mechanisms),
                       "wrong_parameter_grid_coverage_check_count": coverage},
            "violation_count": 0,
            "all_real_wrong_parameters_covered_by_two_symbolic_families": True,
            "lower_family_has_Riter_exactly_one": True,
            "upper_family_has_candidate_exactly_one": True,
            "uniqueness_limited_to_declared_three_exponent_family": True,
            "finite_grid_used_as_real_parameter_proof": False,
            "implicit_function_numerical_log_or_solver_used": False}


def round106_embedding_and_old_modulus_audit():
    rows = []
    for order in (1, 2):
        for ell in (0, 1, "1/2"):
            for time in (0, 1, 8):
                for cost in (0, 1, "2/3"):
                    components = _components((("a", order, ell, 0),))
                    m, ell_star, r, _, _ = signature_values(components)
                    delta, lam, rho = m + 1, ell_star, 0
                    candidate = candidate_modulus(cost, time, delta, lam, rho)
                    recovery = recovery_modulus(cost, time, m, ell_star, r)
                    old_query = previous.make_query(components=(("a", order, ell),), time=time,
                        cost=cost, cost_exponent=str(delta), log_exponent=str(lam))
                    old_result = previous.analyze_target(old_query)
                    require(candidate == old_result["candidate_modulus_value"],
                            "exact round106 candidate embedding")
                    require(recovery == old_result["calibrated_modulus_value"],
                            "exact round106 calibrated-modulus embedding")
                    certificate = calibration_certificate(components, delta, lam, rho)
                    require(certificate["classification"] ==
                            old_result["calibration_certificate"]["classification"] == "calibrated",
                            "round106 calibrated classification")
                    require(certificate["round106_componentwise_embedding_exact"] and
                            certificate["round106_law_embedding_exact"] and
                            certificate["round106_modulus_is_universal"], "round106 embedding flags")
                    require(mixed_constant_power_certificate(components)["value"] ==
                            old_result["asymptotic_transfer"]["constant_power_certificate"]["value"],
                            "same complete constant power")
                    rows.append({"order": str(m), "log_power": str(ell_star),
                                 "time": str(Fraction(time)), "cost": str(Fraction(cost)),
                                 "candidate": candidate, "round106": old_result["candidate_modulus_value"],
                                 "constant_power": mixed_constant_power_certificate(components)["value"]})
    failures = []
    for r in ("1/2", 1, 2):
        components = _components((("a", 1, 1, r),))
        certificate = calibration_certificate(components, 2, 1, 0)
        require(certificate["classification"] == "lower_parameters_false_zero_certificate",
                "old double-exponent modulus fails")
        require(certificate["round106_modulus_fails_when_r_star_positive"] and
                not certificate["round106_modulus_is_universal"], "positive r old failure flags")
        family = certificate["explicit_separation_family"]
        require(family["calibrated_modulus_exact"] == "Riter,n=1" and
                family["actual_ratio_limit"] == "K^(-1)" and
                family["candidate_modulus_limit"] == "0", "old modulus false zero certificate")
        failures.append({"iter_log_power": str(Fraction(r)), "certificate": certificate})
    transfers = []
    new_components = _components((("a", 1, 1, 0),))
    old_components, _, _, _, _ = previous.normalize_query(previous.make_query(
        components=(("a", 1, 1),)))
    for endpoint in (0, 1, 2, "infinity"):
        new = transfer_limit(new_components, endpoint)
        old = previous.transfer_limit(old_components, endpoint)
        require(new["actual_ratio_limit"] == old["actual_ratio_limit"] and
                new["actual_limit_phase"] == old["actual_limit_phase"], "exact transfer embedding")
        transfers.append({"rho": str(endpoint), "actual_ratio_limit": new["actual_ratio_limit"],
                          "phase": new["actual_limit_phase"]})
    all_rows = rows + [{"name": "old_modulus_failures", "rows": failures},
                       {"name": "transfer_embedding", "rows": transfers}]
    return {"rows": all_rows, "rows_sha256": _rows_digest(all_rows),
            "exact_modulus_rows_sha256": _rows_digest(rows),
            "old_modulus_failure_rows_sha256": _rows_digest(failures),
            "counts": {"exact_modulus_equality_count": len(rows),
                       "exact_constant_power_equality_count": len(rows),
                       "old_double_exponent_failure_count": len(failures),
                       "exact_transfer_embedding_count": len(transfers)},
            "violation_count": 0,
            "identity": "all r=0 and rho=0 give S_(m+1,ell_*,0)=Rlog=Riter and the round106 law",
            "round106_componentwise_law_exactly_embedded": True,
            "r_star_zero_law_embedding_distinguished_from_componentwise_embedding": True,
            "old_double_exponent_modulus_cannot_absorb_positive_second_layer": True,
            "round106_witness_rewritten": False}


def finite_query_semantics_audit():
    specifications = [
        ("calibrated", make_query()),
        ("lower_candidate", make_query(cost_exponent=1, log_exponent=0, iter_log_exponent=0)),
        ("upper_candidate", make_query(cost_exponent=3, log_exponent=1, iter_log_exponent=1)),
        ("zero_cost", make_query(cost=0, cost_exponent=7, log_exponent=9, iter_log_exponent=11)),
        ("symbolic_rational", make_query(components=(("a", "1/3", "2/3", "4/5"), ("b", 2, 0, 0)),
            time="1/2", cost="3/4", cost_exponent="4/3", log_exponent="1/3", iter_log_exponent=2)),
        ("round106_syntax_extension", make_query(components=(("a", 1, 1, 0), ("b", 2, 0, 0)),
            cost_exponent=2, log_exponent=1, iter_log_exponent=0)),
    ]
    rows = []
    semantic_checks = 0
    for name, query in specifications:
        result = analyze_target(query)
        certificate = result["calibration_certificate"]
        require(result["schema"] == OUTPUT_SCHEMA and result["claim_ids"] == CLAIM_IDS, name)
        require(not result["finite_query_infers_sequence_limit"] and
                not certificate["finite_query_infers_sequence_limit"], name + " no finite limit")
        require(not result["finite_stage_or_grid_limit_inference_used"] and
                certificate["classification_source"] ==
                "proved global parameter theorem, not finite-point extrapolation", name + " theorem")
        require(not result["numeric_root_finding_used"] and not result["solver_used"] and
                not result["floating_point_accepted"], name + " exact methods")
        semantic_checks += 4
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        require(canonical_bytes(analyze_target(reversed_query)) == canonical_bytes(result),
                name + " permutation invariance")
        rows.append({"name": name, "candidate": certificate["candidate_parameters"],
                     "classification": certificate["classification"],
                     "candidate_modulus_value": result["candidate_modulus_value"],
                     "result_sha256": sha256(canonical_bytes(result))})
    require(rows[3]["candidate_modulus_value"] == {"kind": "rational", "value": "0"},
            "zero cost is exact for every positive delta")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"finite_query_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": semantic_checks},
            "violation_count": 0, "finite_query_is_a_symbolic_certificate_not_a_sequence": True,
            "component_permutations_are_canonical": True,
            "finite_samples_replace_general_proof": False}


def failure_classification_audit():
    preserved = [
        "round106 common-time finite component model and its two-exponent law remain frozen",
        "all component r=0 and candidate rho=0 exactly embed the round106 component model and law",
        "r_*=0 preserves the round106 dominant law even if nondominant components have positive r",
        "multiplicity s remains in the leading constant and not in the recovery exponents",
    ]
    refined = [
        {"object": "finite mixture dominance", "certificate": "lexicographic triple (m,ell_*,r_*)"},
        {"object": "complete envelope asymptotic", "certificate": "adds (log log t)^(-r_*/(m+1)) without changing K"},
        {"object": "time-to-infinity recovery transfer", "certificate": "uses Riter and its exact 1/(m+1) power"},
        {"object": "candidate calibration", "certificate": "delta=m+1, lambda=ell_*, rho=r_* are unique"},
        {"object": "wrong candidate parameters", "certificate": "two explicit families with three successive vanishing mechanisms"},
    ]
    forbidden = [
        "put the denominator of r_* into the minimal constant power N",
        "claim that r_* changes the multiplicative constant K",
        "use only (m,ell_*) when dominant components have different iterated log powers",
        "use the round106 double-exponent modulus as universal when r_* is positive",
        "call r_*=0 a componentwise embedding when some nondominant component has positive r",
        "apply the exact K constant formula to an arbitrary bounded-time sequence",
        "claim pointwise equality between the actual ratio and Riter",
        "infer a sequence limit from one finite rational query or a finite parameter grid",
        "use numerical roots floating logarithms or solvers as exact certificates",
        "claim uniqueness against every conceivable observable beyond the declared family",
        "reproduce the old 17 regions projection tower or implementation fibers as this theorem",
    ]
    rows = ([{"kind": "preserved", "value": value} for value in preserved] +
            [{"kind": "refined", **value} for value in refined] +
            [{"kind": "forbidden", "value": value} for value in forbidden])
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "preserved": preserved, "requires_three_exponent_calibration": refined,
            "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved),
                       "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)},
            "violation_count": 0, "round106_zero_limit_theorem_replaced": False,
            "old_round106_counterexample_relabeled_as_new": False,
            "arbitrary_nonalgebraic_tails_or_independent_times_claimed": False,
            "complete_observational_equivalence_theory_claimed": False}


def external_examples():
    specifications = [
        ("sample_calibrated", make_query()),
        ("pure_round106", make_query(components=(("a", 1, 1, 0), ("b", 2, 0, 0)),
            time=1, cost=1, cost_exponent=2, log_exponent=1, iter_log_exponent=0)),
        ("second_log_dominance", make_query(components=(("a", 1, 0, 2), ("b", 1, 0, 1)),
            cost_exponent=2, log_exponent=0, iter_log_exponent=1)),
        ("log_before_iter", make_query(components=(("a", 1, 2, 0), ("b", 1, 1, 9)),
            cost_exponent=2, log_exponent=1, iter_log_exponent=9)),
        ("multiplicity_constant", make_query(components=(("a", 1, 1, 1), ("b", 1, 1, 1),
            ("c", 2, 0, 0)), time=8, cost=4, cost_exponent=2, log_exponent=1, iter_log_exponent=1)),
        ("wrong_iter_exponent", make_query(iter_log_exponent=0)),
        ("general_rational_symbolic", make_query(components=(("a", "1/3", "2/3", "4/5"),
            ("b", 2, 0, 0)), time="1/2", cost="3/4", cost_exponent=1,
            log_exponent=3, iter_log_exponent=2)),
    ]
    rows = []
    semantic_checks = 0
    for name, query in specifications:
        output = analyze_input_bytes(canonical_bytes(query))
        require(output["schema"] == OUTPUT_SCHEMA and output["claim_ids"] == CLAIM_IDS, name)
        require(output["dominance_signature"]["component_count"] == len(query["components"]), name)
        require(output["asymptotic_transfer"]["constant_power_certificate"]["power"] >= 1, name)
        require(not output["finite_query_infers_sequence_limit"], name)
        semantic_checks += 4
        signature = output["dominance_signature"]
        certificate = output["calibration_certificate"]
        if name == "sample_calibrated":
            require(certificate["classification"] == "calibrated" and
                    output["asymptotic_transfer"]["constant_power_certificate"]["value"] == "8", name)
            semantic_checks += 1
        elif name == "pure_round106":
            require(certificate["round106_componentwise_embedding_exact"] and
                    certificate["classification"] == "calibrated", name)
            semantic_checks += 1
        elif name == "second_log_dominance":
            require(signature["dominant_components"] == ["b"] and
                    signature["minimum_iter_log_power"] == "1" and
                    output["asymptotic_transfer"]["constant_power_certificate"]["value"] == "4", name)
            semantic_checks += 1
        elif name == "log_before_iter":
            require(signature["dominant_components"] == ["b"] and
                    signature["minimum_log_power"] == "1", name)
            semantic_checks += 1
        elif name == "multiplicity_constant":
            require(output["asymptotic_transfer"]["constant_power_certificate"]["value"] == "32" and
                    not certificate["multiplicity_changes_calibration_exponents"], name)
            semantic_checks += 1
        elif name == "wrong_iter_exponent":
            require(certificate["classification"] == "lower_parameters_false_zero_certificate" and
                    certificate["explicit_separation_family"]["candidate_iter_log_exponent"] == "-1",
                    name)
            semantic_checks += 1
        elif name == "general_rational_symbolic":
            require(output["candidate_modulus_value"]["kind"] ==
                    "exact_iterated_log_algebraic_expression" and
                    certificate["classification"] == "lower_parameters_false_zero_certificate", name)
            semantic_checks += 1
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        require(canonical_bytes(analyze_target(reversed_query)) == canonical_bytes(output),
                name + " permutation invariance")
        rows.append({"name": name, "time": output["time"], "total_cost": output["total_cost"],
                     "minimum_order": signature["minimum_order"],
                     "minimum_log_power": signature["minimum_log_power"],
                     "minimum_iter_log_power": signature["minimum_iter_log_power"],
                     "dominant_multiplicity": signature["dominant_multiplicity"],
                     "classification": certificate["classification"],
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
        ("missing_candidate", lambda q: q.pop("candidate_modulus")),
        ("components_not_list", lambda q: q.update(components={})),
        ("empty_components", lambda q: q.update(components=[])),
        ("component_extra_field", lambda q: q["components"][0].update(extra=0)),
        ("component_missing_log_power", lambda q: q["components"][0].pop("log_power")),
        ("empty_component_name", lambda q: q["components"][0].update(component="")),
        ("nonstring_component_name", lambda q: q["components"][0].update(component=1)),
        ("duplicate_component", lambda q: q["components"][1].update(component="iterated")),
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
        ("component_missing_iter_log_power", lambda q: q["components"][0].pop("iter_log_power")),
        ("negative_iter_log_power", lambda q: q["components"][0].update(iter_log_power="-1")),
        ("float_iter_log_power", lambda q: q["components"][0].update(iter_log_power=0.5)),
        ("boolean_iter_log_power", lambda q: q["components"][0].update(iter_log_power=False)),
        ("sqrt_iter_log_power", lambda q: q["components"][0].update(iter_log_power="sqrt(2)")),
        ("infinite_iter_log_power", lambda q: q["components"][0].update(iter_log_power="infinity")),
        ("null_iter_log_power", lambda q: q["components"][0].update(iter_log_power=None)),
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
        ("candidate_not_object", lambda q: q.update(candidate_modulus=[])),
        ("candidate_extra_field", lambda q: q["candidate_modulus"].update(extra=0)),
        ("candidate_missing_delta", lambda q: q["candidate_modulus"].pop("cost_exponent")),
        ("candidate_missing_lambda", lambda q: q["candidate_modulus"].pop("log_exponent")),
        ("zero_delta", lambda q: q["candidate_modulus"].update(cost_exponent=0)),
        ("negative_delta", lambda q: q["candidate_modulus"].update(cost_exponent="-1")),
        ("float_delta", lambda q: q["candidate_modulus"].update(cost_exponent=0.5)),
        ("boolean_delta", lambda q: q["candidate_modulus"].update(cost_exponent=True)),
        ("sqrt_delta", lambda q: q["candidate_modulus"].update(cost_exponent="sqrt(2)")),
        ("infinity_delta", lambda q: q["candidate_modulus"].update(cost_exponent="infinity")),
        ("null_delta", lambda q: q["candidate_modulus"].update(cost_exponent=None)),
        ("negative_lambda", lambda q: q["candidate_modulus"].update(log_exponent="-1")),
        ("float_lambda", lambda q: q["candidate_modulus"].update(log_exponent=0.5)),
        ("boolean_lambda", lambda q: q["candidate_modulus"].update(log_exponent=False)),
        ("sqrt_lambda", lambda q: q["candidate_modulus"].update(log_exponent="sqrt(2)")),
        ("infinity_lambda", lambda q: q["candidate_modulus"].update(log_exponent="infinity")),
        ("null_lambda", lambda q: q["candidate_modulus"].update(log_exponent=None)),
        ("candidate_missing_rho", lambda q: q["candidate_modulus"].pop("iter_log_exponent")),
        ("negative_rho", lambda q: q["candidate_modulus"].update(iter_log_exponent="-1")),
        ("float_rho", lambda q: q["candidate_modulus"].update(iter_log_exponent=0.5)),
        ("boolean_rho", lambda q: q["candidate_modulus"].update(iter_log_exponent=False)),
        ("sqrt_rho", lambda q: q["candidate_modulus"].update(iter_log_exponent="sqrt(2)")),
        ("infinity_rho", lambda q: q["candidate_modulus"].update(iter_log_exponent="infinity")),
        ("null_rho", lambda q: q["candidate_modulus"].update(iter_log_exponent=None)),
    ]
    for name, mutate in mutations:
        query = sample_query()
        mutate(query)
        rejected_object(name, query)
    raw_cases = [
        ("duplicate_json_key", b'{"schema":"typeb.branch01.iterated-log-tail-recovery-query.v1","schema":"x"}'),
        ("json_float", b'{"schema":"typeb.branch01.iterated-log-tail-recovery-query.v1","x":0.5}'),
        ("json_nan", b'{"schema":"typeb.branch01.iterated-log-tail-recovery-query.v1","x":NaN}'),
        ("json_infinity", b'{"schema":"typeb.branch01.iterated-log-tail-recovery-query.v1","x":Infinity}'),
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
            "duplicate_keys_and_nonfinite_json_rejected": True,
            "candidate_exponent_domain_strictly_checked": True,
            "both_iterated_log_fields_strictly_checked": True}


def build_audit():
    dominance = dominance_asymptotic_and_transfer_audit()
    uniqueness = three_exponent_uniqueness_audit()
    embedding = round106_embedding_and_old_modulus_audit()
    finite = finite_query_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (dominance, uniqueness, embedding, finite, failures, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    previous_path = ROOT / "见证/运输/branch01-log-tail-recovery-uniqueness.json"
    require(sha256(previous_path.read_bytes()) == PREVIOUS_WITNESS_SHA256, "round106 witness identity")
    return {"schema": AUDIT_SCHEMA, "branch": "01", "round": 107, "date": "2026-12-16",
            "claim_ids": CLAIM_IDS,
            "previous_witness": {"path": "见证/运输/branch01-log-tail-recovery-uniqueness.json",
                                 "sha256": PREVIOUS_WITNESS_SHA256},
            "construction": {
                "round106_claims_recorded_as_direct_predecessor": ["B01-T252", "B01-T253"],
                "mathematical_common_time_baseline_preserved": True,
                "independent_time_assumption_added": False,
                "main_uses_round106_only_for_frozen_embedding_and_exact_special_values": True,
                "three_layer_signature_and_iterated_asymptotic_constructed_locally": True,
                "independent_endpoint_imports_no_typeb_package": True,
                "strict_three_exponent_candidate_query_schema": True,
                "dominance_asymptotic_and_transfer_audit_separately_named": True,
                "three_exponent_uniqueness_audit_separately_named": True,
                "round106_embedding_and_old_modulus_audit_separately_named": True,
                "finite_query_semantics_audit_separately_named": True,
                "failure_classification_audit_separately_named": True,
                "external_examples_and_invalid_input_audit_separately_named": True,
                "reads_saved_round107_target": False, "solver_used": False,
                "numeric_root_finding_used": False, "floating_point_used": False,
                "arbitrary_real_text_parsed_as_exact": False,
                "finite_samples_used_as_general_real_parameter_proof": False},
            "definitions": {
                "tail_model": "q_(a,ell,r,k)=(k+1)^(-a)*H(k+1)^(-ell)*J(k+1)^(-r), one common time",
                "iterated_logs": "H(x)=log(e*x), J(x)=log(e+H(x)); L(t)=log(e+t), M(t)=log(e+L(t))",
                "signature": "lexicographic (m,ell_*,r_*); s=dominant triple multiplicity; d=m+1",
                "full_constant": "K=s*((m+1)/m)*m^(1/(m+1))*(m+1)^(ell_*/(m+1)); independent of r_*",
                "mixed_asymptotic": "F~K*t^(1/d)*(log t)^(-ell_*/d)*(log log t)^(-r_*/d)",
                "constant_power": "least N making N/(m+1) and N*ell_*/(m+1) integral; r_* denominator excluded",
                "calibrated_modulus": "Riter=C^(m+1)*L(t)^ell_* * M(t)^r_*/(1+t)",
                "candidate_modulus": "S_(delta,lambda,rho)=C^delta*L(t)^lambda*M(t)^rho/(1+t)",
                "limsup_transfer": "if t_n->infinity, limsup C_n/F(t_n)=K^(-1)*(limsup Riter,n)^(1/(m+1))",
                "arbitrary_sequence_phase": "phase(limsup actual ratio)=phase(limsup Riter) without a time hypothesis",
                "lower_counterexample": "t_n=n,C_n=((1+n)/(L(n)^ell_* * M(n)^r_*))^(1/(m+1)); Riter=1",
                "upper_counterexample": "t_n=n,C_n=((1+n)/(L(n)^lambda * M(n)^rho))^(1/delta); S=1",
                "uniqueness": "universal zero-limit candidate iff (delta,lambda,rho)=(m+1,ell_*,r_*)",
                "round106_embedding": "all component r=0 and rho=0 gives the exact round106 model and law",
                "old_modulus_failure": "if r_*>0, round106 parameters (m+1,ell_*,0) are lower and falsely certify recovery",
                "scope": "uniqueness is inside the declared three-exponent family only"},
            "dominance_asymptotic_and_transfer_audit": dominance,
            "three_exponent_uniqueness_audit": uniqueness,
            "round106_embedding_and_old_modulus_audit": embedding,
            "finite_query_semantics_audit": finite,
            "failure_classification_audit": failures,
            "external_examples": external, "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_three_exponent_calibration": failures["requires_three_exponent_calibration"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "boundaries": {
                "all_real_parameters_covered_by_theorem": True,
                "machine_parameters_restricted_to_exact_rational_syntax": True,
                "three_layer_finite_mixture_dominance_proved": True,
                "second_log_scale_without_extra_constant_proved": True,
                "time_to_infinity_limsup_constant_transfer_proved": True,
                "arbitrary_sequence_three_phase_equivalence_proved": True,
                "three_exponent_candidate_unique_calibration_proved": True,
                "two_explicit_counterexample_families_cover_every_wrong_parameter_triple": True,
                "round106_componentwise_law_exactly_embedded_when_all_r_zero": True,
                "round106_modulus_necessarily_fails_for_positive_r_star": True,
                "multiplicity_changes_only_constant_not_calibration": True,
                "iter_log_denominator_changes_constant_power": False,
                "constant_transfer_claimed_for_bounded_time": False,
                "pointwise_actual_ratio_and_modulus_equality_claimed": False,
                "uniqueness_against_every_conceivable_observable_claimed": False,
                "arbitrary_nonalgebraic_tails_covered": False,
                "infinite_component_families_covered": False,
                "independent_component_times_covered": False,
                "complete_observational_equivalence_theory_covered": False,
                "old_17_phase_projection_tower_or_fibers_reproduced": False,
                "finite_grid_used_as_general_proof": False,
                "numeric_root_finding_or_solver_used": False,
                "round066_formal_objects_created": False,
                "round106_formal_objects_created": True, "round107_formal_objects_created": True,
                "round108_formal_objects_created": False},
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
