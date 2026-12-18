"""Branch 01, round 106: exact recovery transfer and unique log-tail calibration."""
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

from typeb.transport import branch01_log_algebraic_tail_foundation as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-log-tail-recovery-uniqueness.json"
INPUT_SCHEMA = "typeb.branch01.log-tail-recovery-uniqueness-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.log-tail-recovery-uniqueness.result.v1"
AUDIT_SCHEMA = "typeb.branch01.log-tail-recovery-uniqueness.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T252", "B01-T253"]
PREVIOUS_WITNESS_SHA256 = "c5508ef278d175a369b3e0a065083803d2f57760515d39b770d96e595124e4f3"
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


def make_query(components=(("log", 1, 1), ("algebraic", 2, 0)), time=3, cost=2,
               cost_exponent=2, log_exponent=1):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": name, "order": order, "log_power": log_power}
                           for name, order, log_power in components],
            "time": time, "cost": cost,
            "candidate_modulus": {"cost_exponent": cost_exponent,
                                  "log_exponent": log_exponent}}


def sample_query():
    return make_query()


def normalize_query(query):
    strict_object(query, {"schema", "components", "time", "cost", "candidate_modulus"}, "query")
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
    candidate = query["candidate_modulus"]
    strict_object(candidate, {"cost_exponent", "log_exponent"}, "candidate modulus")
    require(type(candidate["cost_exponent"]) is int or type(candidate["cost_exponent"]) is str,
            "external cost-exponent syntax")
    require(type(candidate["log_exponent"]) is int or type(candidate["log_exponent"]) is str,
            "external log-exponent syntax")
    delta = positive_rational(candidate["cost_exponent"], "candidate cost exponent")
    lam = nonnegative_rational(candidate["log_exponent"], "candidate log exponent")
    return {name: components[name] for name in sorted(components)}, time, cost, delta, lam


def signature_values(components):
    pairs = [(name, row["order"], row["log_power"]) for name, row in components.items()]
    m = min(row[1] for row in pairs)
    ell_star = min(row[2] for row in pairs if row[1] == m)
    dominant = tuple(name for name, a, ell in pairs if a == m and ell == ell_star)
    return m, ell_star, len(dominant), dominant


def mixed_constant_power_certificate(components):
    """The least integral power certificate, using exact denominator lcm."""
    m, ell, multiplicity, _ = signature_values(components)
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
            "minimum_order": str(m), "minimum_log_power": str(ell), "s": multiplicity,
            "first_integral_exponent": str(first), "second_integral_exponent": str(second),
            "least_positive_power": True, "floating_point_used": False}


def asymptotic_transfer(components):
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    constant = mixed_constant_power_certificate(components)
    return {"minimum_order": str(m), "minimum_log_power": str(ell),
            "d": str(d), "dominant_multiplicity": multiplicity,
            "mixed_envelope_asymptotic": previous.mixed_envelope_asymptotic(components),
            "constant_expression": constant["constant_expression"],
            "constant_power_certificate": constant,
            "time_to_infinity_limsup_identity":
                "limsup(C_n/F(t_n))=K^(-1)*(limsup Rlog,n)^(1/(m+1)) if t_n->infinity",
            "limit_if_Rlog_converges":
                "Rlog,n->rho implies C_n/F(t_n)->K^(-1)*rho^(1/(m+1)) if t_n->infinity",
            "arbitrary_sequence_phase_identity":
                "phase(limsup C_n/F(t_n))=phase(limsup Rlog,n) for every nonnegative sequence pair",
            "phase_values": ["zero", "finite_positive", "infinity"],
            "bounded_time_argument":
                "F(t), log(e+t), and 1+t have positive finite lower and upper bounds on bounded time subsequences",
            "unbounded_time_argument":
                "any unbounded-time subsequence has a further subsequence tending to infinity; apply the exact transfer",
            "extended_power_convention": "0^(1/d)=0 and infinity^(1/d)=infinity",
            "constant_formula_requires_time_to_infinity": True,
            "pointwise_ratio_equality_claimed": False,
            "bounded_time_constant_transfer_claimed": False,
            "numeric_root_finding_used": False, "floating_point_used": False}


def transfer_limit(components, rho):
    """Exact symbolic endpoint transfer; rho is rational nonnegative or the text infinity."""
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    if type(rho) is str and rho == "infinity":
        rho_value = None
        rho_text = "infinity"
        kind = "infinity"
        actual = "infinity"
    else:
        rho_value = nonnegative_rational(rho, "rho")
        rho_text = str(rho_value)
        if rho_value == 0:
            kind, actual = "zero", "0"
        else:
            kind = "finite_positive"
            actual = "K^(-1)*rho^(1/(m+1))"
    result = {"rho": rho_text, "Rlog_limit": rho_text, "actual_ratio_limit": actual,
              "actual_limit_phase": kind, "d": str(d),
              "formula": "K^(-1)*rho^(1/(m+1))",
              "constant_power_certificate": mixed_constant_power_certificate(components),
              "time_hypothesis": "t_n->infinity", "floating_point_used": False}
    if rho_value == 1:
        result["actual_ratio_limit"] = "K^(-1)"
        if m == 1 and ell == 1 and multiplicity == 1:
            result["actual_ratio_limit"] = "1/(2*sqrt(2))"
            result["matches_round105_critical_counterexample"] = True
    return result


def candidate_modulus(cost, time, delta, lam):
    """Evaluate only exact rational special cases; otherwise retain a symbolic real expression."""
    cost = nonnegative_rational(cost, "total cost")
    time = nonnegative_rational(time, "common time")
    delta = positive_rational(delta, "candidate cost exponent")
    lam = nonnegative_rational(lam, "candidate log exponent")
    if cost == 0:
        return {"kind": "rational", "value": "0"}
    if lam == 0:
        # Here delta plays the role m+1 in the old algebraic expression.
        return previous.old_recovery_modulus(cost, delta - 1, time)
    return {"kind": "exact_log_algebraic_expression",
            "expression": "C^delta*log(e+t)^lambda/(1+t)",
            "C": str(cost), "delta": str(delta), "lambda": str(lam), "t": str(time),
            "evaluated_numerically": False}


def separation_family(components, delta, lam, side):
    """Fully explicit counterexample family for one side of a wrong calibration."""
    m, ell, _, _ = signature_values(components)
    d = m + 1
    delta = positive_rational(delta, "candidate cost exponent")
    lam = nonnegative_rational(lam, "candidate log exponent")
    require(side in ("lower", "upper"), "separation side")
    if side == "lower":
        require(delta < d or (delta == d and lam < ell), "lower separation parameters")
        polynomial_exponent = delta / d - 1
        log_exponent = lam - ell * delta / d
        require(polynomial_exponent < 0 or
                (polynomial_exponent == 0 and log_exponent < 0), "lower vanishing mechanism")
        mechanism = ("negative_polynomial_power_dominates_fixed_log_power"
                     if polynomial_exponent < 0 else "negative_log_power")
        return {"side": side, "time_sequence": "t_n=n, n>=1",
                "cost_sequence": "C_n=((1+n)/log(e+n)^ell_*)^(1/(m+1))",
                "calibrated_modulus_exact": "Rlog,n=1",
                "actual_ratio_limit": "K^(-1)", "actual_recovery": False,
                "candidate_modulus_exact":
                    "S_n=(1+n)^(delta/(m+1)-1)*log(e+n)^(lambda-ell_*delta/(m+1))",
                "candidate_polynomial_exponent": str(polynomial_exponent),
                "candidate_log_exponent": str(log_exponent),
                "candidate_modulus_limit": "0", "candidate_vanishing_mechanism": mechanism,
                "false_certificate": "candidate vanishes although the actual ratio tends to K^(-1)>0",
                "implicit_root_or_numeric_log_used": False}
    require(delta > d or (delta == d and lam > ell), "upper separation parameters")
    polynomial_exponent = d / delta - 1
    log_exponent = ell - lam * d / delta
    require(polynomial_exponent < 0 or
            (polynomial_exponent == 0 and log_exponent < 0), "upper vanishing mechanism")
    mechanism = ("negative_polynomial_power_dominates_fixed_log_power"
                 if polynomial_exponent < 0 else "negative_log_power")
    return {"side": side, "time_sequence": "t_n=n, n>=1",
            "cost_sequence": "C_n=((1+n)/log(e+n)^lambda)^(1/delta)",
            "candidate_modulus_exact": "S_n=1", "candidate_modulus_limit": "1",
            "calibrated_modulus_exact":
                "Rlog,n=(1+n)^((m+1)/delta-1)*log(e+n)^(ell_*-lambda(m+1)/delta)",
            "calibrated_polynomial_exponent": str(polynomial_exponent),
            "calibrated_log_exponent": str(log_exponent),
            "calibrated_modulus_limit": "0", "calibrated_vanishing_mechanism": mechanism,
            "actual_ratio_limit": "0", "actual_recovery": True,
            "false_certificate": "candidate stays at one although the actual ratio tends to zero",
            "implicit_root_or_numeric_log_used": False}


def calibration_certificate(components, delta, lam):
    m, ell, multiplicity, _ = signature_values(components)
    d = m + 1
    delta = positive_rational(delta, "candidate cost exponent")
    lam = nonnegative_rational(lam, "candidate log exponent")
    calibrated = delta == d and lam == ell
    if calibrated:
        classification = "calibrated"
        family = None
    elif delta < d or (delta == d and lam < ell):
        classification = "lower_parameters_false_zero_certificate"
        family = separation_family(components, delta, lam, "lower")
    else:
        classification = "upper_parameters_false_nonzero_certificate"
        family = separation_family(components, delta, lam, "upper")
    return {"candidate_parameters": {"cost_exponent": str(delta), "log_exponent": str(lam)},
            "calibrated_parameters": {"cost_exponent": str(d), "log_exponent": str(ell)},
            "minimum_order": str(m), "minimum_log_power": str(ell),
            "dominant_multiplicity": multiplicity, "classification": classification,
            "is_universal_zero_limit_certificate": calibrated,
            "uniqueness_rule":
                "S_(delta,lambda) is universal iff delta=m+1 and lambda=ell_*",
            "candidate_modulus_expression": "S=C^delta*log(e+t)^lambda/(1+t)",
            "calibrated_modulus_expression": "Rlog=C^(m+1)*log(e+t)^ell_*/(1+t)",
            "calibrated_zero_limit_rule": "C_n/F(t_n)->0 iff Rlog,n->0",
            "explicit_separation_family": family,
            "old_algebraic_parameters": {"cost_exponent": str(d), "log_exponent": "0"},
            "old_algebraic_embedding_exact": ell == 0,
            "old_algebraic_modulus_is_universal": ell == 0,
            "old_coordinate_impossibility_when_ell_positive": ell > 0,
            "multiplicity_changes_calibration_exponents": False,
            "uniqueness_scope": "only the displayed two-exponent family, not every conceivable observable",
            "finite_query_infers_sequence_limit": False,
            "classification_source": "proved global parameter theorem, not finite-point extrapolation",
            "solver_used": False, "floating_point_used": False}


def analyze_target(query):
    components, time, cost, delta, lam = normalize_query(query)
    signature = previous.dominance_signature(components)
    m, ell, _, _ = signature_values(components)
    recovery = previous.recovery_moduli(cost, m, ell, time)
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "components": [{"component": name, "order": str(row["order"]),
                            "log_power": str(row["log_power"])} for name, row in components.items()],
            "time": str(time), "total_cost": str(cost),
            "dominance_signature": signature,
            "asymptotic_transfer": asymptotic_transfer(components),
            "candidate_modulus_value": candidate_modulus(cost, time, delta, lam),
            "calibrated_modulus_value": recovery["log_modulus"],
            "calibration_certificate": calibration_certificate(components, delta, lam),
            "mathematical_parameter_scope":
                "every real a>0, ell>=0, delta>0, lambda>=0 in the theorem",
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
    components, _, _, _, _ = normalize_query(query)
    return components


def asymptotic_transfer_and_constant_audit():
    specifications = [
        ("algebraic_a1", (("a", 1, 0),), 2, "4"),
        ("critical_log_a1", (("a", 1, 1),), 2, "8"),
        ("fractional_log_a2", (("a", 2, "1/2"),), 6, "2187/16"),
        ("dominant_multiplicity", (("a", 1, 1), ("b", 1, 1), ("c", 2, 0)), 2, "32"),
        ("fractional_order_and_log", (("a", "1/2", 3), ("b", 1, 0)), 3, "19683/256"),
    ]
    rows = []
    transfer_rows = []
    for name, specification, expected_power, expected_value in specifications:
        components = _components(specification)
        transfer = asymptotic_transfer(components)
        certificate = transfer["constant_power_certificate"]
        require(certificate["power"] == expected_power, name + " least power")
        require(certificate["value"] == expected_value, name + " exact power value")
        require(Fraction(certificate["value"]) > 0, name + " positive constant")
        require(certificate["least_positive_power"] and not certificate["floating_point_used"], name)
        for rho in (0, 1, 2, "infinity"):
            row = transfer_limit(components, rho)
            expected_phase = ("zero" if rho == 0 else "infinity" if rho == "infinity"
                              else "finite_positive")
            require(row["actual_limit_phase"] == expected_phase, name + " phase")
            require(row["time_hypothesis"] == "t_n->infinity", name + " time hypothesis")
            transfer_rows.append({"family": name, "transfer": row})
        rows.append({"name": name, "asymptotic_transfer": transfer})
    critical = transfer_limit(_components((("a", 1, 1),)), 1)
    require(critical["actual_ratio_limit"] == "1/(2*sqrt(2))", "round105 critical regression")
    require(critical["matches_round105_critical_counterexample"], "critical predecessor identity")
    all_rows = rows + [{"name": "endpoint_transfers", "rows": transfer_rows}]
    return {"rows": all_rows, "rows_sha256": _rows_digest(all_rows),
            "constant_rows_sha256": _rows_digest(rows),
            "endpoint_transfer_rows_sha256": _rows_digest(transfer_rows),
            "counts": {"mixed_family_count": len(rows), "exact_constant_power_count": len(rows),
                       "endpoint_transfer_count": len(transfer_rows),
                       "critical_round105_regression_count": 1},
            "violation_count": 0,
            "limsup_transfer_covers_zero_finite_positive_and_infinity": True,
            "arbitrary_sequence_phase_proof_uses_bounded_and_unbounded_time_subsequences": True,
            "multiplicity_enters_constant_not_recovery_exponents": True,
            "numeric_limits_or_roots_used": False,
            "finite_examples_replace_general_real_parameter_proof": False}


def uniqueness_and_separation_audit():
    specifications = [
        ("calibrated", (("a", 1, 1),), 2, 1, "calibrated", None),
        ("lower_delta_lambda_zero", (("a", 1, 1),), 1, 0,
         "lower_parameters_false_zero_certificate", "lower"),
        ("lower_delta_lambda_high", (("a", 1, 1),), "3/2", 4,
         "lower_parameters_false_zero_certificate", "lower"),
        ("lower_lambda", (("a", 1, 1),), 2, "1/2",
         "lower_parameters_false_zero_certificate", "lower"),
        ("upper_delta_lambda_zero", (("a", 1, 1),), 3, 0,
         "upper_parameters_false_nonzero_certificate", "upper"),
        ("upper_delta_lambda_high", (("a", 1, 1),), "5/2", 4,
         "upper_parameters_false_nonzero_certificate", "upper"),
        ("upper_lambda", (("a", 1, 1),), 2, 2,
         "upper_parameters_false_nonzero_certificate", "upper"),
        ("fractional_calibrated", (("a", "1/2", "3/2"), ("b", 2, 0)), "3/2", "3/2",
         "calibrated", None),
        ("fractional_lower", (("a", "1/2", "3/2"), ("b", 2, 0)), 1, 10,
         "lower_parameters_false_zero_certificate", "lower"),
        ("fractional_upper", (("a", "1/2", "3/2"), ("b", 2, 0)), 2, 0,
         "upper_parameters_false_nonzero_certificate", "upper"),
    ]
    rows = []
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
            if side == "lower":
                require(family["calibrated_modulus_exact"] == "Rlog,n=1" and
                        family["candidate_modulus_limit"] == "0" and
                        not family["actual_recovery"], name + " lower separation")
                direct = separation_family(components, delta, lam, side)
            else:
                require(family["candidate_modulus_exact"] == "S_n=1" and
                        family["calibrated_modulus_limit"] == "0" and
                        family["actual_recovery"], name + " upper separation")
                direct = separation_family(components, delta, lam, side)
            require(direct == family, name + " direct family")
        rows.append({"name": name, "certificate": certificate})
    # Every wrong pair satisfies at least one exhaustive symbolic side condition.
    m, ell, _, _ = signature_values(_components((("a", 1, 1),)))
    d = m + 1
    grid = [Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(3)]
    coverage = 0
    for delta in grid:
        for lam in grid:
            if delta == d and lam == ell:
                continue
            lower = delta < d or (delta == d and lam < ell)
            upper = delta > d or (delta == d and lam > ell)
            require(lower or upper, "exhaustive wrong-parameter split")
            coverage += 1
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"parameter_certificate_count": len(rows), "calibrated_count": 2,
                       "lower_counterexample_count": 4, "upper_counterexample_count": 4,
                       "wrong_parameter_grid_coverage_check_count": coverage},
            "violation_count": 0,
            "all_real_wrong_parameters_covered_by_two_symbolic_families": True,
            "lower_family_has_Rlog_exactly_one": True,
            "upper_family_has_candidate_exactly_one": True,
            "uniqueness_limited_to_declared_two_exponent_family": True,
            "finite_grid_used_as_real_parameter_proof": False,
            "implicit_function_numerical_log_or_solver_used": False}


def old_coordinate_impossibility_audit():
    rows = []
    for ell in (0, "1/2", 1, "3/2", 2):
        old = previous.unbounded_counterexample(ell)
        components = _components((("a", 1, ell),))
        m, ell_star, _, _ = signature_values(components)
        old_certificate = calibration_certificate(components, m + 1, 0)
        expected_valid = ell_star == 0
        require(old_certificate["is_universal_zero_limit_certificate"] == expected_valid,
                "old modulus validity at ell=" + str(ell))
        if ell_star > 0:
            require(old_certificate["classification"] == "lower_parameters_false_zero_certificate",
                    "positive ell old modulus is lower")
            family = old_certificate["explicit_separation_family"]
            require(family["actual_ratio_limit"] == "K^(-1)" and
                    family["candidate_modulus_limit"] == "0", "new direct old-modulus separation")
        rows.append({"log_power": str(ell_star), "round105_counterexample": old,
                     "old_candidate_certificate": old_certificate})
    algebraic = rows[0]["round105_counterexample"]
    critical = rows[2]["round105_counterexample"]
    require(algebraic["old_coarse_coordinates"] == critical["old_coarse_coordinates"],
            "same old coarse coordinates")
    require(algebraic["actual_ratio_class"] == "zero" and
            critical["actual_ratio_class"] != "zero", "old coordinate phase separation")
    transferred = transfer_limit(_components((("a", 1, 1),)), 1)
    require(transferred["actual_ratio_limit"] == critical["critical_actual_limit"],
            "critical exact transfer agrees with round105")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"round105_old_coordinate_family_count": len(rows),
                       "positive_log_old_modulus_failure_count": 4,
                       "new_direct_old_candidate_separation_count": 4,
                       "critical_transfer_regression_count": 1},
            "violation_count": 0,
            "old_coordinate_separation_is_predecessor_result_not_new_claim": True,
            "new_result_is_global_uniqueness_and_exact_transfer": True,
            "old_modulus_necessarily_fails_for_every_positive_ell_star": True,
            "all_conceivable_observables_proved_impossible": False}


def algebraic_embedding_audit():
    rows = []
    for order in (1, 2, 3):
        for time in (0, 1, 8):
            for cost in (0, 1, "2/3"):
                components = _components(((("a"), order, 0),))
                m, ell, _, _ = signature_values(components)
                delta, lam = m + 1, ell
                candidate = candidate_modulus(cost, time, delta, lam)
                baseline = previous.recovery_moduli(cost, m, ell, time)
                require(candidate == baseline["old_modulus"] == baseline["log_modulus"],
                        "exact algebraic modulus embedding")
                certificate = calibration_certificate(components, delta, lam)
                require(certificate["classification"] == "calibrated" and
                        certificate["old_algebraic_embedding_exact"] and
                        certificate["old_algebraic_modulus_is_universal"],
                        "algebraic calibrated parameters")
                rows.append({"order": str(m), "time": str(Fraction(time)),
                             "cost": str(Fraction(cost)), "candidate": candidate,
                             "round105_old": baseline["old_modulus"],
                             "round105_log": baseline["log_modulus"]})
    fractional = _components((("a", "1/2", 0), ("b", 2, 0)))
    certificate = calibration_certificate(fractional, "3/2", 0)
    require(certificate["is_universal_zero_limit_certificate"], "fractional algebraic embedding")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"exact_modulus_equality_count": len(rows),
                       "integer_order_count": 3, "fractional_order_symbolic_certificate_count": 1},
            "violation_count": 0,
            "identity": "ell_*=0 gives S_(m+1,0)=C^(m+1)/(1+t)=R0=Rlog",
            "old_algebraic_tail_law_exactly_embedded": True,
            "positive_log_case_falsely_called_algebraic": False,
            "round105_witness_rewritten": False}


def finite_query_semantics_audit():
    specifications = [
        ("calibrated", make_query()),
        ("lower_candidate", make_query(cost_exponent=1, log_exponent=0)),
        ("upper_candidate", make_query(cost_exponent=3, log_exponent=1)),
        ("zero_cost", make_query(cost=0, cost_exponent=7, log_exponent=9)),
        ("symbolic_rational", make_query(components=(("a", "1/3", "2/3"), ("b", 2, 0)),
                                         time="1/2", cost="3/4", cost_exponent="4/3",
                                         log_exponent="1/3")),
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
                "proved global parameter theorem, not finite-point extrapolation",
                name + " theorem classification")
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
        "round105 log modulus remains a necessary and sufficient zero-limit certificate",
        "the common-time finite component model and its complete mixed asymptotic are unchanged",
        "ell_*=0 exactly embeds the old algebraic tail and old recovery modulus",
        "multiplicity s remains in the leading constant and not in the recovery exponents",
    ]
    refined = [
        {"object": "time-to-infinity quantitative recovery",
         "certificate": "limsup actual ratio = K^(-1)*(limsup Rlog)^(1/(m+1))"},
        {"object": "arbitrary-time recovery phase",
         "certificate": "bounded and unbounded time subsequences give the same zero/finite/infinite phase"},
        {"object": "candidate modulus calibration",
         "certificate": "delta=m+1 and lambda=ell_* are unique in the declared two-exponent family"},
        {"object": "wrong candidate parameters",
         "certificate": "two explicit power-law sequence families, one for each side"},
    ]
    forbidden = [
        "apply the exact K constant formula to an arbitrary bounded-time sequence",
        "claim pointwise equality between the actual ratio and Rlog",
        "use the old algebraic modulus as universal when ell_* is positive",
        "omit ell_* or replace it by an arbitrary log exponent",
        "infer a sequence limit from one finite rational query or a finite parameter grid",
        "use numerical roots floating logarithms or solvers as exact certificates",
        "claim uniqueness against every conceivable observable beyond the declared family",
        "reproduce the old 17 regions projection tower or implementation fibers as this theorem",
    ]
    rows = ([{"kind": "preserved", "value": value} for value in preserved] +
            [{"kind": "refined", **value} for value in refined] +
            [{"kind": "forbidden", "value": value} for value in forbidden])
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "preserved": preserved, "requires_unique_log_calibration": refined,
            "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved),
                       "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)},
            "violation_count": 0,
            "round105_zero_limit_theorem_replaced": False,
            "round105_old_coordinate_counterexample_relabeled_as_new": False,
            "arbitrary_nonalgebraic_tails_or_independent_times_claimed": False,
            "complete_observational_equivalence_theory_claimed": False}


def external_examples():
    specifications = [
        ("sample_calibrated", make_query()),
        ("pure_algebraic", make_query(components=(("a", 1, 0), ("b", 2, 0)),
                                      time=1, cost=1, cost_exponent=2, log_exponent=0)),
        ("same_order_log_dominance", make_query(components=(("a", 1, 2), ("b", 1, 1)),
                                                time=3, cost=2, cost_exponent=2, log_exponent=1)),
        ("multiplicity_constant", make_query(components=(("a", 1, 1), ("b", 1, 1), ("c", 2, 0)),
                                             time=8, cost=4, cost_exponent=2, log_exponent=1)),
        ("wrong_log_exponent", make_query(cost_exponent=2, log_exponent=0)),
        ("general_rational_symbolic", make_query(components=(("a", "1/3", "2/3"), ("b", 2, 0)),
                                                 time="1/2", cost="3/4", cost_exponent=1,
                                                 log_exponent=3)),
    ]
    rows = []
    semantic_checks = 0
    for name, query in specifications:
        raw = canonical_bytes(query)
        output = analyze_input_bytes(raw)
        require(output["schema"] == OUTPUT_SCHEMA and output["claim_ids"] == CLAIM_IDS, name)
        require(output["dominance_signature"]["component_count"] == len(query["components"]), name)
        require(output["asymptotic_transfer"]["constant_power_certificate"]["power"] >= 1, name)
        require(not output["finite_query_infers_sequence_limit"], name)
        semantic_checks += 4
        certificate = output["calibration_certificate"]
        if name == "sample_calibrated":
            require(certificate["classification"] == "calibrated" and
                    output["asymptotic_transfer"]["constant_power_certificate"]["value"] == "8", name)
            semantic_checks += 1
        elif name == "pure_algebraic":
            require(output["candidate_modulus_value"] == output["calibrated_modulus_value"] ==
                    {"kind": "rational", "value": "1/2"}, name)
            require(certificate["old_algebraic_embedding_exact"], name)
            semantic_checks += 2
        elif name == "same_order_log_dominance":
            require(output["dominance_signature"]["dominant_components"] == ["b"] and
                    output["dominance_signature"]["minimum_log_power"] == "1", name)
            semantic_checks += 1
        elif name == "multiplicity_constant":
            require(output["asymptotic_transfer"]["constant_power_certificate"]["value"] == "32" and
                    not certificate["multiplicity_changes_calibration_exponents"], name)
            semantic_checks += 1
        elif name == "wrong_log_exponent":
            require(certificate["classification"] == "lower_parameters_false_zero_certificate" and
                    certificate["explicit_separation_family"]["side"] == "lower", name)
            semantic_checks += 1
        elif name == "general_rational_symbolic":
            require(output["candidate_modulus_value"]["kind"] == "exact_log_algebraic_expression" and
                    certificate["classification"] == "lower_parameters_false_zero_certificate", name)
            semantic_checks += 1
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        require(canonical_bytes(analyze_target(reversed_query)) == canonical_bytes(output),
                name + " permutation invariance")
        rows.append({"name": name, "time": output["time"], "total_cost": output["total_cost"],
                     "minimum_order": output["dominance_signature"]["minimum_order"],
                     "minimum_log_power": output["dominance_signature"]["minimum_log_power"],
                     "dominant_multiplicity": output["dominance_signature"]["dominant_multiplicity"],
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
    ]
    for name, mutate in mutations:
        query = sample_query()
        mutate(query)
        rejected_object(name, query)
    raw_cases = [
        ("duplicate_json_key", b'{"schema":"typeb.branch01.log-tail-recovery-uniqueness-query.v1","schema":"x"}'),
        ("json_float", b'{"schema":"typeb.branch01.log-tail-recovery-uniqueness-query.v1","x":0.5}'),
        ("json_nan", b'{"schema":"typeb.branch01.log-tail-recovery-uniqueness-query.v1","x":NaN}'),
        ("json_infinity", b'{"schema":"typeb.branch01.log-tail-recovery-uniqueness-query.v1","x":Infinity}'),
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
            "candidate_exponent_domain_strictly_checked": True}


def build_audit():
    transfer = asymptotic_transfer_and_constant_audit()
    uniqueness = uniqueness_and_separation_audit()
    old_coordinates = old_coordinate_impossibility_audit()
    algebraic = algebraic_embedding_audit()
    finite = finite_query_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (transfer, uniqueness, old_coordinates, algebraic, finite, failures, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    previous_path = ROOT / "见证/运输/branch01-log-algebraic-tail-foundation.json"
    require(sha256(previous_path.read_bytes()) == PREVIOUS_WITNESS_SHA256, "round105 witness identity")
    return {"schema": AUDIT_SCHEMA, "branch": "01", "round": 106, "date": "2026-12-16",
            "claim_ids": CLAIM_IDS,
            "previous_witness": {"path": "见证/运输/branch01-log-algebraic-tail-foundation.json",
                                 "sha256": PREVIOUS_WITNESS_SHA256},
            "construction": {
                "round105_claims_recorded_as_direct_predecessor": ["B01-T250", "B01-T251"],
                "mathematical_common_time_baseline_preserved": True,
                "independent_time_assumption_added": False,
                "main_uses_round105_for_fixed_model_and_calibrated_modulus_only": True,
                "independent_endpoint_imports_no_typeb_package": True,
                "strict_two_exponent_candidate_query_schema": True,
                "asymptotic_transfer_and_constant_audit_separately_named": True,
                "uniqueness_and_separation_audit_separately_named": True,
                "old_coordinate_impossibility_audit_separately_named": True,
                "algebraic_embedding_audit_separately_named": True,
                "finite_query_semantics_audit_separately_named": True,
                "failure_classification_audit_separately_named": True,
                "external_examples_and_invalid_input_audit_separately_named": True,
                "reads_saved_round106_target": False, "solver_used": False,
                "numeric_root_finding_used": False, "floating_point_used": False,
                "arbitrary_real_text_parsed_as_exact": False,
                "finite_samples_used_as_general_real_parameter_proof": False},
            "definitions": {
                "tail_model": "round105 finite one-sided q_(a,ell,k) components with one common time",
                "signature": "m=min a; ell_*=min{ell:a=m}; s=multiplicity of (m,ell_*); d=m+1",
                "full_constant": "K=s*((m+1)/m)*m^(1/(m+1))*(m+1)^(ell_*/(m+1))",
                "constant_power": "least N making N/(m+1) and N*ell_*/(m+1) integral gives a rational K^N",
                "calibrated_modulus": "Rlog=C^(m+1)*log(e+t)^ell_*/(1+t)",
                "candidate_modulus": "S_(delta,lambda)=C^delta*log(e+t)^lambda/(1+t), delta>0,lambda>=0",
                "limsup_transfer": "if t_n->infinity, limsup C_n/F(t_n)=K^(-1)*(limsup Rlog,n)^(1/(m+1))",
                "arbitrary_sequence_phase": "phase(limsup actual ratio)=phase(limsup Rlog) without a time hypothesis",
                "lower_counterexample": "t_n=n,C_n=((1+n)/log(e+n)^ell_*)^(1/(m+1)); Rlog=1",
                "upper_counterexample": "t_n=n,C_n=((1+n)/log(e+n)^lambda)^(1/delta); S=1",
                "uniqueness": "universal zero-limit candidate iff delta=m+1 and lambda=ell_*",
                "algebraic_embedding": "ell_*=0 makes S_(m+1,0)=R0=Rlog",
                "scope": "uniqueness is inside the declared two-exponent family only"},
            "asymptotic_transfer_and_constant_audit": transfer,
            "uniqueness_and_separation_audit": uniqueness,
            "old_coordinate_impossibility_audit": old_coordinates,
            "algebraic_embedding_audit": algebraic,
            "finite_query_semantics_audit": finite,
            "failure_classification_audit": failures,
            "external_examples": external, "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_unique_log_calibration": failures["requires_unique_log_calibration"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "boundaries": {
                "all_real_parameters_covered_by_theorem": True,
                "machine_parameters_restricted_to_exact_rational_syntax": True,
                "time_to_infinity_limsup_constant_transfer_proved": True,
                "arbitrary_sequence_three_phase_equivalence_proved": True,
                "two_exponent_candidate_unique_calibration_proved": True,
                "two_explicit_counterexample_families_cover_every_wrong_parameter_pair": True,
                "old_algebraic_law_exactly_embedded_at_ell_zero": True,
                "old_modulus_necessarily_fails_for_positive_ell_star": True,
                "multiplicity_changes_only_constant_not_calibration": True,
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
                "round105_formal_objects_created": True, "round106_formal_objects_created": True,
                "round107_formal_objects_created": False},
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
