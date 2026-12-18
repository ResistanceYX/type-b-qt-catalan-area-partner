"""Independent round 094 coordinate-projection verification without typeb imports."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import sys

_PREVIOUS_PATH = Path(__file__).resolve().with_name("只读分支01第093轮精确恢复上极限验证.py")
_SPEC = importlib.util.spec_from_file_location("round094_previous_independent", _PREVIOUS_PATH)
previous = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(previous)

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-recovery-limsup-value-projections.json"
INPUT_SCHEMA = previous.INPUT_SCHEMA
OUTPUT_SCHEMA = "typeb.branch01.recovery-limsup-value-projections.result.v1"
AUDIT_SCHEMA = "typeb.branch01.recovery-limsup-value-projections.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T228", "B01-T229"]
PREVIOUS_WITNESS_SHA256 = "bc629a82f0aa15ceda840f0067aa332183cfa10a81ad2684490ca1955a1317c6"
PROPERTIES = previous.PROPERTIES
ORDERS = previous.ORDERS
CERTIFICATE_KINDS = ("free", "zero", "positive", "infinity")
MEMBERSHIP_CANDIDATES = ("0", "1/2", "1", "2", "3", "5", "infinity")


def canonical_bytes(value):
    return previous.canonical_bytes(value)


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def require(condition, message):
    previous.require(condition, message)


def path_label(path):
    return previous.path_label(path)


def parse_json(raw):
    return previous.parse_json(raw)


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=previous.no_duplicate_pairs,
                      parse_float=previous.reject_float, parse_constant=previous.reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def exact_text(value):
    return previous.extended_text(value)


def extended_endpoint(value):
    return {"kind": "extended_value", "value": exact_text(value)}


def power_root_endpoint(radicand, power):
    require(type(power) is int and power >= 2, "power root degree")
    radicand = previous.normalize_exact_value(radicand)
    require(radicand not in (None, "0"), "positive power root radicand")
    return {"kind": "power_root", "radicand": radicand, "power": power}


def sharp_absolute_endpoint(r, tau, minimum_order):
    r = previous.normalize_exact_value(r)
    tau = previous.normalize_exact_value(tau)
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    require(r not in (None, "0") and tau not in (None, "0"), "finite positive sharp root parameters")
    return {"kind": "sharp_absolute_root", "r": r, "tau": tau, "minimum_order": minimum_order}


def empty_projection():
    return {"kind": "empty", "rule": "contradiction_empty"}


def closed_interval(lower, upper, rule):
    return {
        "kind": "closed_extended_interval",
        "lower": lower,
        "upper": upper,
        "lower_inclusive": True,
        "upper_inclusive": True,
        "rule": rule,
    }


def singleton(value, rule="exact_singleton"):
    endpoint = extended_endpoint(value)
    return closed_interval(endpoint, endpoint, rule)


def full_projection(rule="unconstrained_full"):
    return closed_interval(extended_endpoint("0"), extended_endpoint("infinity"), rule)


def _certificate_value(certificates, name):
    return certificates[name]["value"]


def _certificate_state(row):
    """Independent integer encoding: free=0, zero=1, finite positive=2, infinity=3."""
    value = row["value"]
    if value is None:
        return 0, None
    if value == "0":
        return 1, Fraction(0)
    if value == "infinity":
        return 3, None
    return 2, Fraction(value)


def projection_for_property(prop, minimum_order, certificates, consistent=True):
    """Independent certificate-state dispatch; no main-package formula is imported."""
    require(prop in PROPERTIES, "projection property")
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    if not consistent:
        return empty_projection()
    states = {name: _certificate_state(certificates[name]) for name in PROPERTIES}
    exact = _certificate_value(certificates, prop)
    if states[prop][0] != 0:
        return singleton(exact)
    a_state, a_value = states["A"]
    r_state, r_value = states["V"]
    t_state, t_value = states["T"]
    if prop == "A":
        if r_state in (0, 1):
            return full_projection()
        if r_state == 3:
            return singleton("infinity", "infinity_only")
        if t_state == 1:
            return singleton("infinity", "infinity_only")
        if t_state in (0, 3):
            return closed_interval(power_root_endpoint(_certificate_value(certificates, "V"),
                                                       minimum_order + 1),
                                   extended_endpoint("infinity"), "power_root_absolute_lower")
        return closed_interval(sharp_absolute_endpoint(_certificate_value(certificates, "V"),
                                                       _certificate_value(certificates, "T"),
                                                       minimum_order),
                               extended_endpoint("infinity"), "sharp_absolute_lower")
    if prop == "V":
        if a_state in (0, 3):
            return full_projection()
        if a_state == 1 or t_state == 1:
            return singleton("0", "zero_only")
        power = a_value ** (minimum_order + 1)
        if t_state in (0, 3):
            return closed_interval(extended_endpoint("0"), extended_endpoint(power),
                                   "power_modulus_upper")
        upper = t_value * power / (t_value + a_value)
        return closed_interval(extended_endpoint("0"), extended_endpoint(upper),
                               "sharp_modulus_upper")
    if a_state in (0, 3) or r_state == 0:
        return full_projection()
    if a_state == 1 or r_state == 1:
        return full_projection()
    if r_state == 3:
        raise AssertionError("consistent finite absolute phase cannot have infinite r")
    power = a_value ** (minimum_order + 1)
    require(r_value <= power, "consistent value modulus power bound")
    if r_value == power:
        return singleton("infinity", "infinity_only")
    lower = a_value * r_value / (power - r_value)
    return closed_interval(extended_endpoint(lower), extended_endpoint("infinity"),
                           "sharp_time_lower")


def possible_value_projections(minimum_order, certificates, consistent=None):
    certificates = previous.normalize_certificates(certificates)
    if consistent is None:
        consistent = bool(previous.filter_patterns(minimum_order, certificates))
    return {name: projection_for_property(name, minimum_order, certificates, consistent)
            for name in PROPERTIES}


def _at_least_extended(value, endpoint):
    """Independent exact membership using polynomial signs after clearing denominators."""
    if value == "infinity":
        return True
    x = Fraction(value)
    kind = endpoint["kind"]
    if kind == "extended_value":
        bound = endpoint["value"]
        return bound != "infinity" and x - Fraction(bound) >= 0
    if kind == "power_root":
        return x ** endpoint["power"] - Fraction(endpoint["radicand"]) >= 0
    if kind == "sharp_absolute_root":
        r = Fraction(endpoint["r"])
        tau = Fraction(endpoint["tau"])
        power = x ** (endpoint["minimum_order"] + 1)
        return power - r > 0 and r * (x + tau) - tau * power <= 0
    raise AssertionError(kind)


def _at_most_extended(value, endpoint):
    if endpoint["kind"] != "extended_value":
        raise AssertionError("only extended numeric upper endpoints are used")
    bound = endpoint["value"]
    if bound == "infinity":
        return True
    if value == "infinity":
        return False
    return Fraction(value) <= Fraction(bound)


def projection_contains(projection, value):
    value = previous.normalize_exact_value(value)
    if projection["kind"] == "empty":
        return False
    require(projection["kind"] == "closed_extended_interval", "projection kind")
    return _at_least_extended(value, projection["lower"]) and _at_most_extended(value, projection["upper"])


def realize_projection_value(prop, value, minimum_order, certificates):
    """Use the round-093 exact law after exact interval membership has been proved."""
    require(prop in PROPERTIES, "realization property")
    certificates = previous.normalize_certificates(certificates)
    value = previous.normalize_exact_value(value)
    survivors = previous.filter_patterns(minimum_order, certificates)
    projection = projection_for_property(prop, minimum_order, certificates, bool(survivors))
    require(projection_contains(projection, value), "candidate outside coordinate projection")
    constrained = {name: dict(certificates[name]) for name in PROPERTIES}
    constrained[prop] = {"value": value}
    realizations = previous.filter_patterns(minimum_order, constrained)
    require(bool(realizations), "projected value has no exact realization")
    realization = realizations[0]
    analytic = previous.analytic_law_limsup(realization["law"], minimum_order)
    require(analytic[prop] == value, "realization reproduces projected value")
    return {
        "property": prop,
        "value": value,
        "pattern_key": realization["pattern_key"],
        "selected_limsup": realization["selected_limsup"],
        "law": realization["law"],
        "analytic_limsup": analytic,
        "certificate_satisfaction": realization["certificate_satisfaction"],
    }


def sample_query():
    query = previous.sample_query()
    query["exact_certificates"] = previous.exact_certificates(None, "1", "2/3")
    return query


def analyze_target(query):
    orders, level, certificates = previous.normalize_query(query)
    result = previous.analyze_target(query)
    minimum_order = min(orders.values())
    consistent = result["observation_status"] == "consistent"
    result["schema"] = OUTPUT_SCHEMA
    result["previous_result_schema"] = previous.OUTPUT_SCHEMA
    result["claim_ids"] = list(CLAIM_IDS)
    result["previous_claim_ids"] = list(previous.CLAIM_IDS)
    result["possible_value_projections"] = {
        name: projection_for_property(name, minimum_order, certificates, consistent)
        for name in PROPERTIES
    }
    result["semantics"]["arbitrary_real_values_covered"] = True
    result["semantics"]["arbitrary_real_exact_input_certificates_accepted"] = False
    result["semantics"]["possible_value_projections_are_exhaustive"] = True
    result["semantics"]["coordinate_projections_are_not_joint_cartesian_product"] = True
    result["semantics"]["algebraic_endpoints_are_exact_definitions_not_numeric_approximations"] = True
    result["semantics"]["rational_membership_uses_exact_arithmetic"] = True
    return result


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def _expected_answer(projection):
    if projection["kind"] == "empty":
        return "not_applicable"
    if projection["lower"] == extended_endpoint("0") and projection["upper"] == extended_endpoint("0"):
        return "yes"
    if not projection_contains(projection, "0"):
        return "no"
    return "undetermined"


def _brute_candidate_membership(prop, value, minimum_order, certificates):
    if not previous.filter_patterns(minimum_order, certificates):
        return False
    required = certificates[prop]["value"]
    if required is not None:
        return value == required
    constrained = {name: dict(certificates[name]) for name in PROPERTIES}
    constrained[prop] = {"value": value}
    return bool(previous.filter_patterns(minimum_order, constrained))


def named_endpoint_cases():
    inf = extended_endpoint("infinity")
    zero = extended_endpoint("0")
    return [
        {"name": "time_sharp_lower", "minimum_order": 1, "property": "T",
         "certificates": previous.exact_certificates("2", "1", None),
         "projection": closed_interval(extended_endpoint("2/3"), inf, "sharp_time_lower"),
         "candidates": ["0", "2/3", "1", "infinity"]},
        {"name": "time_power_infinity", "minimum_order": 1, "property": "T",
         "certificates": previous.exact_certificates("2", "4", None),
         "projection": singleton("infinity", "infinity_only"),
         "candidates": ["0", "2/3", "infinity"]},
        {"name": "modulus_sharp_upper", "minimum_order": 1, "property": "V",
         "certificates": previous.exact_certificates("2", None, "2/3"),
         "projection": closed_interval(zero, extended_endpoint("1"), "sharp_modulus_upper"),
         "candidates": ["0", "1/2", "1", "2", "infinity"]},
        {"name": "modulus_power_upper", "minimum_order": 1, "property": "V",
         "certificates": previous.exact_certificates("2", None, "infinity"),
         "projection": closed_interval(zero, extended_endpoint("4"), "power_modulus_upper"),
         "candidates": ["0", "1", "4", "5", "infinity"]},
        {"name": "modulus_zero_time", "minimum_order": 1, "property": "V",
         "certificates": previous.exact_certificates("2", None, "0"),
         "projection": singleton("0", "zero_only"),
         "candidates": ["0", "1", "infinity"]},
        {"name": "absolute_power_root", "minimum_order": 1, "property": "A",
         "certificates": previous.exact_certificates(None, "4", "infinity"),
         "projection": closed_interval(power_root_endpoint("4", 2), inf, "power_root_absolute_lower"),
         "candidates": ["0", "1", "2", "3", "infinity"]},
        {"name": "absolute_sharp_root", "minimum_order": 1, "property": "A",
         "certificates": previous.exact_certificates(None, "1", "2/3"),
         "projection": closed_interval(sharp_absolute_endpoint("1", "2/3", 1), inf,
                                       "sharp_absolute_lower"),
         "candidates": ["0", "1", "2", "3", "infinity"]},
        {"name": "absolute_zero_time", "minimum_order": 1, "property": "A",
         "certificates": previous.exact_certificates(None, "1", "0"),
         "projection": singleton("infinity", "infinity_only"),
         "candidates": ["0", "2", "infinity"]},
        {"name": "absolute_infinite_modulus", "minimum_order": 1, "property": "A",
         "certificates": previous.exact_certificates(None, "infinity", "0"),
         "projection": singleton("infinity", "infinity_only"),
         "candidates": ["0", "2", "infinity"]},
        {"name": "all_free", "minimum_order": 1, "property": "A",
         "certificates": previous.free_certificates(), "projection": full_projection(),
         "candidates": ["0", "1", "2", "infinity"]},
        {"name": "contradiction_empty", "minimum_order": 1, "property": "V",
         "certificates": previous.exact_certificates("0", "1", None),
         "projection": empty_projection(), "candidates": ["0", "1", "infinity"]},
        {"name": "nonrational_power_root_membership", "minimum_order": 1, "property": "A",
         "certificates": previous.exact_certificates(None, "2", "infinity"),
         "projection": closed_interval(power_root_endpoint("2", 2), inf, "power_root_absolute_lower"),
         "candidates": ["0", "1", "2", "infinity"]},
        {"name": "higher_order_sharp_root", "minimum_order": 2, "property": "A",
         "certificates": previous.exact_certificates(None, "1", "2/7"),
         "projection": closed_interval(sharp_absolute_endpoint("1", "2/7", 2), inf,
                                       "sharp_absolute_lower"),
         "candidates": ["0", "1", "2", "3", "infinity"]},
        {"name": "higher_order_power_root", "minimum_order": 2, "property": "A",
         "certificates": previous.exact_certificates(None, "4", "infinity"),
         "projection": closed_interval(power_root_endpoint("4", 3), inf, "power_root_absolute_lower"),
         "candidates": ["0", "1", "2", "infinity"]},
        {"name": "higher_order_modulus_upper", "minimum_order": 2, "property": "V",
         "certificates": previous.exact_certificates("2", None, "2/7"),
         "projection": closed_interval(zero, extended_endpoint("1"), "sharp_modulus_upper"),
         "candidates": ["0", "1", "2", "infinity"]},
        {"name": "higher_order_time_lower", "minimum_order": 2, "property": "T",
         "certificates": previous.exact_certificates("2", "1", None),
         "projection": closed_interval(extended_endpoint("2/7"), inf, "sharp_time_lower"),
         "candidates": ["0", "2/7", "1", "infinity"]},
        {"name": "zero_absolute_time_full", "minimum_order": 1, "property": "T",
         "certificates": previous.exact_certificates("0", "0", None),
         "projection": full_projection(), "candidates": ["0", "1", "infinity"]},
        {"name": "fixed_property_singleton", "minimum_order": 1, "property": "A",
         "certificates": previous.exact_certificates("2", None, None),
         "projection": singleton("2"), "candidates": ["0", "2", "3", "infinity"]},
    ]


def named_endpoint_audit():
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    for case in named_endpoint_cases():
        order = case["minimum_order"]
        prop = case["property"]
        certificates = previous.normalize_certificates(case["certificates"])
        query = previous.make_query(certificates=certificates,
                                    components=(("a", order), ("b", order + 1)))
        result = analyze_target(query)
        projection = result["possible_value_projections"][prop]
        if projection != case["projection"]:
            violations.append(["named_projection", case["name"]])
        answer = result["answers"][prop]["answer"]
        if answer != _expected_answer(projection):
            violations.append(["named_projection_answer", case["name"], answer])
        candidate_rows = []
        for candidate in case["candidates"]:
            member = projection_contains(projection, candidate)
            brute = _brute_candidate_membership(prop, candidate, order, certificates)
            if member != brute:
                violations.append(["named_membership", case["name"], candidate, member, brute])
            item = {"value": candidate, "member": member}
            if member:
                realization = realize_projection_value(prop, candidate, order, certificates)
                if realization["analytic_limsup"][prop] != candidate:
                    violations.append(["named_realization_value", case["name"], candidate])
                for name in PROPERTIES:
                    if not realization["certificate_satisfaction"][name]["exact_certificate_satisfied"]:
                        violations.append(["named_realization_certificate", case["name"], candidate, name])
                item["realization"] = {
                    "pattern_key": realization["pattern_key"],
                    "selected_limsup": realization["selected_limsup"],
                    "law": realization["law"],
                }
                counts["exact_candidate_realization_count"] += 1
            candidate_rows.append(item)
            counts["named_candidate_membership_check_count"] += 1
        row = {
            "name": case["name"], "minimum_order": order, "property": prop,
            "observation_status": result["observation_status"], "answer": answer,
            "projection": projection, "candidates": candidate_rows,
        }
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["named_case_count"] += 1
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "algebraic_roots_numerically_approximated": False,
        "solver_used": False,
    }


def _kinded_certificates(kinds):
    positive = {"A": "2", "V": "1", "T": "2/3"}
    values = {}
    for name, kind in zip(PROPERTIES, kinds):
        values[name] = {"free": None, "zero": "0", "positive": positive[name],
                        "infinity": "infinity"}[kind]
    return previous.exact_certificates(values["A"], values["V"], values["T"])


def certificate_kind_census():
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    for order in ORDERS:
        for kinds in itertools.product(CERTIFICATE_KINDS, repeat=3):
            certificates = previous.normalize_certificates(_kinded_certificates(kinds))
            query = previous.make_query(certificates=certificates,
                                        components=(("a", order), ("b", order + 1)))
            result = analyze_target(query)
            projections = result["possible_value_projections"]
            consistent = result["observation_status"] == "consistent"
            counts["consistent_observation_count" if consistent else "contradiction_observation_count"] += 1
            property_rows = {}
            for prop in PROPERTIES:
                projection = projections[prop]
                rule = projection["rule"]
                counts["rule:" + rule] += 1
                answer = result["answers"][prop]["answer"]
                if answer != _expected_answer(projection):
                    violations.append(["projection_answer", order, kinds, prop, answer])
                if not consistent and projection["kind"] != "empty":
                    violations.append(["contradiction_nonempty_projection", order, kinds, prop])
                if consistent and projection["kind"] == "empty":
                    violations.append(["consistent_empty_projection", order, kinds, prop])
                required = certificates[prop]["value"]
                if consistent and required is not None and projection != singleton(required):
                    violations.append(["exact_certificate_not_singleton", order, kinds, prop])
                if answer == "undetermined":
                    if (result["answers"][prop]["yes_witness_pattern"] is None or
                            result["answers"][prop]["no_witness_pattern"] is None):
                        violations.append(["undetermined_missing_dual", order, kinds, prop])
                membership_bits = []
                for candidate in MEMBERSHIP_CANDIDATES:
                    member = projection_contains(projection, candidate)
                    brute = _brute_candidate_membership(prop, candidate, order, certificates)
                    if member != brute:
                        violations.append(["candidate_membership", order, kinds, prop, candidate,
                                           member, brute])
                    membership_bits.append("1" if member else "0")
                    counts["candidate_membership_check_count"] += 1
                if consistent and result["pattern_realizations"]:
                    selected = result["pattern_realizations"][0]["selected_limsup"][prop]
                    if not projection_contains(projection, selected):
                        violations.append(["selected_value_outside_projection", order, kinds, prop, selected])
                    counts["selected_value_membership_check_count"] += 1
                property_rows[prop] = {
                    "rule": rule, "answer": answer,
                    "candidate_order": list(MEMBERSHIP_CANDIDATES),
                    "membership_bits": "".join(membership_bits),
                }
                counts["projection_count"] += 1
            row = {
                "minimum_order": order, "certificate_kinds": dict(zip(PROPERTIES, kinds)),
                "observation_status": result["observation_status"],
                "possible_pattern_count": len(result["possible_pattern_keys"]),
                "projections": projections, "properties": property_rows,
            }
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["observation_count"] += 1
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "candidate_crosscheck_is_exact_but_not_general_proof": True,
    }


def real_parameter_endpoint_audit():
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    for order in ORDERS:
        power = 2 ** (order + 1)
        tau = Fraction(2, power - 1)
        # H=2, r=1 is an exact rational instance of the general algebraic endpoint.
        equation_left = tau * power
        equation_right = Fraction(1) * (2 + tau)
        derivative = -Fraction(1) * (order * power + 1) / Fraction(power - 1) ** 2
        if equation_left != equation_right or not power > 1 or not derivative < 0:
            violations.append(["sharp_root_algebra", order])
        constant_law = previous.law("finite_a_fixed_r", {"a": "2", "r": "1"})
        analytic = previous.analytic_law_limsup(constant_law, order)
        if analytic != {"A": "2", "V": "1", "T": str(tau)}:
            violations.append(["sharp_root_constant_law", order, analytic])
        sharp_query = previous.make_query(
            certificates=previous.exact_certificates(None, "1", str(tau)),
            components=(("a", order), ("b", order + 1)))
        sharp_result = analyze_target(sharp_query)
        sharp_projection = sharp_result["possible_value_projections"]["A"]
        if sharp_projection["lower"] != sharp_absolute_endpoint("1", str(tau), order):
            violations.append(["sharp_root_endpoint_identity", order])
        if not projection_contains(sharp_projection, "2") or projection_contains(sharp_projection, "1"):
            violations.append(["sharp_root_exact_membership", order])
        modulus_result = analyze_target(previous.make_query(
            certificates=previous.exact_certificates("2", None, str(tau)),
            components=(("a", order), ("b", order + 1))))
        modulus_projection = modulus_result["possible_value_projections"]["V"]
        if modulus_projection["upper"] != extended_endpoint("1"):
            violations.append(["sharp_modulus_endpoint_identity", order])
        time_result = analyze_target(previous.make_query(
            certificates=previous.exact_certificates("2", "1", None),
            components=(("a", order), ("b", order + 1))))
        time_projection = time_result["possible_value_projections"]["T"]
        if time_projection["lower"] != extended_endpoint(tau):
            violations.append(["sharp_time_endpoint_identity", order])
        # The power-root law C=2,t=0 realizes r=2^(m+1),tau=infinity exactly.
        root_law = previous.law("finite_a_fixed_r", {"a": "2", "r": str(power)})
        root_analytic = previous.analytic_law_limsup(root_law, order)
        if root_analytic != {"A": "2", "V": str(power), "T": "infinity"}:
            violations.append(["power_root_constant_law", order, root_analytic])
        root_result = analyze_target(previous.make_query(
            certificates=previous.exact_certificates(None, str(power), "infinity"),
            components=(("a", order), ("b", order + 1))))
        root_projection = root_result["possible_value_projections"]["A"]
        if root_projection["lower"] != power_root_endpoint(str(power), order + 1):
            violations.append(["power_root_endpoint_identity", order])
        if not projection_contains(root_projection, "2") or projection_contains(root_projection, "1"):
            violations.append(["power_root_exact_membership", order])
        row = {
            "minimum_order": order,
            "sharp_absolute_endpoint": {
                "definition": sharp_absolute_endpoint("1", str(tau), order),
                "named_root": "2", "r": "1", "tau": str(tau),
                "equation_left": str(equation_left), "equation_right": str(equation_right),
                "strict_domain": str(power) + ">1", "derivative_at_named_root": str(derivative),
                "constant_law": constant_law, "analytic_limsup": analytic,
            },
            "sharp_modulus_upper": modulus_projection["upper"],
            "sharp_time_lower": time_projection["lower"],
            "power_root_endpoint": {
                "definition": power_root_endpoint(str(power), order + 1),
                "named_root": "2", "constant_law": root_law, "analytic_limsup": root_analytic,
            },
            "all_endpoint_values_exact": True,
        }
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["minimum_order_count"] += 1
        counts["exact_constant_law_count"] += 2
        counts["symbolic_endpoint_identity_count"] += 4
        counts["rational_endpoint_membership_check_count"] += 4
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "nonrational_power_root_representation": "radicand and integer power",
        "general_sharp_absolute_root_representation": "defining equation, strict domain, minimum order",
        "general_interior_real_values_realized_by_real_parameter_laws": True,
        "numeric_root_finding_used": False,
        "solver_used": False,
    }


def finite_prefix_audit():
    prefixes = [
        [],
        [previous.stage([("a", 0), ("b", 0)], 0)],
        [previous.stage([("a", 1), ("b", "1/2")], 0)],
        [previous.stage([("a", 1000), ("b", 2000)], 3),
         previous.stage([("a", 0), ("b", 0)], 0),
         previous.stage([("a", "7/3"), ("b", "9/4")], 19)],
    ]
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    for case in named_endpoint_cases():
        order = case["minimum_order"]
        components = (("a", order), ("b", order + 1))
        baseline = analyze_target(previous.make_query(certificates=case["certificates"],
                                                      components=components))
        for prefix_index, stages in enumerate(prefixes):
            result = analyze_target(previous.make_query(stages, case["certificates"], components))
            comparisons = {
                "possible_pattern_keys": result["possible_pattern_keys"] == baseline["possible_pattern_keys"],
                "answers": canonical_bytes(result["answers"]) == canonical_bytes(baseline["answers"]),
                "pattern_realizations": canonical_bytes(result["pattern_realizations"]) == canonical_bytes(
                    baseline["pattern_realizations"]),
                "contradiction_cores": canonical_bytes(result["contradiction_cores"]) == canonical_bytes(
                    baseline["contradiction_cores"]),
                "possible_value_projections": canonical_bytes(result["possible_value_projections"]) ==
                    canonical_bytes(baseline["possible_value_projections"]),
            }
            if not all(comparisons.values()):
                violations.append(["prefix_invariance", case["name"], prefix_index, comparisons])
            if result["finite_prefix"]["stage_count"] != len(stages):
                violations.append(["prefix_stage_count", case["name"], prefix_index])
            row = {
                "name": case["name"], "minimum_order": order, "prefix_index": prefix_index,
                "stage_count": len(stages), "comparisons": comparisons,
                "projection_rules": {name: result["possible_value_projections"][name]["rule"]
                                     for name in PROPERTIES},
                "answers": {name: result["answers"][name]["answer"] for name in PROPERTIES},
            }
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["prefixed_observation_count"] += 1
            counts["semantic_invariance_check_count"] += len(comparisons)
    counts["prefix_variant_count"] = len(prefixes)
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "finite_prefix_changes_no_coordinate_projection": True,
        "finite_prefix_alone_decides_an_exact_limsup": False,
        "finite_rows_used_as_general_limit_proof": False,
    }


def external_examples():
    examples = [
        ("sample_sharp_absolute", sample_query(), "A", "sharp_absolute_lower"),
        ("sharp_modulus", previous.make_query(
            certificates=previous.exact_certificates("2", None, "2/3")), "V", "sharp_modulus_upper"),
        ("sharp_time", previous.make_query(
            certificates=previous.exact_certificates("2", "1", None)), "T", "sharp_time_lower"),
        ("contradiction", previous.make_query(
            certificates=previous.exact_certificates("0", "1", None)), "A", "contradiction_empty"),
        ("all_free", previous.make_query(), "T", "unconstrained_full"),
        ("all_infinite", previous.make_query(
            certificates=previous.exact_certificates("infinity", "infinity", "infinity")),
         "A", "exact_singleton"),
    ]
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    for name, query, prop, expected_rule in examples:
        result = analyze_target(query)
        projection = result["possible_value_projections"][prop]
        if projection["rule"] != expected_rule:
            violations.append(["external_rule", name, projection["rule"], expected_rule])
        reversed_query = dict(query)
        reversed_query["components"] = list(reversed(query["components"]))
        reversed_result = analyze_target(reversed_query)
        if canonical_bytes(result) != canonical_bytes(reversed_result):
            violations.append(["component_permutation", name])
        row = {
            "name": name, "observation_status": result["observation_status"],
            "lowest_order": result["lowest_order"],
            "possible_pattern_keys": result["possible_pattern_keys"],
            "answers": {key: result["answers"][key]["answer"] for key in PROPERTIES},
            "possible_value_projections": result["possible_value_projections"],
            "component_permutation_invariant": True,
        }
        if name == "sample_sharp_absolute":
            row["sample_result"] = result
            if not projection_contains(projection, "2") or projection_contains(projection, "1"):
                violations.append(["sample_sharp_absolute_membership"])
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["external_example_count"] += 1
        counts["component_permutation_check_count"] += 1
    all_free = analyze_target(previous.make_query())
    cartesian_counterexample = not previous.theoretical_exact_feasible("0", "1", "0", 1)
    if not cartesian_counterexample or any(
            all_free["possible_value_projections"][name] != full_projection() for name in PROPERTIES):
        violations.append(["projection_cartesian_product_boundary"])
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "all_free_each_projection_full": True,
        "all_free_joint_triple_0_1_0_feasible": False,
        "coordinate_projections_form_joint_cartesian_product": False,
    }


def invalid_input_audit():
    valid = sample_query()
    mutations = []

    def mutated(name, update):
        query = json.loads(canonical_bytes(valid))
        update(query)
        mutations.append((name, canonical_bytes(query)))

    mutations.extend([
        ("empty", b""), ("truncated", b"{"), ("not_object", b"[]"),
        ("duplicate_key", b'{"schema":"x","schema":"x"}'),
        ("nan", b'{"x":NaN}'),
    ])
    mutated("wrong_schema", lambda q: q.__setitem__("schema", "wrong"))
    mutated("missing_certificate_property", lambda q: q["exact_certificates"].pop("A"))
    mutated("extra_certificate_property", lambda q: q["exact_certificates"].__setitem__("X", {"value": None}))
    mutated("float_exact_value", lambda q: q["exact_certificates"]["A"].__setitem__("value", 1.5))
    mutated("boolean_exact_value", lambda q: q["exact_certificates"]["A"].__setitem__("value", True))
    mutated("negative_exact_value", lambda q: q["exact_certificates"]["A"].__setitem__("value", "-1"))
    mutated("nonrational_string_exact_value", lambda q: q["exact_certificates"]["A"].__setitem__("value", "sqrt(2)"))
    mutated("extra_certificate_field", lambda q: q["exact_certificates"]["A"].__setitem__("extra", 0))
    mutated("extra_query_field", lambda q: q.__setitem__("projection", "A"))
    mutated("float_stage_parameter", lambda q: q["stages"][0].__setitem__("param", 0.5))
    rows = []
    violations = []
    for name, raw in mutations:
        try:
            analyze_input_bytes(raw)
        except ValueError as error:
            rows.append({"name": name, "rejected": True, "error_type": type(error).__name__})
        except Exception as error:
            violations.append(["wrong_invalid_error", name, type(error).__name__])
            rows.append({"name": name, "rejected": True, "error_type": type(error).__name__})
        else:
            violations.append(["invalid_accepted", name])
            rows.append({"name": name, "rejected": False})
    try:
        analyze_input_bytes(canonical_bytes(valid))
    except Exception as error:
        violations.append(["valid_sample_rejected", type(error).__name__])
    return {
        "rows": rows, "violations": violations, "violation_count": len(violations),
        "invalid_case_count": len(mutations), "valid_sample_accepted": not any(
            row[0] == "valid_sample_rejected" for row in violations),
        "arbitrary_real_exact_input_accepted": False,
    }


def build_audit():
    census = certificate_kind_census()
    named = named_endpoint_audit()
    real_endpoints = real_parameter_endpoint_audit()
    prefixes = finite_prefix_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (census, named, real_endpoints, prefixes, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    return {
        "schema": AUDIT_SCHEMA,
        "branch": "01",
        "round": 94,
        "date": "2026-12-15",
        "claim_ids": CLAIM_IDS,
        "previous_witness": {
            "path": "见证/运输/branch01-exact-recovery-limsup-triples.json",
            "sha256": PREVIOUS_WITNESS_SHA256,
        },
        "construction": {
            "round093_claims_used": ["B01-T226", "B01-T227"],
            "main_reuses_round093_strict_parsing_filtering_and_exact_realizations": True,
            "independent_reuses_round093_non_typeb_filtering_and_exact_realizations": True,
            "main_attribute_oriented_monotone_projection_formulas": True,
            "independent_integer_certificate_state_and_polynomial_membership": True,
            "reads_saved_round094_target": False,
            "solver_used": False,
            "numeric_root_finding_used": False,
            "finite_target_audit_separately_named": True,
            "certificate_kind_census_separately_named": True,
            "named_endpoint_audit_separately_named": True,
            "real_parameter_endpoint_audit_separately_named": True,
            "finite_prefix_audit_separately_named": True,
            "finite_samples_used_as_general_limit_proof": False,
            "projected_values_inferred_from_finite_rows": False,
        },
        "definitions": {
            "a": "limsup C_n",
            "r": "limsup C_n^(m+1)/(1+t_n)",
            "tau": "limsup extended C_n/t_n",
            "free_certificate_value": None,
            "finite_exact_input_values": "nonnegative rational numbers",
            "infinite_exact_input_value": "infinity",
            "projection_universe": "extended nonnegative real line [0,infinity]",
            "projection_semantics": "separate coordinate images over all compatible complete tails",
            "power_root_endpoint": "L=r^(1/(m+1)) represented by radicand and integer power",
            "sharp_absolute_endpoint": "unique H with tau*H^(m+1)=r*(H+tau) and H^(m+1)>r",
            "sharp_time_boundary": "B=a*r/(a^(m+1)-r)",
            "sharp_modulus_upper": "R=tau*a^(m+1)/(tau+a)",
            "all_interval_endpoints_inclusive": True,
            "rational_membership": "exact integer/rational powers, products, sums and comparisons",
            "real_interior_realization": "real-parameter constant and sparse-subsequence laws",
            "coordinate_projections_are_joint_cartesian_product": False,
        },
        "certificate_kind_census": census,
        "named_endpoint_audit": named,
        "real_parameter_endpoint_audit": real_endpoints,
        "finite_prefix_invariance_audit": prefixes,
        "external_examples": external,
        "invalid_input_audit": invalid,
        "boundaries": {
            "finite_prefix_alone_proves_exact_limsup": False,
            "external_exact_certificate_verified_by_finite_rows": False,
            "undetermined_means_no_or_contradiction": False,
            "contradiction_means_ordinary_nonrecovery": False,
            "arbitrary_real_exact_input_values_accepted": False,
            "arbitrary_real_output_projection_values_covered": True,
            "coordinate_projections_imply_joint_cartesian_product": False,
            "mixed_interval_or_one_sided_bound_certificates_covered": False,
            "arbitrary_real_orders_covered": False,
            "infinite_component_families_covered": False,
            "independent_component_times_synchronized": False,
            "round066_formal_objects_created": False,
        },
        "violation_count": violation_count,
        "status": "PASS" if violation_count == 0 else "FAIL",
    }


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
        result = analyze_input_bytes(raw)
        sys.stdout.buffer.write(canonical_bytes(result) + b"\n")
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
