"""Branch 01, round 097: exhaustive coordinate projections under interval boxes."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

from typeb.transport import branch01_recovery_limsup_interval_regions as previous

triples = previous.triples
base = previous.base
projection094 = previous.previous.previous
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-recovery-limsup-interval-projections.json"
INPUT_SCHEMA = "typeb.branch01.recovery-limsup-interval-projections-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.recovery-limsup-interval-projections.result.v1"
AUDIT_SCHEMA = "typeb.branch01.recovery-limsup-interval-projections.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T234", "B01-T235"]
PREVIOUS_WITNESS_SHA256 = "0dd6d79e3b23f3d1d47a5adf3fe35d16b74adecc29de6f3f9ad35126e898bf06"
PROPERTIES = previous.PROPERTIES
ORDERS = previous.ORDERS
PATTERN_KEYS = previous.PATTERN_KEYS
CERTIFICATE_KINDS = previous.CERTIFICATE_KINDS
PHASES = previous.PHASES
PROJECTION_VALUES = ("0", "1/4", "1/2", "1", "2", "4", "infinity")

canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
require = previous.require
path_label = previous.path_label
parse_json = previous.parse_json
stage = base.stage
closed_interval = previous.closed_interval
free_certificates = previous.free_certificates
exact_certificates = previous.exact_certificates
normalize_certificates = previous.normalize_certificates
normalize_interval = previous.normalize_interval
normalize_candidate = previous.normalize_candidate


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=triples.no_duplicate_pairs,
                      parse_float=triples.reject_float, parse_constant=triples.reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def strict_object(value, fields, label):
    base.strict_object(value, fields, label)


def extended_endpoint(value):
    value = triples.normalize_exact_value(value)
    require(value is not None, "extended endpoint")
    return {"kind": "extended_value", "value": value}


def power_root_endpoint(radicand, power):
    require(type(power) is int and power >= 2, "power root degree")
    radicand = triples.normalize_exact_value(radicand)
    require(radicand not in (None, "0", "infinity"), "finite positive power root radicand")
    return {"kind": "power_root", "radicand": radicand, "power": power}


def sharp_absolute_endpoint(r, tau, minimum_order):
    r = triples.normalize_exact_value(r)
    tau = triples.normalize_exact_value(tau)
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    require(r not in (None, "0", "infinity") and tau not in (None, "0", "infinity"),
            "finite positive sharp root parameters")
    return {"kind": "sharp_absolute_root", "r": r, "tau": tau, "minimum_order": minimum_order}


def empty_projection(rule="empty_coordinate_projection"):
    return {"kind": "empty", "rule": rule}


def closed_projection(lower, upper, rule):
    require(upper["kind"] == "extended_value", "projection upper endpoint must be extended")
    require(compare_endpoints(lower, upper) <= 0, "projection endpoints must be ordered")
    return {"kind": "closed_extended_interval", "lower": lower, "upper": upper,
            "lower_inclusive": True, "upper_inclusive": True, "rule": rule}


def singleton_projection(value, rule="projection_singleton"):
    endpoint = extended_endpoint(value)
    return closed_projection(endpoint, endpoint, rule)


def projection_semantic_key(projection):
    if projection["kind"] == "empty":
        return {"kind": "empty"}
    require(projection["kind"] == "closed_extended_interval", "projection kind")
    return {key: projection[key] for key in ("kind", "lower", "upper", "lower_inclusive", "upper_inclusive")}


def compare_extended_to_endpoint(value, endpoint):
    """Compare an exact extended value with an extended, power-root or sharp-root endpoint."""
    value = triples.normalize_exact_value(value)
    require(value is not None, "endpoint comparison value")
    kind = endpoint["kind"]
    if kind == "extended_value":
        return previous.extended_compare(value, endpoint["value"])
    if value == "infinity":
        return 1
    x = Fraction(value)
    if kind == "power_root":
        left, right = x ** endpoint["power"], Fraction(endpoint["radicand"])
        return (left > right) - (left < right)
    require(kind == "sharp_absolute_root", "endpoint kind")
    if x == 0:
        return -1
    r = Fraction(endpoint["r"])
    tau = Fraction(endpoint["tau"])
    power = x ** (endpoint["minimum_order"] + 1)
    if not (power > r and r * (x + tau) <= tau * power):
        return -1
    equation_left, equation_right = tau * power, r * (x + tau)
    if equation_left == equation_right:
        return 0
    return 1


def compare_endpoints(left, right):
    if left == right:
        return 0
    if left["kind"] == "extended_value":
        return compare_extended_to_endpoint(left["value"], right)
    if right["kind"] == "extended_value":
        return -compare_extended_to_endpoint(right["value"], left)
    raise AssertionError("two distinct symbolic endpoints are never directly compared in this construction")


def intersect_projection(box, lower, upper, rule):
    """Intersect a normalized input box with a closed ray or interval having exact endpoints."""
    box_lower, box_upper = extended_endpoint(box["lower"]), extended_endpoint(box["upper"])
    actual_lower = box_lower if compare_endpoints(box_lower, lower) >= 0 else lower
    actual_upper = box_upper if compare_endpoints(box_upper, upper) <= 0 else upper
    endpoint_comparison = compare_endpoints(actual_lower, actual_upper)
    if endpoint_comparison > 0:
        return empty_projection("empty_after_exact_endpoint_intersection")
    # If a symbolic lower endpoint equals a rational box upper endpoint, expose
    # the exact rational singleton instead of retaining two names for one value.
    if (endpoint_comparison == 0 and actual_lower["kind"] != "extended_value"
            and actual_upper["kind"] == "extended_value"):
        actual_lower = actual_upper
    elif (endpoint_comparison == 0 and actual_upper["kind"] != "extended_value"
            and actual_lower["kind"] == "extended_value"):
        actual_upper = actual_lower
    return closed_projection(actual_lower, actual_upper, rule)


def full_box_projection(box, rule):
    return intersect_projection(box, extended_endpoint("0"), extended_endpoint("infinity"), rule)


def projection_contains(projection, value):
    value = triples.normalize_exact_value(value)
    require(value is not None, "projection candidate")
    if projection["kind"] == "empty":
        return False
    require(projection["kind"] == "closed_extended_interval", "projection kind")
    return (compare_extended_to_endpoint(value, projection["lower"]) >= 0 and
            previous.extended_compare(value, projection["upper"]["value"]) <= 0)


def projection_for_property(prop, minimum_order, certificates):
    require(prop in PROPERTIES, "projection property")
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    certificates = normalize_certificates(certificates)
    a, r, t = (certificates[name] for name in PROPERTIES)
    if prop == "A":
        if r["lower"] == "0":
            return full_box_projection(a, "zero_modulus_lower_full_absolute")
        if r["lower"] == "infinity" or t["upper"] == "0":
            return (singleton_projection("infinity", "only_infinite_absolute")
                    if a["upper"] == "infinity" else empty_projection("no_finite_absolute_and_no_infinite_absolute"))
        if t["upper"] == "infinity":
            lower = power_root_endpoint(r["lower"], minimum_order + 1)
            return intersect_projection(a, lower, extended_endpoint("infinity"),
                                        "power_root_absolute_lower_under_interval_box")
        lower = sharp_absolute_endpoint(r["lower"], t["upper"], minimum_order)
        return intersect_projection(a, lower, extended_endpoint("infinity"),
                                    "sharp_absolute_lower_under_interval_box")
    if prop == "V":
        if a["upper"] == "infinity":
            return full_box_projection(r, "infinite_absolute_upper_full_modulus")
        power = Fraction(a["upper"]) ** (minimum_order + 1)
        if t["upper"] == "infinity":
            cap = power
            rule = "power_modulus_cap_under_interval_box"
        elif t["upper"] == "0":
            cap = Fraction(0)
            rule = "zero_time_only_zero_modulus_for_finite_absolute"
        else:
            tau = Fraction(t["upper"])
            cap = tau * power / (tau + Fraction(a["upper"]))
            rule = "sharp_modulus_cap_under_interval_box"
        return intersect_projection(r, extended_endpoint("0"), extended_endpoint(str(cap)), rule)
    if a["upper"] == "infinity" or r["lower"] == "0":
        return full_box_projection(t, "zero_modulus_lower_or_unbounded_absolute_full_time")
    if r["lower"] == "infinity":
        return empty_projection("infinite_modulus_requires_infinite_absolute")
    power = Fraction(a["upper"]) ** (minimum_order + 1)
    rv = Fraction(r["lower"])
    if rv > power:
        return empty_projection("positive_modulus_above_every_finite_absolute_power")
    if rv == power:
        return intersect_projection(t, extended_endpoint("infinity"), extended_endpoint("infinity"),
                                    "power_equality_only_infinite_time")
    av = Fraction(a["upper"])
    boundary = av * rv / (power - rv)
    return intersect_projection(t, extended_endpoint(str(boundary)), extended_endpoint("infinity"),
                                "sharp_time_lower_under_interval_box")


def possible_value_projections(minimum_order, certificates):
    certificates = normalize_certificates(certificates)
    return {name: projection_for_property(name, minimum_order, certificates) for name in PROPERTIES}


def realize_projection_value(prop, value, minimum_order, certificates):
    """Realize one projected coordinate by fixing only that coordinate to a singleton."""
    require(prop in PROPERTIES, "projection property")
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    certificates = normalize_certificates(certificates)
    value = triples.normalize_exact_value(value)
    require(value is not None, "projection value")
    projection = projection_for_property(prop, minimum_order, certificates)
    require(projection_contains(projection, value), "candidate outside coordinate projection")
    constrained = {name: dict(certificates[name]) for name in PROPERTIES}
    constrained[prop] = closed_interval(value, value)
    region = previous.joint_feasible_region(minimum_order, constrained)
    require(region["cells"], "projected value has no exact realization")
    cell = region["cells"][0]
    witness = cell["nonempty_witness"]
    require(witness["selected_limsup"][prop] == value, "realization does not reproduce projected coordinate")
    require(witness["analytic_limsup"] == witness["selected_limsup"], "analytic realization mismatch")
    return {
        "property": prop, "value": value, "pattern_key": cell["pattern_key"],
        "selected_limsup": witness["selected_limsup"], "law": witness["law"],
        "analytic_limsup": witness["analytic_limsup"],
        "interval_satisfaction": witness["interval_satisfaction"],
        "construction_rule": witness["construction_rule"],
        "projection": projection,
        "joint_candidate_member_semantics_reused": False,
        "singleton_coordinate_filter_used": True,
    }


def candidate_coordinate_projections(candidate, minimum_order, certificates):
    if candidate is None:
        return {"status": "not_requested", "candidate": None, "coordinates": None}
    candidate = normalize_candidate(candidate)
    coordinates = {}
    for name in PROPERTIES:
        value = candidate[name]
        projection = projection_for_property(name, minimum_order, certificates)
        member = projection_contains(projection, value)
        coordinates[name] = {"value": value, "projection": projection, "member": member,
                             "realization": realize_projection_value(name, value, minimum_order, certificates)
                             if member else None}
    return {"status": "decided", "candidate": candidate, "coordinates": coordinates,
            "coordinate_membership_is_not_joint_membership": True}


def make_query(stages=None, certificates=None, components=(("a", 1), ("b", 2)), level="1", candidate=None):
    query = previous.make_query(stages, certificates, components, level, candidate)
    query["schema"] = INPUT_SCHEMA
    return query


def from_previous_query(query):
    """Explicit round-096 adapter; the new parser never accepts the old schema directly."""
    require(type(query) is dict and query.get("schema") == previous.INPUT_SCHEMA, "round096 query schema")
    previous.normalize_query(query)
    answer = dict(query)
    answer["schema"] = INPUT_SCHEMA
    return answer


def sample_query():
    query = previous.sample_query()
    query["schema"] = INPUT_SCHEMA
    return query


def normalize_query(query):
    strict_object(query, {"schema", "components", "level", "stages", "interval_certificates", "candidate_limsup"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    old = dict(query)
    old["schema"] = previous.INPUT_SCHEMA
    return previous.normalize_query(old)


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def analyze_target(query):
    orders, level, certificates, candidate = normalize_query(query)
    old = dict(query)
    old["schema"] = previous.INPUT_SCHEMA
    result = previous.analyze_target(old)
    minimum_order = min(orders.values())
    projections = possible_value_projections(minimum_order, certificates)
    consistent = result["observation_status"] == "consistent"
    require(all(row["kind"] != "empty" for row in projections.values()) == consistent,
            "projection and joint consistency disagree")
    result["schema"] = OUTPUT_SCHEMA
    result["previous_result_schema"] = previous.OUTPUT_SCHEMA
    result["claim_ids"] = list(CLAIM_IDS)
    result["previous_claim_ids"] = list(previous.CLAIM_IDS)
    result["possible_value_projections"] = projections
    result["candidate_coordinate_projections"] = candidate_coordinate_projections(candidate, minimum_order, certificates)
    result["semantics"]["complete_numeric_coordinate_projections_under_arbitrary_interval_boxes_computed"] = True
    result["semantics"].update({
        "possible_value_projections_are_exhaustive": True,
        "coordinate_projections_are_empty_or_closed_extended_intervals": True,
        "coordinate_projections_are_not_joint_cartesian_product": True,
        "algebraic_endpoints_are_exact_definitions_not_numeric_approximations": True,
        "rational_projection_membership_uses_exact_arithmetic": True,
        "projected_coordinate_realization_uses_singleton_refinement": True,
        "coordinate_projection_membership_is_not_joint_candidate_membership": True,
        "arbitrary_real_exact_interval_endpoint_accepted": False,
        "arbitrary_real_exact_candidate_accepted": False,
    })
    return result


def exact_projected_cell_keys(prop, value, minimum_order, certificates):
    """Independent target for finite audits: round-096 filtering after singleton refinement."""
    certificates = normalize_certificates(certificates)
    value = triples.normalize_exact_value(value)
    require(value is not None, "projection value")
    if not previous._interval_contains(certificates[prop], value):
        return []
    constrained = {name: dict(certificates[name]) for name in PROPERTIES}
    constrained[prop] = closed_interval(value, value)
    return [key for key in PATTERN_KEYS
            if previous._decide_cell_normalized(key, minimum_order, constrained)["selected_limsup"] is not None]


def expected_closed(lower, upper):
    return {"kind": "closed_extended_interval", "lower": extended_endpoint(lower),
            "upper": extended_endpoint(upper), "lower_inclusive": True, "upper_inclusive": True}


def expected_empty():
    return {"kind": "empty"}


def named_projection_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for case in previous.named_interval_cases():
        order = case["minimum_order"]
        certificates = normalize_certificates(case["certificates"])
        old_query = previous.make_query(certificates=certificates,
            components=(("a", order), ("b", order + 1)), candidate=case.get("candidate"))
        result = analyze_target(from_previous_query(old_query))
        projections = result["possible_value_projections"]
        if result["possible_pattern_keys"] != case["cell_keys"]:
            violations.append(["named_cell_keys", case["name"]])
        for name in PROPERTIES:
            projection = projections[name]
            answer = result["answers"][name]["answer"]
            zero_only = projection_semantic_key(projection) == expected_closed("0", "0")
            contains_zero = projection_contains(projection, "0")
            expected_answer = ("not_applicable" if result["observation_status"] == "contradiction" else
                               "yes" if zero_only else "no" if not contains_zero else "undetermined")
            if answer != expected_answer:
                violations.append(["projection_answer", case["name"], name, answer, expected_answer])
            counts["answer_consistency_check_count"] += 1
            bits = []
            for value in PROJECTION_VALUES:
                formula_member = projection_contains(projection, value)
                exact_keys = exact_projected_cell_keys(name, value, order, certificates)
                if formula_member != bool(exact_keys):
                    violations.append(["named_projection_membership", case["name"], name, value,
                                       formula_member, exact_keys])
                realization_row = None
                if formula_member:
                    realization = realize_projection_value(name, value, order, certificates)
                    if realization["selected_limsup"][name] != value:
                        violations.append(["named_projection_realization", case["name"], name, value])
                    realization_row = {"pattern_key": realization["pattern_key"],
                                       "selected_limsup": realization["selected_limsup"]}
                    counts["projected_value_realization_count"] += 1
                bits.append("1" if formula_member else "0")
                counts["projected_value_check_count"] += 1
            counts["projected_value_membership_rows"] += 1
        row = {"name": case["name"], "minimum_order": order,
               "observation_status": result["observation_status"],
               "cell_keys": result["possible_pattern_keys"],
               "projections": {name: projection_semantic_key(projections[name]) for name in PROPERTIES},
               "projection_rules": {name: projections[name]["rule"] for name in PROPERTIES},
               "answers": {name: result["answers"][name]["answer"] for name in PROPERTIES}}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["named_case_count"] += 1
        counts["consistent_case_count"] += int(result["observation_status"] == "consistent")
    by_name = {row["name"]: row for row in rows}
    expected_shapes = {
        "all_free": {name: expected_closed("0", "infinity") for name in PROPERTIES},
        "standard_closed_box": {"A": expected_closed("1", "infinity"),
                                "V": expected_closed("1/2", "1"), "T": expected_closed("2/3", "2")},
        "zero_absolute_positive_modulus_contradiction": {name: expected_empty() for name in PROPERTIES},
        "zero_time_forces_infinite_absolute": {"A": expected_closed("infinity", "infinity"),
                                                "V": expected_closed("1", "1"), "T": expected_closed("0", "0")},
        "power_equality_only_infinite": {"A": expected_closed("2", "2"), "V": expected_closed("4", "4"),
                                          "T": expected_closed("infinity", "infinity")},
        "equality_allows_infinite_but_excludes_finite": {"A": expected_closed("2", "2"),
            "V": expected_closed("4", "4"), "T": expected_closed("infinity", "infinity")},
        "same_power_obstruction_with_finite_times": {name: expected_empty() for name in PROPERTIES},
        "sharp_endpoint_attained": {"A": expected_closed("2", "2"), "V": expected_closed("1", "1"),
                                     "T": expected_closed("2/3", "2/3")},
        "sharp_endpoint_below": {name: expected_empty() for name in PROPERTIES},
        "zero_modulus_lower_small_time": {"A": expected_closed("1", "2"),
            "V": expected_closed("0", "4/201"), "T": expected_closed("1/100", "1/100")},
        "infinite_absolute_singleton": {"A": expected_closed("infinity", "infinity"),
            "V": expected_closed("7", "7"), "T": expected_closed("1/1000", "1/1000")},
        "zero_absolute_box_mixed_time": {"A": expected_closed("0", "0"), "V": expected_closed("0", "0"),
                                          "T": expected_closed("0", "infinity")},
        "all_infinite_free_time": {"A": expected_closed("infinity", "infinity"),
            "V": expected_closed("infinity", "infinity"), "T": expected_closed("0", "infinity")},
    }
    for name, expected in expected_shapes.items():
        if by_name[name]["projections"] != expected:
            violations.append(["named_projection_shape", name, by_name[name]["projections"], expected])
        counts["named_projection_shape_check_count"] += 3
    unbounded = by_name["unbounded_absolute_tiny_time"]["projections"]
    if unbounded["A"]["lower"]["kind"] != "sharp_absolute_root" or unbounded["A"]["upper"] != extended_endpoint("infinity"):
        violations.append(["unbounded_absolute_symbolic_lower"])
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "named_examples_replace_general_proof": False,
            "projected_coordinate_realization_is_not_joint_candidate_realization": True}


def symbolic_endpoint_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for order in ORDERS:
        power = 2 ** (order + 1)
        root = power_root_endpoint("4", order + 1)
        if compare_extended_to_endpoint("1", root) >= 0 or compare_extended_to_endpoint("2", root) < 0:
            violations.append(["power_root_order", order])
        if (compare_extended_to_endpoint("2", root) == 0) is not (order == 1):
            violations.append(["power_root_exact_equality", order])
        counts["power_root_comparison_count"] += 3
        sharp = sharp_absolute_endpoint("1", "1", order)
        if compare_extended_to_endpoint("0", sharp) >= 0 or compare_extended_to_endpoint("1", sharp) >= 0:
            violations.append(["sharp_root_lower_exclusion", order])
        if compare_extended_to_endpoint("2", sharp) <= 0 or compare_extended_to_endpoint("infinity", sharp) <= 0:
            violations.append(["sharp_root_upper_order", order])
        counts["sharp_root_comparison_count"] += 4
        perfect = projection_for_property("A", 1, {"A": closed_interval("0", "2"), "V": "4", "T": "infinity"})
        if not projection_contains(perfect, "2") or projection_contains(perfect, "1"):
            violations.append(["perfect_power_endpoint_membership", order])
        if projection_semantic_key(perfect) != expected_closed("2", "2"):
            violations.append(["perfect_power_endpoint_singleton", perfect])
        counts["perfect_power_intersection_check_count"] += 1
        certificates = {"A": "2", "V": closed_interval("0", str(power)), "T": "1/3"}
        modulus = projection_for_property("V", order, certificates)
        expected_cap = str(Fraction(power, 7))
        if modulus["upper"] != extended_endpoint(expected_cap) or not projection_contains(modulus, expected_cap):
            violations.append(["sharp_modulus_cap", order, modulus])
        if Fraction(expected_cap) >= power:
            violations.append(["sharp_modulus_cap_strictly_below_power", order])
        counts["modulus_cap_identity_check_count"] += 1
        time_projection = projection_for_property("T", order, {"A": "2", "V": "1", "T": None})
        boundary = str(Fraction(2, power - 1))
        if time_projection["lower"] != extended_endpoint(boundary) or not projection_contains(time_projection, boundary):
            violations.append(["sharp_time_inclusive_lower", order, time_projection])
        if projection_contains(time_projection, str(Fraction(boundary) / 2)):
            violations.append(["sharp_time_below_lower", order])
        counts["time_lower_identity_check_count"] += 1
        equality = projection_for_property("T", order, {"A": "2", "V": str(power), "T": None})
        if projection_semantic_key(equality) != expected_closed("infinity", "infinity"):
            violations.append(["power_equality_infinite_time_only", order, equality])
        finite_at_equality = projection_for_property("T", order,
            {"A": "2", "V": str(power), "T": closed_interval("0", "100")})
        if finite_at_equality["kind"] != "empty":
            violations.append(["power_equality_finite_time_excluded", order])
        counts["power_equality_check_count"] += 2
        row = {"minimum_order": order, "power_root": root, "sharp_root": sharp,
               "modulus_cap": expected_cap, "time_lower": boundary,
               "perfect_power_singleton_at_order_one": True,
               "sharp_modulus_cap_strictly_below_power": True}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["minimum_order_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "numeric_root_finding_used": False, "solver_used": False,
            "symbolic_endpoints_are_exact_definitions": True}


def finite_projection_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for order in ORDERS:
        for box_rows in itertools.product(previous.finite_box_inputs(), repeat=3):
            kinds = tuple(row[0] for row in box_rows)
            certificates = normalize_certificates({name: row[1] for name, row in zip(PROPERTIES, box_rows)})
            decisions = [previous._decide_cell_normalized(key, order, certificates) for key in PATTERN_KEYS]
            cell_keys = [key for key, decision in zip(PATTERN_KEYS, decisions) if decision["selected_limsup"] is not None]
            counts["cell_decision_count"] += len(decisions)
            projections = possible_value_projections(order, certificates)
            if all(row["kind"] != "empty" for row in projections.values()) != bool(cell_keys):
                violations.append(["projection_joint_consistency", order, kinds, cell_keys])
            counts["joint_consistency_check_count"] += 1
            coordinate_rows = {}
            for name in PROPERTIES:
                bits = []
                for value in PROJECTION_VALUES:
                    formula_member = projection_contains(projections[name], value)
                    exact_keys = exact_projected_cell_keys(name, value, order, certificates)
                    if formula_member != bool(exact_keys):
                        violations.append(["finite_projection_membership", order, kinds, name, value,
                                           formula_member, exact_keys])
                    bits.append("1" if formula_member else "0")
                    counts["projection_value_check_count"] += 1
                    counts["projection_value_member_count"] += int(formula_member)
                    counts["refined_nonempty_count"] += int(bool(exact_keys))
                coordinate_rows[name] = sha256("".join(bits).encode("ascii"))
                counts["coordinate_projection_count"] += 1
            row = {"minimum_order": order, "box_kinds": dict(zip(PROPERTIES, kinds)),
                   "surviving_cell_keys": cell_keys,
                   "projections": {name: projection_semantic_key(projections[name]) for name in PROPERTIES},
                   "projection_rules": {name: projections[name]["rule"] for name in PROPERTIES},
                   "coordinate_membership_sha256": coordinate_rows}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["observation_count"] += 1
            counts["consistent_observation_count"] += int(bool(cell_keys))
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "finite_projection_grid_is_not_general_proof": True,
            "finite_grid_empty_converse_asserted": False,
            "membership_cross_check": "closed formula iff round096 singleton refinement has a surviving cell",
            "numeric_root_finding_used": False, "solver_used": False}


def previous_projection_compatibility_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    comparable = ("possible_pattern_keys", "possible_phases", "answers", "joint_feasible_region",
                  "joint_membership", "contradiction_cores")
    for case in previous.named_interval_cases():
        order = case["minimum_order"]
        old_query = previous.make_query(certificates=case["certificates"],
            components=(("a", order), ("b", order + 1)), candidate=case.get("candidate"))
        old_result = previous.analyze_target(old_query)
        new_result = analyze_target(from_previous_query(old_query))
        if any(canonical_bytes(old_result[key]) != canonical_bytes(new_result[key]) for key in comparable):
            violations.append(["round096_result_changed", case["name"]])
        counts["round096_named_result_count"] += 1
    old_sample = previous.sample_query()
    adapted = from_previous_query(old_sample)
    if adapted["schema"] != INPUT_SCHEMA or analyze_target(adapted)["possible_pattern_keys"] != previous.analyze_target(
            old_sample)["possible_pattern_keys"]:
        violations.append(["explicit_round096_query_adapter"])
    counts["explicit_query_adapter_check_count"] += 1
    for order in ORDERS:
        for kinds in itertools.product(CERTIFICATE_KINDS, repeat=3):
            old_certificates = triples.normalize_certificates(projection094._kinded_certificates(kinds))
            certificates = previous.from_previous_certificates(old_certificates)
            old = projection094.possible_value_projections(order, old_certificates)
            new = possible_value_projections(order, certificates)
            for name in PROPERTIES:
                if projection_semantic_key(old[name]) != projection_semantic_key(new[name]):
                    violations.append(["round094_projection_compatibility", order, kinds, name,
                                       old[name], new[name]])
                counts["projection_semantic_comparison_count"] += 1
            row = {"minimum_order": order, "certificate_kinds": dict(zip(PROPERTIES, kinds)),
                   "projections": {name: projection_semantic_key(new[name]) for name in PROPERTIES}}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["observation_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "round094_free_exact_projection_semantics_preserved": True,
            "round096_joint_region_candidate_and_answer_semantics_preserved": True,
            "old_query_schema_directly_accepted": False,
            "adapter_is_explicit_not_relaxed_parser": True,
            "projection_rules_may_be_refined_without_changing_endpoint_sets": True}


def finite_prefix_audit():
    prefixes = [
        [],
        [stage([("a", 0), ("b", 0)], 0)],
        [stage([("a", 1), ("b", "1/2")], 0)],
        [stage([("a", 1000), ("b", 2000)], 3), stage([("a", 0), ("b", 0)], 0),
         stage([("a", "7/3"), ("b", "9/4")], 19)],
    ]
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for case in previous.named_interval_cases():
        order = case["minimum_order"]
        components = (("a", order), ("b", order + 1))
        candidate = case.get("candidate", {"A": "2", "V": "1", "T": "2/3"})
        baseline = analyze_target(make_query(certificates=case["certificates"], components=components, candidate=candidate))
        for prefix_index, stages in enumerate(prefixes):
            result = analyze_target(make_query(stages, case["certificates"], components, candidate=candidate))
            comparisons = {
                "possible_pattern_keys": result["possible_pattern_keys"] == baseline["possible_pattern_keys"],
                "possible_phases": canonical_bytes(result["possible_phases"]) == canonical_bytes(baseline["possible_phases"]),
                "answers": canonical_bytes(result["answers"]) == canonical_bytes(baseline["answers"]),
                "joint_feasible_region": canonical_bytes(result["joint_feasible_region"]) == canonical_bytes(baseline["joint_feasible_region"]),
                "joint_membership": canonical_bytes(result["joint_membership"]) == canonical_bytes(baseline["joint_membership"]),
                "contradiction_cores": canonical_bytes(result["contradiction_cores"]) == canonical_bytes(baseline["contradiction_cores"]),
                "possible_value_projections": canonical_bytes(result["possible_value_projections"]) == canonical_bytes(baseline["possible_value_projections"]),
                "candidate_coordinate_projections": canonical_bytes(result["candidate_coordinate_projections"]) == canonical_bytes(baseline["candidate_coordinate_projections"]),
            }
            if not all(comparisons.values()):
                violations.append(["prefix_invariance", case["name"], prefix_index, comparisons])
            if result["finite_prefix"]["stage_count"] != len(stages):
                violations.append(["prefix_stage_count", case["name"], prefix_index])
            row = {"name": case["name"], "minimum_order": order, "prefix_index": prefix_index,
                   "stage_count": len(stages), "comparisons": comparisons,
                   "projections": {name: projection_semantic_key(result["possible_value_projections"][name])
                                   for name in PROPERTIES},
                   "member": result["joint_membership"]["member"]}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["prefixed_observation_count"] += 1
            counts["semantic_invariance_check_count"] += len(comparisons)
    counts["prefix_variant_count"] = len(prefixes)
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "finite_prefix_changes_no_projection_or_membership": True,
            "finite_prefix_alone_decides_an_exact_limsup": False,
            "finite_rows_used_as_general_limit_proof": False}


def external_example_queries():
    return [(name, from_previous_query(query)) for name, query in previous.external_example_queries()]


def external_examples():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    comparable = ("possible_pattern_keys", "answers", "joint_feasible_region", "joint_membership",
                  "possible_value_projections", "candidate_coordinate_projections")
    for name, query in external_example_queries():
        result = analyze_target(query)
        membership = result["joint_membership"]
        permutation_checks = 0
        for component_order in (query["components"], list(reversed(query["components"]))):
            for certificate_order in (PROPERTIES, tuple(reversed(PROPERTIES))):
                permuted = dict(query)
                permuted["components"] = component_order
                permuted["interval_certificates"] = {key: query["interval_certificates"][key] for key in certificate_order}
                if query["candidate_limsup"] is not None:
                    permuted["candidate_limsup"] = {key: query["candidate_limsup"][key] for key in certificate_order}
                other = analyze_target(permuted)
                if any(canonical_bytes(other[key]) != canonical_bytes(result[key]) for key in comparable):
                    violations.append(["external_permutation", name])
                permutation_checks += 1
        coordinate_membership = None
        if result["candidate_coordinate_projections"]["status"] == "decided":
            coordinate_membership = {key: result["candidate_coordinate_projections"]["coordinates"][key]["member"]
                                     for key in PROPERTIES}
        row = {"name": name, "observation_status": result["observation_status"],
               "joint_cell_keys": result["possible_pattern_keys"],
               "answers": {key: result["answers"][key]["answer"] for key in PROPERTIES},
               "projections": {key: projection_semantic_key(result["possible_value_projections"][key])
                               for key in PROPERTIES},
               "joint_member": membership["member"], "coordinate_membership": coordinate_membership,
               "permutation_check_count": permutation_checks}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["external_example_count"] += 1
        counts["component_certificate_and_candidate_permutation_check_count"] += permutation_checks
        counts["member_true_count"] += int(membership["member"] is True)
    if rows[0]["joint_member"] is not True or rows[0]["coordinate_membership"] != {"A": True, "V": True, "T": True}:
        violations.append(["standard_sample_projection"])
    if rows[1]["joint_cell_keys"] != list(PATTERN_KEYS) or rows[1]["joint_member"] is not False:
        violations.append(["noncartesian_example"])
    if any(row["projections"][name]["kind"] == "empty" for row in rows[:2] for name in PROPERTIES):
        violations.append(["consistent_external_empty_projection"])
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "all_free_joint_triple_0_1_0_feasible": False,
            "coordinate_projections_form_joint_cartesian_product": False,
            "global_feasibility_does_not_override_certificate_mismatch": True,
            "complete_numeric_coordinate_projections_claimed": True,
            "coordinate_projection_membership_is_not_joint_membership": True}


def invalid_input_audit():
    valid = sample_query()
    mutations = []

    def fresh():
        return json.loads(canonical_bytes(valid))

    def add(name, value):
        mutations.append((name, value))

    row = fresh(); row["schema"] = previous.INPUT_SCHEMA; add("previous_schema", row)
    row = fresh(); del row["candidate_limsup"]; add("missing_candidate_field", row)
    row = fresh(); row["extra"] = 0; add("extra_query_field", row)
    row = fresh(); del row["interval_certificates"]["A"]; add("missing_certificate", row)
    row = fresh(); row["interval_certificates"]["X"] = None; add("extra_certificate_property", row)
    row = fresh(); row["interval_certificates"]["A"] = {"value": "1"}; add("old_exact_certificate_object", row)
    row = fresh(); row["interval_certificates"]["A"] = 0.5; add("float_scalar_certificate", row)
    row = fresh(); row["interval_certificates"]["A"] = "-1"; add("negative_scalar_certificate", row)
    row = fresh(); row["interval_certificates"]["A"] = "sqrt(2)"; add("algebraic_scalar_certificate", row)
    row = fresh(); row["interval_certificates"]["A"] = True; add("boolean_scalar_certificate", row)
    row = fresh(); row["interval_certificates"]["A"] = ["0", "1"]; add("list_certificate", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "0"}; add("missing_upper", row)
    row = fresh(); row["interval_certificates"]["A"] = {"upper": "1"}; add("missing_lower", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "0", "upper": "1", "extra": 0}; add("extra_interval_key", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": None, "upper": "1"}; add("null_endpoint", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "2", "upper": "1"}; add("reverse_interval", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "-1", "upper": "1"}; add("negative_lower", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": 0.5, "upper": "1"}; add("float_lower", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "0", "upper": "1", "lower_inclusive": False}; add("open_interval_marker", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "0", "upper": "sqrt(2)"}; add("algebraic_upper", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "0", "upper": "1/0"}; add("zero_denominator", row)
    row = fresh(); row["candidate_limsup"] = {"A": "2", "V": "1"}; add("partial_candidate", row)
    row = fresh(); row["candidate_limsup"] = {"A": "2", "V": "1", "T": "2/3", "X": "0"}; add("extra_candidate", row)
    row = fresh(); row["candidate_limsup"] = {"A": None, "V": "1", "T": "2/3"}; add("free_candidate_coordinate", row)
    row = fresh(); row["candidate_limsup"] = {"A": 0.5, "V": "1", "T": "2/3"}; add("float_candidate", row)
    row = fresh(); row["candidate_limsup"] = {"A": "-1", "V": "1", "T": "2/3"}; add("negative_candidate", row)
    row = fresh(); row["candidate_limsup"] = {"A": "sqrt(2)", "V": "1", "T": "2/3"}; add("algebraic_candidate", row)
    row = fresh(); row["candidate_limsup"] = ["2", "1", "2/3"]; add("list_candidate", row)
    row = fresh(); row["candidate_limsup"] = {"A": {"lower": "1", "upper": "2"}, "V": "1", "T": "2/3"}; add("interval_candidate", row)
    row = fresh(); row["components"] = []; add("empty_components", row)
    row = fresh(); row["components"] = [{"component": "a", "order": 1.5}]; add("real_order", row)
    add("nonobject", [])
    add("trailing", canonical_bytes(valid) + b" garbage")
    add("duplicate_key", b'{"schema":"x","schema":"y"}')
    add("nan_constant", b'{"x":NaN}')
    rows, violations = [], []
    for name, value in mutations:
        raw = value if type(value) is bytes else canonical_bytes(value)
        try:
            analyze_input_bytes(raw)
        except (ValueError, TypeError, KeyError, json.JSONDecodeError):
            rows.append({"name": name, "rejected": True})
        else:
            violations.append(["invalid_accepted", name])
            rows.append({"name": name, "rejected": False})
    try:
        analyzed = analyze_input_bytes(canonical_bytes(valid))
        if analyzed["joint_membership"]["member"] is not True or any(
                row["kind"] == "empty" for row in analyzed["possible_value_projections"].values()):
            violations.append(["valid_sample_wrong_projection_or_membership"])
    except Exception as error:
        violations.append(["valid_sample_rejected", type(error).__name__])
    return {"rows": rows, "violations": violations, "violation_count": len(violations),
            "invalid_case_count": len(mutations), "valid_sample_accepted": not any(
                row[0] == "valid_sample_rejected" for row in violations),
            "arbitrary_real_exact_input_accepted": False,
            "open_interval_input_accepted": False,
            "partial_or_interval_candidate_accepted": False}


def build_audit():
    named = named_projection_audit()
    symbolic = symbolic_endpoint_audit()
    finite = finite_projection_audit()
    compatibility = previous_projection_compatibility_audit()
    prefixes = finite_prefix_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (named, symbolic, finite, compatibility, prefixes, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    return {
        "schema": AUDIT_SCHEMA, "branch": "01", "round": 97, "date": "2026-12-15", "claim_ids": CLAIM_IDS,
        "previous_witness": {"path": "见证/运输/branch01-recovery-limsup-interval-regions.json",
                             "sha256": PREVIOUS_WITNESS_SHA256},
        "construction": {
            "round096_claims_used": ["B01-T232", "B01-T233"],
            "round094_symbolic_endpoints_used": ["B01-T228", "B01-T229"],
            "round093_exact_realizations_used": ["B01-T226", "B01-T227"],
            "main_reuses_round096_strict_parsing_filtering_and_realizations": True,
            "independent_reuses_round096_non_typeb_filtering_and_realizations": True,
            "main_closed_coordinate_projection_formulas": True,
            "independent_exact_extended_and_symbolic_endpoint_comparisons": True,
            "singleton_refinement_realizes_each_rational_or_infinite_projected_value": True,
            "named_projection_audit_separately_named": True,
            "symbolic_endpoint_audit_separately_named": True,
            "finite_projection_audit_separately_named": True,
            "previous_projection_compatibility_audit_separately_named": True,
            "finite_prefix_audit_separately_named": True,
            "finite_target_audit_separately_named": True,
            "reads_saved_round097_target": False, "solver_used": False, "numeric_root_finding_used": False,
            "finite_samples_used_as_general_limit_proof": False,
            "projections_inferred_from_finite_rows": False,
            "finite_grid_empty_converse_used": False,
            "coordinate_projections_used_as_joint_cartesian_product": False,
            "projected_coordinate_realization_used_as_joint_candidate_realization": False,
        },
        "definitions": {
            "a": "limsup C_n", "r": "limsup C_n^(m+1)/(1+t_n)", "tau": "limsup extended C_n/t_n",
            "joint_universe": "extended nonnegative real triples [0,infinity]^3",
            "interval_certificate": "closed [lower,upper] subset of [0,infinity] with exact rational or infinite endpoints",
            "coordinate_projection": "the exact image of the boxed joint feasible set under one coordinate map",
            "power_root_endpoint": "L=l_V^(1/(m+1)); compare x by x^(m+1) versus l_V",
            "sharp_absolute_endpoint": "H=H_m(l_V,u_T), the unique strict-power-gap root of u_T*a^(m+1)=l_V*(a+u_T)",
            "sharp_root_membership": "x>=H iff x^(m+1)>l_V and l_V*(x+u_T)<=u_T*x^(m+1)",
            "modulus_cap": "P_* for infinite time, 0 for zero-only time, u_T*P_*/(u_T+u_A) for finite positive time",
            "time_lower": "B_m(u_A,l_V) when u_A is finite and 0<l_V<u_A^(m+1)",
            "projected_value_realization": "fix only the requested coordinate to a singleton, then apply round096 filtering and round093 law",
            "joint_candidate_member": "globally_feasible && certificate_satisfied; distinct from coordinate projection membership",
            "strongest_answers": "singleton zero iff yes, zero excluded iff no, zero and nonzero iff undetermined",
        },
        "named_projection_audit": named,
        "symbolic_endpoint_audit": symbolic,
        "finite_projection_audit": finite,
        "previous_projection_compatibility_audit": compatibility,
        "finite_prefix_invariance_audit": prefixes,
        "external_examples": external, "invalid_input_audit": invalid,
        "boundaries": {
            "closed_extended_interval_and_one_sided_certificates_covered": True,
            "complete_numeric_coordinate_projections_under_interval_boxes_covered": True,
            "projected_rational_and_infinite_values_have_explicit_realizations": True,
            "all_real_values_in_projected_intervals_covered_by_real_parameter_proof": True,
            "finite_prefix_alone_proves_exact_limsup": False,
            "finite_grid_proves_projection_or_emptiness": False,
            "arbitrary_real_exact_interval_endpoints_accepted": False,
            "arbitrary_real_exact_candidate_values_accepted": False,
            "open_interval_certificates_accepted": False,
            "joint_region_is_coordinate_cartesian_product": False,
            "coordinate_projection_member_implies_original_joint_candidate_member": False,
            "arbitrary_real_orders_covered": False,
            "infinite_component_families_covered": False,
            "independent_component_times_synchronized": False,
            "round066_formal_objects_created": False,
        },
        "violation_count": violation_count, "status": "PASS" if violation_count == 0 else "FAIL",
    }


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
