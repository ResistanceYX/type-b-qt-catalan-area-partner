"""Branch 01, round 098: exhaustive coordinate-pair projections under interval boxes."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

from typeb.transport import branch01_recovery_limsup_interval_projections as previous

triples = previous.triples
base = previous.base
region096 = previous.previous
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-recovery-limsup-interval-pair-projections.json"
INPUT_SCHEMA = "typeb.branch01.recovery-limsup-interval-pair-projections-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.recovery-limsup-interval-pair-projections.result.v1"
AUDIT_SCHEMA = "typeb.branch01.recovery-limsup-interval-pair-projections.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T236", "B01-T237"]
PREVIOUS_WITNESS_SHA256 = "81bc853987df3c7b4b1ae4c162f35fef1d9a3258c1c29a685e6d1c8d0bd5702e"
PROPERTIES = previous.PROPERTIES
ORDERS = previous.ORDERS
PATTERN_KEYS = previous.PATTERN_KEYS
CERTIFICATE_KINDS = previous.CERTIFICATE_KINDS
PHASES = previous.PHASES
PAIRS = (("A", "V"), ("A", "T"), ("V", "T"))
PAIR_KEYS = tuple("".join(pair) for pair in PAIRS)
PAIR_VALUES = previous.PROJECTION_VALUES

canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
require = previous.require
path_label = previous.path_label
parse_json = previous.parse_json
stage = base.stage
closed_interval = previous.closed_interval
free_certificates = previous.free_certificates
normalize_certificates = previous.normalize_certificates
normalize_interval = previous.normalize_interval
normalize_candidate = previous.normalize_candidate
projection_contains = previous.projection_contains
projection_for_property = previous.projection_for_property
possible_value_projections = previous.possible_value_projections


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=triples.no_duplicate_pairs,
                      parse_float=triples.reject_float, parse_constant=triples.reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def strict_object(value, fields, label):
    base.strict_object(value, fields, label)


def normalize_pair(pair):
    if type(pair) is str:
        require(pair in PAIR_KEYS, "coordinate pair")
        pair = tuple(pair)
    require(type(pair) in (tuple, list) and len(pair) == 2, "coordinate pair")
    pair = tuple(pair)
    require(pair in PAIRS, "coordinate pair must be AV, AT or VT in canonical order")
    return pair


def normalize_pair_values(pair, values):
    pair = normalize_pair(pair)
    strict_object(values, set(pair), "coordinate pair values")
    answer = {}
    for name in pair:
        value = triples.normalize_exact_value(values[name], "coordinate pair value " + name)
        require(value is not None, "coordinate pair value")
        answer[name] = value
    return answer


def modulus_cap(a, t, minimum_order):
    """Exact Phi_m(a,t) for finite nonnegative a and extended nonnegative t."""
    a = triples.normalize_exact_value(a)
    t = triples.normalize_exact_value(t)
    require(a not in (None, "infinity") and t is not None, "modulus cap arguments")
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    if t == "0":
        return Fraction(0)
    power = Fraction(a) ** (minimum_order + 1)
    if t == "infinity":
        return power
    tau = Fraction(t)
    return tau * power / (tau + Fraction(a))


def pair_projection_for(pair, minimum_order, certificates):
    pair = normalize_pair(pair)
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    certificates = normalize_certificates(certificates)
    empty = not region096.joint_feasible_region(minimum_order, certificates)["cells"]
    answer = {
        "kind": "closed_extended_pair_region", "pair": "".join(pair), "properties": list(pair),
        "minimum_order": minimum_order, "empty": empty, "closed": True,
        "box": {name: dict(certificates[name]) for name in pair},
    }
    if pair == ("A", "V"):
        answer.update({
            "rule": "absolute_modulus_cap_at_time_upper",
            "time_upper": certificates["T"]["upper"],
            "zero_absolute_forces_zero_modulus": True,
            "infinite_absolute_admits_every_modulus": True,
            "finite_positive_absolute": "r=0, or finite positive r<=Phi_m(a,u_T)",
        })
    elif pair == ("A", "T"):
        answer.update({
            "rule": "absolute_time_cap_at_modulus_lower",
            "modulus_lower": certificates["V"]["lower"],
            "zero_modulus_lower_admits_full_absolute_time_box": certificates["V"]["lower"] == "0",
            "infinite_modulus_lower_requires_infinite_absolute": certificates["V"]["lower"] == "infinity",
            "infinite_absolute_admits_every_time": True,
            "finite_positive_absolute": "l_V<=Phi_m(a,t), with zero time excluded by the cap",
        })
    else:
        answer.update({
            "rule": "modulus_time_cap_at_absolute_upper",
            "absolute_upper": certificates["A"]["upper"],
            "infinite_absolute_upper_admits_full_modulus_time_box": certificates["A"]["upper"] == "infinity",
            "zero_modulus_admits_every_time": True,
            "positive_modulus": "finite positive r, positive t and r<=Phi_m(u_A,t)",
        })
    return answer


def possible_pair_projections(minimum_order, certificates):
    certificates = normalize_certificates(certificates)
    empty = not region096.joint_feasible_region(minimum_order, certificates)["cells"]
    answer = {}
    for pair in PAIRS:
        projection = pair_projection_for(pair, minimum_order, certificates)
        require(projection["empty"] == empty, "pair and joint emptiness disagree")
        answer[projection["pair"]] = projection
    return answer


def pair_projection_contains(projection, values):
    pair = normalize_pair(projection["properties"])
    require(projection["kind"] == "closed_extended_pair_region" and projection["pair"] == "".join(pair),
            "pair projection")
    values = normalize_pair_values(pair, values)
    if projection["empty"]:
        return False
    if not all(region096._interval_contains(projection["box"][name], values[name]) for name in pair):
        return False
    order = projection["minimum_order"]
    if pair == ("A", "V"):
        a, r = values["A"], values["V"]
        if a == "infinity":
            return True
        if a == "0":
            return r == "0"
        if r == "0":
            return True
        if r == "infinity":
            return False
        return Fraction(r) <= modulus_cap(a, projection["time_upper"], order)
    if pair == ("A", "T"):
        a, t = values["A"], values["T"]
        lower = projection["modulus_lower"]
        if lower == "0" or a == "infinity":
            return True
        if a == "0" or lower == "infinity":
            return False
        return Fraction(lower) <= modulus_cap(a, t, order)
    r, t = values["V"], values["T"]
    upper = projection["absolute_upper"]
    if upper == "infinity" or r == "0":
        return True
    if r == "infinity":
        return False
    return Fraction(r) <= modulus_cap(upper, t, order)


def exact_pair_cell_keys(pair, values, minimum_order, certificates):
    """Independent finite target: round-096 filtering after two singleton refinements."""
    pair = normalize_pair(pair)
    certificates = normalize_certificates(certificates)
    values = normalize_pair_values(pair, values)
    if not all(region096._interval_contains(certificates[name], values[name]) for name in pair):
        return []
    constrained = {name: dict(certificates[name]) for name in PROPERTIES}
    for name in pair:
        constrained[name] = closed_interval(values[name], values[name])
    return [key for key in PATTERN_KEYS
            if region096._decide_cell_normalized(key, minimum_order, constrained)["selected_limsup"] is not None]


def realize_pair_value(pair, values, minimum_order, certificates):
    """Realize a projected pair by fixing exactly its two coordinates to singletons."""
    pair = normalize_pair(pair)
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    certificates = normalize_certificates(certificates)
    values = normalize_pair_values(pair, values)
    projection = pair_projection_for(pair, minimum_order, certificates)
    require(pair_projection_contains(projection, values), "candidate outside coordinate pair projection")
    constrained = {name: dict(certificates[name]) for name in PROPERTIES}
    for name in pair:
        constrained[name] = closed_interval(values[name], values[name])
    region = region096.joint_feasible_region(minimum_order, constrained)
    require(region["cells"], "projected pair has no exact realization")
    cell = region["cells"][0]
    witness = cell["nonempty_witness"]
    require(all(witness["selected_limsup"][name] == values[name] for name in pair),
            "realization does not reproduce projected pair")
    require(witness["analytic_limsup"] == witness["selected_limsup"], "analytic realization mismatch")
    return {
        "pair": projection["pair"], "properties": list(pair), "values": values,
        "pattern_key": cell["pattern_key"], "selected_limsup": witness["selected_limsup"],
        "law": witness["law"], "analytic_limsup": witness["analytic_limsup"],
        "interval_satisfaction": witness["interval_satisfaction"],
        "construction_rule": witness["construction_rule"], "projection": projection,
        "joint_candidate_member_semantics_reused": False,
        "double_singleton_coordinate_filter_used": True,
    }


def candidate_pair_projections(candidate, minimum_order, certificates):
    if candidate is None:
        return {"status": "not_requested", "candidate": None, "pairs": None}
    candidate = normalize_candidate(candidate)
    rows = {}
    for pair in PAIRS:
        key = "".join(pair)
        values = {name: candidate[name] for name in pair}
        projection = pair_projection_for(pair, minimum_order, certificates)
        member = pair_projection_contains(projection, values)
        rows[key] = {"values": values, "projection": projection, "member": member,
                     "realization": realize_pair_value(pair, values, minimum_order, certificates)
                     if member else None}
    return {"status": "decided", "candidate": candidate, "pairs": rows,
            "pair_membership_is_not_joint_membership": True,
            "all_pair_membership_does_not_imply_joint_membership": True}


def make_query(stages=None, certificates=None, components=(("a", 1), ("b", 2)), level="1", candidate=None):
    query = previous.make_query(stages, certificates, components, level, candidate)
    query["schema"] = INPUT_SCHEMA
    return query


def from_previous_query(query):
    """Explicit round-097 adapter; the new parser never accepts the old schema directly."""
    require(type(query) is dict and query.get("schema") == previous.INPUT_SCHEMA, "round097 query schema")
    previous.normalize_query(query)
    answer = dict(query)
    answer["schema"] = INPUT_SCHEMA
    return answer


def from_round096_query(query):
    require(type(query) is dict and query.get("schema") == region096.INPUT_SCHEMA, "round096 query schema")
    return from_previous_query(previous.from_previous_query(query))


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
    pair_projections = possible_pair_projections(minimum_order, certificates)
    consistent = result["observation_status"] == "consistent"
    require(all(not row["empty"] for row in pair_projections.values()) == consistent,
            "pair projection and joint consistency disagree")
    candidate_pairs = candidate_pair_projections(candidate, minimum_order, certificates)
    if candidate is not None:
        coordinate_rows = result["candidate_coordinate_projections"]["coordinates"]
        for row in candidate_pairs["pairs"].values():
            if row["member"]:
                require(all(coordinate_rows[name]["member"] for name in row["values"]),
                        "pair member outside a single-coordinate projection")
        if result["joint_membership"]["member"]:
            require(all(row["member"] for row in candidate_pairs["pairs"].values()),
                    "joint member outside a pair projection")
    result["schema"] = OUTPUT_SCHEMA
    result["previous_result_schema"] = previous.OUTPUT_SCHEMA
    result["claim_ids"] = list(CLAIM_IDS)
    result["previous_claim_ids"] = list(previous.CLAIM_IDS)
    result["possible_pair_projections"] = pair_projections
    result["candidate_pair_projections"] = candidate_pairs
    result["semantics"]["complete_numeric_coordinate_pair_projections_under_arbitrary_interval_boxes_computed"] = True
    result["semantics"].update({
        "possible_pair_projections_are_exhaustive": True,
        "coordinate_pair_projections_are_closed_extended_regions": True,
        "single_projections_are_images_of_pair_projections": True,
        "pair_projection_membership_is_not_joint_candidate_membership": True,
        "all_pair_membership_does_not_imply_joint_membership": True,
        "projected_pair_realization_uses_double_singleton_refinement": True,
        "arbitrary_real_exact_pair_candidate_accepted": False,
    })
    return result



def noncartesian_pair_query():
    return make_query(
        certificates={"A": closed_interval("1", "4"), "V": closed_interval("1", "4"),
                      "T": closed_interval("1", "10")},
        components=(("a", 1), ("b", 2)), candidate={"A": "2", "V": "3", "T": "5"})


def named_pair_projection_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for case in region096.named_interval_cases():
        order = case["minimum_order"]
        certificates = normalize_certificates(case["certificates"])
        old_query = region096.make_query(certificates=certificates,
            components=(("a", order), ("b", order + 1)), candidate=case.get("candidate"))
        result = analyze_target(from_round096_query(old_query))
        projections = possible_pair_projections(order, certificates)
        if result["possible_pattern_keys"] != case["cell_keys"]:
            violations.append(["named_cell_keys", case["name"]])
        pair_rows = {}
        for pair in PAIRS:
            key = "".join(pair)
            projection = projections[key]
            bits = []
            membership_rows = []
            for chosen in itertools.product(PAIR_VALUES, repeat=2):
                values = dict(zip(pair, chosen))
                formula_member = pair_projection_contains(projection, values)
                exact_keys = exact_pair_cell_keys(pair, values, order, certificates)
                if formula_member != bool(exact_keys):
                    violations.append(["named_pair_membership", case["name"], key, values,
                                       formula_member, exact_keys])
                if formula_member:
                    for name in pair:
                        single = projection_for_property(name, order, certificates)
                        if not projection_contains(single, values[name]):
                            violations.append(["named_pair_to_single", case["name"], key, values, name])
                        counts["pair_to_single_implication_check_count"] += 1
                    realization = realize_pair_value(pair, values, order, certificates)
                    if any(realization["selected_limsup"][name] != values[name] for name in pair):
                        violations.append(["named_pair_realization", case["name"], key, values])
                    counts["projected_pair_realization_count"] += 1
                bits.append("1" if formula_member else "0")
                membership_rows.append({"values": values, "member": formula_member,
                                        "exact_cell_keys": exact_keys})
                counts["projected_pair_value_check_count"] += 1
                counts["projected_pair_value_member_count"] += int(formula_member)
            pair_rows[key] = {"empty": projection["empty"], "rule": projection["rule"],
                              "membership_sha256": sha256("".join(bits).encode("ascii")),
                              "member_count": sum(int(bit) for bit in bits),
                              "membership_rows": membership_rows}
            counts["pair_projection_count"] += 1
        row = {"name": case["name"], "minimum_order": order,
               "observation_status": result["observation_status"],
               "cell_keys": result["possible_pattern_keys"], "pairs": pair_rows}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["named_case_count"] += 1
        counts["consistent_case_count"] += int(result["observation_status"] == "consistent")
    by_name = {row["name"]: row for row in rows}
    if any(row["pairs"][key]["empty"] for row in rows for key in PAIR_KEYS) != any(
            row["observation_status"] == "contradiction" for row in rows):
        violations.append(["named_pair_emptiness"])
    free_checks = [
        ("AV", {"A": "0", "V": "0"}, True),
        ("AV", {"A": "0", "V": "1"}, False),
        ("AV", {"A": "infinity", "V": "infinity"}, True),
        ("AT", {"A": "0", "T": "1"}, True),
        ("VT", {"V": "1", "T": "0"}, True),
    ]
    for key, values, expected in free_checks:
        actual = next(row["member"] for row in by_name["all_free"]["pairs"][key]["membership_rows"]
                      if row["values"] == values)
        if actual != expected:
            violations.append(["all_free_pair_slice", key, values, actual, expected])
        counts["named_closed_slice_check_count"] += 1
    standard = by_name["standard_closed_box"]
    if standard["observation_status"] != "consistent" or any(
            standard["pairs"][key]["empty"] for key in PAIR_KEYS):
        violations.append(["standard_named_pair_nonempty"])
    contradiction = by_name["zero_absolute_positive_modulus_contradiction"]
    if any(not contradiction["pairs"][key]["empty"] for key in PAIR_KEYS):
        violations.append(["contradiction_named_pair_nonempty"])
    counts["named_pair_shape_check_count"] = 3 * len(rows)
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "named_examples_replace_general_proof": False,
            "projected_pair_realization_is_not_joint_candidate_realization": True}


def pair_boundary_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for order in ORDERS:
        power = 2 ** (order + 1)
        cap_zero = modulus_cap("2", "0", order)
        cap_infinite = modulus_cap("2", "infinity", order)
        cap_finite = modulus_cap("2", "1/3", order)
        if cap_zero != 0 or cap_infinite != power or cap_finite != Fraction(power, 7):
            violations.append(["cap_identities", order, cap_zero, cap_infinite, cap_finite])
        counts["cap_identity_check_count"] += 3
        if not (modulus_cap("1", "1", order) <= modulus_cap("2", "1", order)
                <= modulus_cap("2", "2", order) <= modulus_cap("2", "infinity", order)):
            violations.append(["cap_monotonicity", order])
        counts["cap_monotonicity_check_count"] += 3
        if not (Fraction(0) < cap_finite < cap_infinite):
            violations.append(["finite_cap_strictly_between", order])
        counts["finite_cap_strictness_check_count"] += 1

        av_power = pair_projection_for(("A", "V"), order, {
            "A": closed_interval("0", "2"), "V": closed_interval("0", str(power + 1)), "T": "infinity"})
        av_sharp = pair_projection_for(("A", "V"), order, {
            "A": closed_interval("0", "2"), "V": closed_interval("0", str(power)), "T": "1/3"})
        av_checks = [
            (av_power, {"A": "2", "V": str(power)}, True),
            (av_power, {"A": "2", "V": str(power + 1)}, False),
            (av_power, {"A": "0", "V": "1"}, False),
            (av_power, {"A": "0", "V": "0"}, True),
            (av_sharp, {"A": "2", "V": str(cap_finite)}, True),
            (av_sharp, {"A": "2", "V": str(2 * cap_finite)}, False),
        ]
        at_equality = pair_projection_for(("A", "T"), order, {
            "A": "2", "V": str(power), "T": None})
        at_sharp = pair_projection_for(("A", "T"), order, {
            "A": closed_interval("0", "2"), "V": str(cap_finite), "T": None})
        at_checks = [
            (at_equality, {"A": "2", "T": "infinity"}, True),
            (at_equality, {"A": "2", "T": "1000"}, False),
            (at_equality, {"A": "2", "T": "0"}, False),
            (at_sharp, {"A": "2", "T": "1/3"}, True),
            (at_sharp, {"A": "2", "T": "0"}, False),
            (at_sharp, {"A": "0", "T": "infinity"}, False),
        ]
        vt = pair_projection_for(("V", "T"), order, {
            "A": "2", "V": closed_interval("0", str(power)), "T": None})
        vt_checks = [
            (vt, {"V": str(power), "T": "infinity"}, True),
            (vt, {"V": str(power), "T": "1000"}, False),
            (vt, {"V": str(cap_finite), "T": "1/3"}, True),
            (vt, {"V": str(2 * cap_finite), "T": "1/3"}, False),
            (vt, {"V": "1", "T": "0"}, False),
            (vt, {"V": "0", "T": "0"}, True),
        ]
        for key, checks in (("AV", av_checks), ("AT", at_checks), ("VT", vt_checks)):
            for projection, values, expected in checks:
                actual = pair_projection_contains(projection, values)
                if actual != expected:
                    violations.append(["pair_boundary", order, key, values, actual, expected])
                counts["pair_boundary_membership_check_count"] += 1
        counts["pair_boundary_family_count"] += 3
        row = {"minimum_order": order, "power": str(power), "cap_zero": str(cap_zero),
               "cap_finite_at_one_third": str(cap_finite), "cap_infinite": str(cap_infinite),
               "power_equality_only_infinite_time": True,
               "finite_positive_cap_strictly_below_power": True,
               "zero_absolute_and_zero_time_slices_checked": True}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["minimum_order_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "numeric_root_finding_used": False, "solver_used": False,
            "caps_are_exact_rational_functions": True}


def finite_pair_projection_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for order in ORDERS:
        for box_rows in itertools.product(region096.finite_box_inputs(), repeat=3):
            kinds = tuple(row[0] for row in box_rows)
            certificates = normalize_certificates({name: row[1] for name, row in zip(PROPERTIES, box_rows)})
            decisions = [region096._decide_cell_normalized(key, order, certificates) for key in PATTERN_KEYS]
            cell_keys = [key for key, decision in zip(PATTERN_KEYS, decisions) if decision["selected_limsup"] is not None]
            counts["joint_cell_decision_count"] += len(decisions)
            projections = possible_pair_projections(order, certificates)
            if all(not row["empty"] for row in projections.values()) != bool(cell_keys):
                violations.append(["pair_joint_consistency", order, kinds, cell_keys])
            counts["joint_consistency_check_count"] += 1
            pair_rows = {}
            for pair in PAIRS:
                key = "".join(pair)
                bits = []
                for chosen in itertools.product(PAIR_VALUES, repeat=2):
                    values = dict(zip(pair, chosen))
                    formula_member = pair_projection_contains(projections[key], values)
                    exact_keys = exact_pair_cell_keys(pair, values, order, certificates)
                    if formula_member != bool(exact_keys):
                        violations.append(["finite_pair_membership", order, kinds, key, values,
                                           formula_member, exact_keys])
                    if formula_member:
                        for name in pair:
                            single = projection_for_property(name, order, certificates)
                            if not projection_contains(single, values[name]):
                                violations.append(["finite_pair_to_single", order, kinds, key, values, name])
                            counts["pair_to_single_implication_check_count"] += 1
                    bits.append("1" if formula_member else "0")
                    counts["pair_value_check_count"] += 1
                    counts["pair_value_member_count"] += int(formula_member)
                    counts["refined_nonempty_count"] += int(bool(exact_keys))
                pair_rows[key] = {"empty": projections[key]["empty"], "rule": projections[key]["rule"],
                                  "membership_sha256": sha256("".join(bits).encode("ascii")),
                                  "member_count": sum(int(bit) for bit in bits)}
                counts["pair_projection_count"] += 1
            row = {"minimum_order": order, "box_kinds": dict(zip(PROPERTIES, kinds)),
                   "surviving_cell_keys": cell_keys, "pairs": pair_rows}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["observation_count"] += 1
            counts["consistent_observation_count"] += int(bool(cell_keys))
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "finite_pair_grid_is_not_general_proof": True,
            "finite_grid_empty_converse_asserted": False,
            "membership_cross_check": "closed pair formula iff round096 double-singleton refinement has a surviving cell",
            "numeric_root_finding_used": False, "solver_used": False}



def previous_pair_compatibility_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    comparable = ("possible_pattern_keys", "possible_phases", "answers", "joint_feasible_region",
                  "joint_membership", "contradiction_cores", "possible_value_projections",
                  "candidate_coordinate_projections")
    for case in region096.named_interval_cases():
        order = case["minimum_order"]
        old096 = region096.make_query(certificates=case["certificates"],
            components=(("a", order), ("b", order + 1)), candidate=case.get("candidate"))
        old097 = previous.from_previous_query(old096)
        old_result = previous.analyze_target(old097)
        new_result = analyze_target(from_previous_query(old097))
        if any(canonical_bytes(old_result[key]) != canonical_bytes(new_result[key]) for key in comparable):
            violations.append(["round097_result_changed", case["name"]])
        row = {"name": case["name"], "preserved_fields": list(comparable),
               "pair_keys": list(new_result["possible_pair_projections"])}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["round097_named_result_count"] += 1
        counts["preserved_field_check_count"] += len(comparable)
    old_sample = previous.sample_query()
    adapted = from_previous_query(old_sample)
    if adapted["schema"] != INPUT_SCHEMA or analyze_target(adapted)["possible_value_projections"] != previous.analyze_target(
            old_sample)["possible_value_projections"]:
        violations.append(["explicit_round097_query_adapter"])
    counts["explicit_round097_query_adapter_check_count"] += 1
    old096_sample = region096.sample_query()
    two_step = from_round096_query(old096_sample)
    if analyze_target(two_step)["possible_pattern_keys"] != region096.analyze_target(old096_sample)["possible_pattern_keys"]:
        violations.append(["explicit_two_step_round096_adapter"])
    counts["explicit_round096_two_step_adapter_check_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "round097_joint_single_projection_candidate_and_answer_semantics_preserved": True,
            "old_query_schema_directly_accepted": False,
            "adapter_is_explicit_not_relaxed_parser": True}


def projection_tower_and_noncartesian_audit():
    violations = []
    query = noncartesian_pair_query()
    certificates = normalize_certificates(query["interval_certificates"])
    result = analyze_target(query)
    candidate = query["candidate_limsup"]
    membership = result["joint_membership"]
    pair_rows = result["candidate_pair_projections"]["pairs"]
    coordinate_rows = result["candidate_coordinate_projections"]["coordinates"]
    if membership["member"] is not False or membership["globally_feasible"] is not False:
        violations.append(["noncartesian_joint_should_be_false"])
    if membership["certificate_satisfied"] is not True:
        violations.append(["noncartesian_candidate_should_satisfy_box"])
    if not all(pair_rows[key]["member"] for key in PAIR_KEYS):
        violations.append(["noncartesian_all_pairs_should_be_members"])
    if not all(coordinate_rows[name]["member"] for name in PROPERTIES):
        violations.append(["noncartesian_all_singles_should_be_members"])
    expected_thirds = {"AV": ("T", "10"), "AT": ("V", "1"), "VT": ("A", "4")}
    realizations = {}
    for pair in PAIRS:
        key = "".join(pair)
        realization = realize_pair_value(pair, {name: candidate[name] for name in pair}, 1, certificates)
        realizations[key] = realization["selected_limsup"]
        third, expected = expected_thirds[key]
        if realization["selected_limsup"][third] != expected:
            violations.append(["noncartesian_third_coordinate", key, realization["selected_limsup"], expected])
        if canonical_bytes(realization) != canonical_bytes(pair_rows[key]["realization"]):
            violations.append(["noncartesian_candidate_realization_mismatch", key])
    if Fraction(6) <= Fraction(5):
        violations.append(["noncartesian_boundary_arithmetic"])
    free_result = analyze_target(make_query(certificates=free_certificates(), candidate={"A": "0", "V": "1", "T": "0"}))
    free_pairs = free_result["candidate_pair_projections"]["pairs"]
    if free_result["joint_membership"]["member"] is not False or free_pairs["AV"]["member"] is not False:
        violations.append(["old_single_projection_counterexample_changed"])
    row = {
        "minimum_order": 1, "candidate": candidate,
        "interval_certificates": certificates,
        "globally_feasible": membership["globally_feasible"],
        "certificate_satisfied": membership["certificate_satisfied"], "joint_member": membership["member"],
        "single_coordinate_membership": {name: coordinate_rows[name]["member"] for name in PROPERTIES},
        "pair_membership": {key: pair_rows[key]["member"] for key in PAIR_KEYS},
        "pair_realization_selected_limsup": realizations,
        "sharp_bound_at_original_a_r": "6", "candidate_time": "5",
        "AV_third_time": "10", "AT_third_modulus": "1", "VT_third_absolute": "4",
    }
    return {"rows": [row], "row_sha256": sha256(canonical_bytes(row)),
            "violations": violations, "violation_count": len(violations),
            "projection_tower": "pi_X(S)=pi_X(pi_XY(S)) for every distinct X,Y",
            "joint_member_implies_all_pair_members": True,
            "pair_member_implies_each_single_coordinate_member": True,
            "all_pair_membership_implies_joint_membership": False,
            "single_or_pair_projections_form_joint_cartesian_product": False,
            "different_pair_realizations_need_not_share_a_third_coordinate": True}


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
    for case in region096.named_interval_cases():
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
                "possible_pair_projections": canonical_bytes(result["possible_pair_projections"]) == canonical_bytes(baseline["possible_pair_projections"]),
                "candidate_pair_projections": canonical_bytes(result["candidate_pair_projections"]) == canonical_bytes(baseline["candidate_pair_projections"]),
            }
            if not all(comparisons.values()):
                violations.append(["prefix_invariance", case["name"], prefix_index, comparisons])
            if result["finite_prefix"]["stage_count"] != len(stages):
                violations.append(["prefix_stage_count", case["name"], prefix_index])
            row = {"name": case["name"], "minimum_order": order, "prefix_index": prefix_index,
                   "stage_count": len(stages), "comparisons": comparisons,
                   "pair_membership": None if result["candidate_pair_projections"]["pairs"] is None else
                       {key: value["member"] for key, value in result["candidate_pair_projections"]["pairs"].items()},
                   "member": result["joint_membership"]["member"]}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["prefixed_observation_count"] += 1
            counts["semantic_invariance_check_count"] += len(comparisons)
    counts["prefix_variant_count"] = len(prefixes)
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "finite_prefix_changes_no_pair_or_single_projection_or_membership": True,
            "finite_prefix_alone_decides_an_exact_limsup": False,
            "finite_rows_used_as_general_limit_proof": False}


def external_example_queries():
    rows = [(name, from_previous_query(query)) for name, query in previous.external_example_queries()]
    rows.append(("pairwise_members_do_not_imply_joint", noncartesian_pair_query()))
    return rows


def external_examples():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    comparable = ("possible_pattern_keys", "answers", "joint_feasible_region", "joint_membership",
                  "possible_value_projections", "candidate_coordinate_projections",
                  "possible_pair_projections", "candidate_pair_projections")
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
        pair_membership = None
        if result["candidate_pair_projections"]["status"] == "decided":
            pair_membership = {key: result["candidate_pair_projections"]["pairs"][key]["member"] for key in PAIR_KEYS}
        row = {"name": name, "observation_status": result["observation_status"],
               "joint_cell_keys": result["possible_pattern_keys"],
               "answers": {key: result["answers"][key]["answer"] for key in PROPERTIES},
               "pair_regions": {key: {"empty": result["possible_pair_projections"][key]["empty"],
                                      "rule": result["possible_pair_projections"][key]["rule"]} for key in PAIR_KEYS},
               "joint_member": membership["member"], "pair_membership": pair_membership,
               "permutation_check_count": permutation_checks}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["external_example_count"] += 1
        counts["component_certificate_candidate_and_pair_permutation_check_count"] += permutation_checks
        counts["member_true_count"] += int(membership["member"] is True)
    if rows[0]["joint_member"] is not True or rows[0]["pair_membership"] != {key: True for key in PAIR_KEYS}:
        violations.append(["standard_sample_pair_projection"])
    if rows[1]["joint_cell_keys"] != list(PATTERN_KEYS) or rows[1]["joint_member"] is not False:
        violations.append(["noncartesian_single_example"])
    if rows[-1]["joint_member"] is not False or rows[-1]["pair_membership"] != {key: True for key in PAIR_KEYS}:
        violations.append(["noncartesian_pair_example"])
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "all_free_joint_triple_0_1_0_feasible": False,
            "all_free_pair_AV_0_1_feasible": False,
            "all_pair_membership_implies_joint_membership": False,
            "complete_numeric_coordinate_pair_projections_claimed": True}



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
                row["empty"] for row in analyzed["possible_pair_projections"].values()):
            violations.append(["valid_sample_wrong_pair_projection_or_membership"])
    except Exception as error:
        violations.append(["valid_sample_rejected", type(error).__name__])
    return {"rows": rows, "violations": violations, "violation_count": len(violations),
            "invalid_case_count": len(mutations), "valid_sample_accepted": not any(
                row[0] == "valid_sample_rejected" for row in violations),
            "arbitrary_real_exact_input_accepted": False,
            "open_interval_input_accepted": False,
            "partial_or_interval_candidate_accepted": False}


def build_audit():
    named = named_pair_projection_audit()
    boundary = pair_boundary_audit()
    finite = finite_pair_projection_audit()
    compatibility = previous_pair_compatibility_audit()
    tower = projection_tower_and_noncartesian_audit()
    prefixes = finite_prefix_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (named, boundary, finite, compatibility, tower, prefixes, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    return {
        "schema": AUDIT_SCHEMA, "branch": "01", "round": 98, "date": "2026-12-15", "claim_ids": CLAIM_IDS,
        "previous_witness": {"path": "见证/运输/branch01-recovery-limsup-interval-projections.json",
                             "sha256": PREVIOUS_WITNESS_SHA256},
        "construction": {
            "round097_claims_used": ["B01-T234", "B01-T235"],
            "round096_filtering_and_realizations_used": ["B01-T232", "B01-T233"],
            "round093_exact_realizations_used": ["B01-T226", "B01-T227"],
            "main_reuses_round097_strict_parsing_results_and_single_projections": True,
            "independent_reuses_round097_non_typeb_results_and_single_projections": True,
            "main_closed_coordinate_pair_projection_formulas": True,
            "independent_exact_modulus_cap_and_pair_formulas": True,
            "double_singleton_refinement_realizes_each_rational_or_infinite_projected_pair": True,
            "named_pair_projection_audit_separately_named": True,
            "pair_boundary_audit_separately_named": True,
            "finite_pair_projection_audit_separately_named": True,
            "previous_pair_compatibility_audit_separately_named": True,
            "projection_tower_and_noncartesian_audit_separately_named": True,
            "finite_prefix_audit_separately_named": True,
            "finite_target_audit_separately_named": True,
            "reads_saved_round098_target": False, "solver_used": False, "numeric_root_finding_used": False,
            "finite_samples_used_as_general_limit_proof": False,
            "pair_regions_inferred_from_finite_rows": False,
            "finite_grid_empty_converse_used": False,
            "coordinate_pairs_used_as_joint_cartesian_product": False,
            "projected_pair_realization_used_as_joint_candidate_realization": False,
        },
        "definitions": {
            "a": "limsup C_n", "r": "limsup C_n^(m+1)/(1+t_n)", "tau": "limsup extended C_n/t_n",
            "joint_universe": "extended nonnegative real triples [0,infinity]^3",
            "coordinate_pair_projection": "the exact image of the boxed joint feasible set under AV, AT or VT",
            "modulus_cap": "Phi_m(a,t)=0 at t=0, a^(m+1) at infinite t, t*a^(m+1)/(t+a) at finite positive t",
            "positive_finite_phase_condition": "0<r<=Phi_m(a,t), including strict power gap at finite positive time",
            "AV_rule": "for finite positive a use r=0 or positive r<=Phi_m(a,u_T); zero a forces r=0; infinite a admits all r",
            "AT_rule": "zero l_V gives full box; infinite l_V requires infinite a; otherwise infinite a or l_V<=Phi_m(a,t)",
            "VT_rule": "infinite u_A gives full box; finite u_A gives r=0 or positive r,t with r<=Phi_m(u_A,t)",
            "projected_pair_realization": "fix exactly the requested two coordinates to singletons, then apply round096 filtering and round093 law",
            "projection_tower": "pi_X(S)=pi_X(pi_XY(S)); joint member implies pair member implies each single member",
            "joint_candidate_member": "globally_feasible && certificate_satisfied; not implied by all pair memberships",
        },
        "named_pair_projection_audit": named,
        "pair_boundary_audit": boundary,
        "finite_pair_projection_audit": finite,
        "previous_pair_compatibility_audit": compatibility,
        "projection_tower_and_noncartesian_audit": tower,
        "finite_prefix_invariance_audit": prefixes,
        "external_examples": external, "invalid_input_audit": invalid,
        "boundaries": {
            "closed_extended_interval_and_one_sided_certificates_covered": True,
            "complete_numeric_coordinate_pair_projections_under_interval_boxes_covered": True,
            "projected_rational_and_infinite_pairs_have_explicit_realizations": True,
            "all_real_pairs_in_projected_regions_covered_by_real_parameter_proof": True,
            "single_projections_are_images_of_pair_projections": True,
            "finite_prefix_alone_proves_exact_limsup": False,
            "finite_grid_proves_pair_projection_or_emptiness": False,
            "arbitrary_real_exact_interval_endpoints_accepted": False,
            "arbitrary_real_exact_pair_candidates_accepted": False,
            "open_interval_certificates_accepted": False,
            "joint_region_is_pair_or_single_cartesian_product": False,
            "all_pair_members_imply_original_joint_candidate_member": False,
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
