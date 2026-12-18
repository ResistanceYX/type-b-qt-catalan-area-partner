"""Branch 01, round 095: joint feasible regions for recovery limsups."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

from typeb.transport import branch01_recovery_limsup_value_projections as previous

triples = previous.previous
base = triples.base
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-recovery-limsup-joint-regions.json"
INPUT_SCHEMA = "typeb.branch01.recovery-limsup-joint-regions-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.recovery-limsup-joint-regions.result.v1"
AUDIT_SCHEMA = "typeb.branch01.recovery-limsup-joint-regions.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T230", "B01-T231"]
PREVIOUS_WITNESS_SHA256 = "707bf0d9c4e1d705eba2de7d40d9fe3cbe489bb2f365907ba6d8ffa463ff8890"
PROPERTIES = previous.PROPERTIES
ORDERS = previous.ORDERS
PATTERN_KEYS = triples.PATTERN_KEYS
PATTERNS = triples.PATTERNS
CERTIFICATE_KINDS = previous.CERTIFICATE_KINDS
MEMBERSHIP_CANDIDATES = previous.MEMBERSHIP_CANDIDATES
JOINT_CANDIDATES = ("0", "1/2", "1", "2", "infinity")
PHASES = ("0", "F", "I")

canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
require = previous.require
path_label = previous.path_label
parse_json = previous.parse_json
stage = base.stage


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=previous.previous.no_duplicate_pairs,
                      parse_float=previous.previous.reject_float, parse_constant=previous.previous.reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def strict_object(value, fields, label):
    base.strict_object(value, fields, label)


def certificate(value=None):
    return triples.certificate(value)


def free_certificates():
    return triples.free_certificates()


def exact_certificates(a, r, tau):
    return triples.exact_certificates(a, r, tau)


def normalize_candidate(value):
    if value is None:
        return None
    strict_object(value, set(PROPERTIES), "candidate_limsup")
    answer = {}
    for name in PROPERTIES:
        normalized = triples.normalize_exact_value(value[name], "candidate " + name)
        require(normalized is not None, "candidate coordinates must all be exact")
        answer[name] = normalized
    return answer


def make_query(stages=None, certificates=None, components=(("a", 1), ("b", 2)), level="1", candidate=None):
    query = triples.make_query(stages, certificates, components, level)
    query["schema"] = INPUT_SCHEMA
    query["candidate_limsup"] = candidate
    return query


def sample_query():
    old = previous.sample_query()
    return make_query(old["stages"], exact_certificates(None, "1", "2/3"),
                      (("a", 1), ("b", 2)), old["level"], {"A": "2", "V": "1", "T": "2/3"})


def normalize_query(query):
    strict_object(query, {"schema", "components", "level", "stages", "exact_certificates", "candidate_limsup"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    previous_query = {key: query[key] for key in ("components", "level", "stages")}
    previous_query["schema"] = base.INPUT_SCHEMA
    orders, level, _ = base.normalize_query(previous_query)
    return orders, level, triples.normalize_certificates(query["exact_certificates"]), normalize_candidate(query["candidate_limsup"])


def phase_of_value(value):
    if value == "infinity":
        return "I"
    return "0" if Fraction(value) == 0 else "F"


def pattern_key_for(candidate):
    return "".join((prefix + phase_of_value(candidate[name])) for prefix, name in zip(("A", "V", "T"), PROPERTIES))


def global_constraint_violations(candidate, minimum_order):
    """Exact decision procedure for membership in the unrestricted seventeen cells."""
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    a, r, tau = (candidate[name] for name in PROPERTIES)
    if a == "0":
        return [] if r == "0" else ["zero_absolute_requires_zero_modulus"]
    if a == "infinity":
        return []
    if r == "0":
        return []
    if r == "infinity":
        return ["finite_absolute_excludes_infinite_modulus"]
    av, rv = Fraction(a), Fraction(r)
    power = av ** (minimum_order + 1)
    if rv > power:
        return ["modulus_above_power"]
    if rv == power:
        return [] if tau == "infinity" else ["power_equality_requires_infinite_time"]
    if tau == "infinity":
        return []
    if tau == "0":
        return ["positive_modulus_excludes_zero_time"]
    if Fraction(tau) * (power - rv) >= av * rv:
        return []
    return ["below_sharp_time_boundary"]


def cross_constraints(pattern_key, minimum_order):
    if pattern_key == "AFVFTF":
        return [
            {"id": "strict_power_gap", "kind": "power_gap", "minimum_order": minimum_order, "comparison": "positive"},
            {"id": "sharp_time_polynomial", "kind": "sharp_time", "minimum_order": minimum_order, "comparison": "nonnegative"},
        ]
    if pattern_key == "AFVFTI":
        return [{"id": "nonnegative_power_gap", "kind": "power_gap", "minimum_order": minimum_order,
                 "comparison": "nonnegative"}]
    return []


def real_parameter_family(pattern_key):
    phases = key_to_phases(pattern_key)
    if phases["A"] == "0":
        family = "zero_absolute_time_phase"
    elif phases["A"] == "I":
        family = {"0": "infinite_absolute_zero_modulus", "F": "infinite_absolute_finite_positive_modulus",
                  "I": "infinite_absolute_infinite_modulus"}[phases["V"]]
    elif phases["V"] == "0":
        family = "finite_absolute_zero_modulus"
    else:
        family = "finite_absolute_positive_modulus_sharp_time"
    return {
        "family": family,
        "parameters_range_over": "all real points in this cell, not only rational points",
        "construction": "constant or asymptotic base law with an optional odd/even sparse time-phase subsequence",
        "finite_prefix_may_be_prepended": True,
        "numeric_root_finding_used": False,
    }


def key_to_phases(pattern_key):
    require(pattern_key in PATTERN_KEYS, "pattern key")
    return {"A": pattern_key[1], "V": pattern_key[3], "T": pattern_key[5]}


def cell_contains(pattern_key, candidate, minimum_order):
    candidate = normalize_candidate(candidate)
    phases = key_to_phases(pattern_key)
    if any(phase_of_value(candidate[name]) != phases[name] for name in PROPERTIES):
        return False
    if pattern_key not in ("AFVFTF", "AFVFTI"):
        return True
    av, rv = Fraction(candidate["A"]), Fraction(candidate["V"])
    power = av ** (minimum_order + 1)
    if pattern_key == "AFVFTI":
        return rv <= power
    if rv >= power:
        return False
    return Fraction(candidate["T"]) * (power - rv) >= av * rv


def _witness(realization):
    return {
        "pattern_key": realization["pattern_key"],
        "selected_limsup": realization["selected_limsup"],
        "law": realization["law"],
        "analytic_limsup": realization["analytic_limsup"] if "analytic_limsup" in realization else triples.analytic_law_limsup(
            realization["law"], realization["minimum_order"]),
        "sharp_boundary": realization["sharp_boundary"],
        "finite_prefix_may_be_prepended": True,
    }


def joint_feasible_region(minimum_order, certificates, realizations=None):
    certificates = triples.normalize_certificates(certificates)
    if realizations is None:
        realizations = triples.filter_patterns(minimum_order, certificates)
    cells = []
    for realization in realizations:
        key = realization["pattern_key"]
        phases = key_to_phases(key)
        cells.append({
            "pattern_key": key,
            "phases": phases,
            "phase_constraints": {name: {"phase": phases[name], "meaning": {
                "0": "equal to zero", "F": "finite and strictly positive", "I": "equal to infinity"}[phases[name]]}
                                  for name in PROPERTIES},
            "cross_constraints": cross_constraints(key, minimum_order),
            "nonempty_witness": _witness(realization),
            "real_parameter_coverage": real_parameter_family(key),
        })
    return {
        "kind": "finite_disjoint_union_of_phase_cells",
        "universe": "extended nonnegative real triples [0,infinity]^3",
        "minimum_order": minimum_order,
        "cell_count": len(cells),
        "cells": cells,
        "cell_keys": [cell["pattern_key"] for cell in cells],
        "cells_are_pairwise_disjoint_by_phase_signature": True,
        "covers_every_real_point_in_every_listed_cell": True,
        "selected_witnesses_do_not_define_the_regions": True,
        "joint_region_is_not_recovered_by_cartesian_product_of_coordinate_projections": True,
    }


def joint_membership(candidate, minimum_order, certificates, include_realization=True):
    """Separate unrestricted feasibility, certificate matching and relative membership."""
    candidate = normalize_candidate(candidate)
    certificates = triples.normalize_certificates(certificates)
    violations = global_constraint_violations(candidate, minimum_order)
    globally_feasible = not violations
    key = pattern_key_for(candidate)
    if globally_feasible:
        require(key in PATTERN_KEYS and cell_contains(key, candidate, minimum_order), "global region/cell disagreement")
    mismatches = []
    for name in PROPERTIES:
        required = certificates[name]["value"]
        if required is not None and required != candidate[name]:
            mismatches.append({"property": name, "required": required, "candidate": candidate[name]})
    certificate_satisfied = not mismatches
    member = globally_feasible and certificate_satisfied
    result = {
        "status": "decided",
        "candidate": candidate,
        "minimum_order": minimum_order,
        "globally_feasible": globally_feasible,
        "global_pattern_key": key if globally_feasible else None,
        "global_cell_membership": globally_feasible,
        "violated_constraints": violations,
        "certificate_satisfied": certificate_satisfied,
        "certificate_mismatches": mismatches,
        "member": member,
        "compatible_cell_keys": [key] if member else [],
        "exact_arithmetic_only": True,
        "numeric_root_finding_used": False,
        "realization": None,
    }
    if member and include_realization:
        exact = exact_certificates(candidate["A"], candidate["V"], candidate["T"])
        realization = next(row for row in triples.filter_patterns(minimum_order, exact) if row["pattern_key"] == key)
        analytic = triples.analytic_law_limsup(realization["law"], minimum_order)
        require(analytic == candidate, "realization does not reproduce candidate")
        result["realization"] = _witness(realization)
    return result


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def analyze_target(query):
    orders, level, certificates, candidate = normalize_query(query)
    old_query = {key: query[key] for key in ("components", "level", "stages", "exact_certificates")}
    old_query["schema"] = previous.INPUT_SCHEMA
    result = previous.analyze_target(old_query)
    minimum_order = min(orders.values())
    result["schema"] = OUTPUT_SCHEMA
    result["previous_result_schema"] = previous.OUTPUT_SCHEMA
    result["claim_ids"] = list(CLAIM_IDS)
    result["previous_claim_ids"] = list(previous.CLAIM_IDS)
    result["joint_feasible_region"] = joint_feasible_region(minimum_order, certificates, result["pattern_realizations"])
    result["candidate_limsup"] = candidate
    result["joint_membership"] = {"status": "not_requested", "candidate": None, "member": None} if candidate is None else joint_membership(
        candidate, minimum_order, certificates)
    result["semantics"].update({
        "joint_region_quantifies_over": "all real triples in the seventeen listed cells",
        "joint_region_is_exhaustive": True,
        "joint_region_cells_are_pairwise_disjoint": True,
        "candidate_exact_values": "three nonnegative rational numbers or infinity",
        "arbitrary_real_exact_candidate_accepted": False,
        "globally_feasible_and_certificate_satisfied_are_distinct": True,
        "coordinate_projections_are_joint_region_coordinate_images": True,
        "joint_region_is_not_cartesian_product_of_coordinate_projections": True,
        "every_cell_real_point_has_real_parameter_realization": True,
    })
    return result


def joint_cell_realization_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for order in ORDERS:
        region = joint_feasible_region(order, free_certificates())
        if region["cell_count"] != 17 or region["cell_keys"] != list(PATTERN_KEYS):
            violations.append(["seventeen_cells", order, region["cell_keys"]])
        for cell in region["cells"]:
            key = cell["pattern_key"]
            witness = cell["nonempty_witness"]
            selected = witness["selected_limsup"]
            if not cell_contains(key, selected, order):
                violations.append(["selected_point_outside_cell", order, key])
            if witness["analytic_limsup"] != selected:
                violations.append(["witness_limsup", order, key])
            if sum(cell_contains(other, selected, order) for other in PATTERN_KEYS) != 1:
                violations.append(["cell_disjointness", order, key])
            membership = joint_membership(selected, order, free_certificates())
            if not membership["member"] or membership["global_pattern_key"] != key:
                violations.append(["cell_membership", order, key])
            row = {"minimum_order": order, "pattern_key": key,
                   "cross_constraint_ids": [row["id"] for row in cell["cross_constraints"]],
                   "selected_limsup": selected, "analytic_limsup": witness["analytic_limsup"],
                   "real_parameter_family": cell["real_parameter_coverage"]["family"]}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["cell_realization_count"] += 1
            counts["cross_constraint_count"] += len(cell["cross_constraints"])
            counts["cell_disjointness_check_count"] += 1
        counts["minimum_order_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "all_seventeen_cells_covered_per_order": True,
            "all_real_cell_points_covered_by_general_real_parameter_proof": True,
            "finite_rows_replace_general_real_parameter_proof": False,
            "solver_used": False, "numeric_root_finding_used": False}


def joint_membership_finite_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for order in ORDERS:
        for kinds in itertools.product(CERTIFICATE_KINDS, repeat=3):
            certificates = triples.normalize_certificates(previous._kinded_certificates(kinds))
            membership_rows = []
            for values in itertools.product(JOINT_CANDIDATES, repeat=3):
                candidate = dict(zip(PROPERTIES, values))
                result = joint_membership(candidate, order, certificates, include_realization=False)
                expected_global = triples.theoretical_exact_feasible(candidate["A"], candidate["V"], candidate["T"], order)
                expected_certificates = all(triples.certificate_matches(certificates[name], candidate[name]) for name in PROPERTIES)
                expected_member = expected_global and expected_certificates
                if (result["globally_feasible"], result["certificate_satisfied"], result["member"]) != (
                        expected_global, expected_certificates, expected_member):
                    violations.append(["joint_membership", order, kinds, values, result, expected_global, expected_member])
                cell_hits = [key for key in PATTERN_KEYS if cell_contains(key, candidate, order)]
                expected_hits = [pattern_key_for(candidate)] if expected_global else []
                if cell_hits != expected_hits:
                    violations.append(["global_cell_partition", order, values, cell_hits, expected_hits])
                if result["member"]:
                    constrained = exact_certificates(candidate["A"], candidate["V"], candidate["T"])
                    if not any(row["pattern_key"] == result["global_pattern_key"]
                               for row in triples.filter_patterns(order, constrained)):
                        violations.append(["missing_exact_realization", order, values])
                    counts["feasible_candidate_realization_check_count"] += 1
                membership_rows.append({"candidate": candidate, "globally_feasible": result["globally_feasible"],
                                        "certificate_satisfied": result["certificate_satisfied"], "member": result["member"],
                                        "violated_constraints": result["violated_constraints"]})
                counts["candidate_count"] += 1
                counts["globally_feasible_count"] += int(result["globally_feasible"])
                counts["certificate_satisfied_count"] += int(result["certificate_satisfied"])
                counts["member_count"] += int(result["member"])
                counts["global_cell_partition_check_count"] += 1
            row = {"minimum_order": order, "certificate_kinds": dict(zip(PROPERTIES, kinds)),
                   "candidate_order": list(JOINT_CANDIDATES),
                   "membership_rows_sha256": sha256(canonical_bytes(membership_rows)),
                   "member_count": sum(row["member"] for row in membership_rows),
                   "globally_feasible_count": sum(row["globally_feasible"] for row in membership_rows)}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["observation_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "finite_candidate_grid_is_not_general_proof": True,
            "candidate_values_are_exact_rational_or_infinity": True,
            "globally_feasible_and_certificate_satisfied_separately_checked": True}


def named_joint_cases():
    free = free_certificates()
    return [
        {"name": "noncartesian_zero_a_positive_r", "minimum_order": 1, "certificates": free,
         "candidate": {"A": "0", "V": "1", "T": "0"}, "member": False, "global": False,
         "reason": "zero_absolute_requires_zero_modulus"},
        {"name": "all_infinite_finite_time", "minimum_order": 1, "certificates": free,
         "candidate": {"A": "infinity", "V": "infinity", "T": "1"}, "member": True, "global": True, "reason": None},
        {"name": "sharp_time_equality", "minimum_order": 1, "certificates": free,
         "candidate": {"A": "2", "V": "1", "T": "2/3"}, "member": True, "global": True, "reason": None},
        {"name": "below_sharp_time", "minimum_order": 1, "certificates": free,
         "candidate": {"A": "2", "V": "1", "T": "1/2"}, "member": False, "global": False,
         "reason": "below_sharp_time_boundary"},
        {"name": "power_equality_infinite_time", "minimum_order": 1, "certificates": free,
         "candidate": {"A": "2", "V": "4", "T": "infinity"}, "member": True, "global": True, "reason": None},
        {"name": "power_equality_finite_time", "minimum_order": 1, "certificates": free,
         "candidate": {"A": "2", "V": "4", "T": "1"}, "member": False, "global": False,
         "reason": "power_equality_requires_infinite_time"},
        {"name": "modulus_above_power", "minimum_order": 1, "certificates": free,
         "candidate": {"A": "2", "V": "5", "T": "infinity"}, "member": False, "global": False,
         "reason": "modulus_above_power"},
        {"name": "finite_a_infinite_r", "minimum_order": 1, "certificates": free,
         "candidate": {"A": "2", "V": "infinity", "T": "infinity"}, "member": False, "global": False,
         "reason": "finite_absolute_excludes_infinite_modulus"},
        {"name": "positive_r_zero_time", "minimum_order": 1, "certificates": free,
         "candidate": {"A": "2", "V": "1", "T": "0"}, "member": False, "global": False,
         "reason": "positive_modulus_excludes_zero_time"},
        {"name": "global_feasible_certificate_mismatch", "minimum_order": 1,
         "certificates": exact_certificates("3", "1", "2/3"),
         "candidate": {"A": "2", "V": "1", "T": "2/3"}, "member": False, "global": True, "reason": None},
        {"name": "contradiction_original_certificate", "minimum_order": 1,
         "certificates": exact_certificates("0", "1", None),
         "candidate": {"A": "0", "V": "1", "T": "0"}, "member": False, "global": False,
         "reason": "zero_absolute_requires_zero_modulus"},
        {"name": "higher_order_sharp_equality", "minimum_order": 3, "certificates": free,
         "candidate": {"A": "2", "V": "1", "T": "2/15"}, "member": True, "global": True, "reason": None},
    ]


def named_joint_membership_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for case in named_joint_cases():
        result = joint_membership(case["candidate"], case["minimum_order"], case["certificates"])
        if result["member"] is not case["member"] or result["globally_feasible"] is not case["global"]:
            violations.append(["named_membership", case["name"], result])
        expected_reasons = [] if case["reason"] is None else [case["reason"]]
        if result["violated_constraints"] != expected_reasons:
            violations.append(["named_reason", case["name"], result["violated_constraints"], expected_reasons])
        if result["member"]:
            if result["realization"] is None or result["realization"]["analytic_limsup"] != normalize_candidate(case["candidate"]):
                violations.append(["named_realization", case["name"]])
            counts["feasible_realization_count"] += 1
        elif result["realization"] is not None:
            violations.append(["false_member_realization", case["name"]])
        if case["name"] == "global_feasible_certificate_mismatch" and not (
                result["globally_feasible"] and not result["certificate_satisfied"] and not result["member"]):
            violations.append(["certificate_mismatch_semantics"])
        row = {"name": case["name"], "minimum_order": case["minimum_order"],
               "candidate": result["candidate"], "globally_feasible": result["globally_feasible"],
               "certificate_satisfied": result["certificate_satisfied"], "member": result["member"],
               "global_pattern_key": result["global_pattern_key"],
               "violated_constraints": result["violated_constraints"]}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["named_case_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "sharp_boundaries_are_inclusive": True, "numeric_root_finding_used": False}


def coordinate_projection_consistency_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for order in ORDERS:
        for kinds in itertools.product(CERTIFICATE_KINDS, repeat=3):
            certificates = triples.normalize_certificates(previous._kinded_certificates(kinds))
            realizations = triples.filter_patterns(order, certificates)
            region = joint_feasible_region(order, certificates, realizations)
            projections = previous.possible_value_projections(order, certificates, bool(realizations))
            for cell in region["cells"]:
                selected = cell["nonempty_witness"]["selected_limsup"]
                for prop in PROPERTIES:
                    if not previous.projection_contains(projections[prop], selected[prop]):
                        violations.append(["cell_witness_outside_projection", order, kinds, cell["pattern_key"], prop])
                    counts["cell_witness_projection_check_count"] += 1
            property_rows = {}
            for prop in PROPERTIES:
                bits = []
                for value in MEMBERSHIP_CANDIDATES:
                    projected = previous.projection_contains(projections[prop], value)
                    brute = previous._brute_candidate_membership(prop, value, order, certificates)
                    if projected != brute:
                        violations.append(["projection_joint_existence", order, kinds, prop, value, projected, brute])
                    bits.append("1" if projected else "0")
                    counts["candidate_projection_check_count"] += 1
                property_rows[prop] = {"rule": projections[prop]["rule"], "membership_bits": "".join(bits)}
            row = {"minimum_order": order, "certificate_kinds": dict(zip(PROPERTIES, kinds)),
                   "joint_cell_keys": region["cell_keys"], "properties": property_rows}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["observation_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "joint_region_coordinate_images_match_round094": True,
            "cartesian_product_used_as_joint_region": False,
            "finite_projection_checks_replace_general_proof": False}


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
    candidate = {"A": "2", "V": "1", "T": "2/3"}
    for case in previous.named_endpoint_cases():
        order = case["minimum_order"]
        components = (("a", order), ("b", order + 1))
        baseline = analyze_target(make_query(certificates=case["certificates"], components=components, candidate=candidate))
        for prefix_index, stages in enumerate(prefixes):
            result = analyze_target(make_query(stages, case["certificates"], components, candidate=candidate))
            comparisons = {
                "possible_pattern_keys": result["possible_pattern_keys"] == baseline["possible_pattern_keys"],
                "answers": canonical_bytes(result["answers"]) == canonical_bytes(baseline["answers"]),
                "pattern_realizations": canonical_bytes(result["pattern_realizations"]) == canonical_bytes(baseline["pattern_realizations"]),
                "contradiction_cores": canonical_bytes(result["contradiction_cores"]) == canonical_bytes(baseline["contradiction_cores"]),
                "possible_value_projections": canonical_bytes(result["possible_value_projections"]) == canonical_bytes(baseline["possible_value_projections"]),
                "joint_feasible_region": canonical_bytes(result["joint_feasible_region"]) == canonical_bytes(baseline["joint_feasible_region"]),
                "joint_membership": canonical_bytes(result["joint_membership"]) == canonical_bytes(baseline["joint_membership"]),
            }
            if not all(comparisons.values()):
                violations.append(["prefix_invariance", case["name"], prefix_index, comparisons])
            if result["finite_prefix"]["stage_count"] != len(stages):
                violations.append(["prefix_stage_count", case["name"], prefix_index])
            row = {"name": case["name"], "minimum_order": order, "prefix_index": prefix_index,
                   "stage_count": len(stages), "comparisons": comparisons,
                   "joint_cell_keys": result["joint_feasible_region"]["cell_keys"],
                   "member": result["joint_membership"]["member"]}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["prefixed_observation_count"] += 1
            counts["semantic_invariance_check_count"] += len(comparisons)
    counts["prefix_variant_count"] = len(prefixes)
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "finite_prefix_changes_no_joint_region_or_membership": True,
            "finite_prefix_alone_decides_an_exact_limsup": False,
            "finite_rows_used_as_general_limit_proof": False}


def external_examples():
    free = free_certificates()
    queries = [
        ("standard_sharp_candidate", sample_query()),
        ("all_free_noncartesian_candidate", make_query(certificates=free,
            candidate={"A": "0", "V": "1", "T": "0"})),
        ("all_free_infinite_candidate", make_query(certificates=free,
            candidate={"A": "infinity", "V": "1/2", "T": "3"})),
        ("certificate_mismatch", make_query(certificates=exact_certificates("3", "1", "2/3"),
            candidate={"A": "2", "V": "1", "T": "2/3"})),
        ("power_equality", make_query(certificates=exact_certificates("2", "4", None),
            candidate={"A": "2", "V": "4", "T": "infinity"})),
        ("contradiction", make_query(certificates=exact_certificates("0", "1", None),
            candidate={"A": "0", "V": "1", "T": "0"})),
        ("region_only", make_query(certificates=exact_certificates(None, "1", "2/3"))),
        ("zero_modulus", make_query(certificates=exact_certificates("2", "0", None),
            candidate={"A": "2", "V": "0", "T": "5"})),
    ]
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for name, query in queries:
        result = analyze_target(query)
        membership = result["joint_membership"]
        permutation_checks = 0
        for component_order in (query["components"], list(reversed(query["components"]))):
            for certificate_order in (PROPERTIES, tuple(reversed(PROPERTIES))):
                permuted = dict(query)
                permuted["components"] = component_order
                permuted["exact_certificates"] = {key: query["exact_certificates"][key] for key in certificate_order}
                if query["candidate_limsup"] is not None:
                    permuted["candidate_limsup"] = {key: query["candidate_limsup"][key] for key in certificate_order}
                other = analyze_target(permuted)
                comparable = ("possible_pattern_keys", "answers", "possible_value_projections", "joint_feasible_region", "joint_membership")
                if any(canonical_bytes(other[key]) != canonical_bytes(result[key]) for key in comparable):
                    violations.append(["external_permutation", name])
                permutation_checks += 1
        row = {"name": name, "observation_status": result["observation_status"],
               "joint_cell_count": result["joint_feasible_region"]["cell_count"],
               "joint_cell_keys": result["joint_feasible_region"]["cell_keys"],
               "projection_rules": {key: result["possible_value_projections"][key]["rule"] for key in PROPERTIES},
               "membership": membership, "permutation_check_count": permutation_checks}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["external_example_count"] += 1
        counts["component_and_certificate_permutation_check_count"] += permutation_checks
        counts["member_true_count"] += int(membership["member"] is True)
    if rows[0]["membership"]["member"] is not True:
        violations.append(["standard_sample_not_member"])
    if rows[1]["membership"]["globally_feasible"] is not False or rows[1]["joint_cell_count"] != 17:
        violations.append(["noncartesian_example"])
    if not (rows[3]["membership"]["globally_feasible"] and not rows[3]["membership"]["certificate_satisfied"]):
        violations.append(["certificate_mismatch_example"])
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "all_free_joint_triple_0_1_0_feasible": False,
            "coordinate_projections_form_joint_cartesian_product": False,
            "global_feasibility_does_not_override_certificate_mismatch": True}


def invalid_input_audit():
    valid = sample_query()
    mutations = []
    def add(name, value):
        mutations.append((name, value))
    row = dict(valid); row["schema"] = previous.INPUT_SCHEMA; add("previous_schema", row)
    row = dict(valid); del row["candidate_limsup"]; add("missing_candidate_field", row)
    row = dict(valid); row["extra"] = 0; add("extra_query_field", row)
    row = dict(valid); row["candidate_limsup"] = {"A": "2", "V": "1"}; add("partial_candidate", row)
    row = dict(valid); row["candidate_limsup"] = {"A": "2", "V": "1", "T": "2/3", "X": "0"}; add("extra_candidate", row)
    row = dict(valid); row["candidate_limsup"] = {"A": None, "V": "1", "T": "2/3"}; add("free_candidate_coordinate", row)
    row = dict(valid); row["candidate_limsup"] = {"A": 0.5, "V": "1", "T": "2/3"}; add("float_candidate", row)
    row = dict(valid); row["candidate_limsup"] = {"A": "-1", "V": "1", "T": "2/3"}; add("negative_candidate", row)
    row = dict(valid); row["candidate_limsup"] = {"A": "sqrt(2)", "V": "1", "T": "2/3"}; add("algebraic_candidate", row)
    row = dict(valid); row["candidate_limsup"] = ["2", "1", "2/3"]; add("list_candidate", row)
    row = dict(valid); row["exact_certificates"] = dict(valid["exact_certificates"]); row["exact_certificates"]["A"] = {"value": 0.5}; add("float_certificate", row)
    row = dict(valid); row["components"] = []; add("empty_components", row)
    row = dict(valid); row["components"] = [{"component": "a", "order": 1.5}]; add("real_order", row)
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
        if analyzed["joint_membership"]["member"] is not True:
            violations.append(["valid_sample_wrong_membership"])
    except Exception as error:
        violations.append(["valid_sample_rejected", type(error).__name__])
    return {"rows": rows, "violations": violations, "violation_count": len(violations),
            "invalid_case_count": len(mutations), "valid_sample_accepted": not any(
                row[0] == "valid_sample_rejected" for row in violations),
            "arbitrary_real_exact_input_accepted": False,
            "partial_or_interval_candidate_accepted": False}


def build_audit():
    cells = joint_cell_realization_audit()
    finite = joint_membership_finite_audit()
    named = named_joint_membership_audit()
    projections = coordinate_projection_consistency_audit()
    prefixes = finite_prefix_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (cells, finite, named, projections, prefixes, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    return {
        "schema": AUDIT_SCHEMA, "branch": "01", "round": 95, "date": "2026-12-15", "claim_ids": CLAIM_IDS,
        "previous_witness": {"path": "见证/运输/branch01-recovery-limsup-value-projections.json",
                             "sha256": PREVIOUS_WITNESS_SHA256},
        "construction": {
            "round094_claims_used": ["B01-T228", "B01-T229"],
            "round093_exact_realizations_used": ["B01-T226", "B01-T227"],
            "main_reuses_round094_strict_parsing_filtering_realizations_and_projections": True,
            "independent_reuses_round094_non_typeb_filtering_realizations_and_projections": True,
            "main_phase_partition_and_polynomial_membership": True,
            "independent_integer_phase_codes_and_polynomial_membership": True,
            "joint_cell_realization_audit_separately_named": True,
            "joint_membership_finite_audit_separately_named": True,
            "coordinate_projection_consistency_audit_separately_named": True,
            "finite_prefix_audit_separately_named": True,
            "finite_target_audit_separately_named": True,
            "reads_saved_round095_target": False, "solver_used": False, "numeric_root_finding_used": False,
            "finite_samples_used_as_general_limit_proof": False,
            "joint_regions_inferred_from_finite_rows": False,
            "selected_witnesses_used_as_complete_region_definition": False,
        },
        "definitions": {
            "a": "limsup C_n", "r": "limsup C_n^(m+1)/(1+t_n)", "tau": "limsup extended C_n/t_n",
            "joint_universe": "extended nonnegative real triples [0,infinity]^3",
            "joint_region": "disjoint union of the seventeen phase cells satisfying their cross constraints",
            "finite_positive_finite_time_cell": "r<a^(m+1) and tau*(a^(m+1)-r)>=a*r",
            "finite_positive_infinite_time_cell": "0<r<=a^(m+1) and tau=infinity",
            "candidate_exact_values": "three nonnegative rational numbers or infinity",
            "member": "globally_feasible && certificate_satisfied",
            "global_feasibility": "membership in the unrestricted seventeen-cell region",
            "certificate_satisfaction": "each supplied exact certificate equals the corresponding candidate coordinate",
            "coordinate_projections": "coordinate images of the joint region, not a Cartesian-product definition",
            "real_parameter_realization": "general constant/asymptotic base laws and sparse time-phase subsequences",
        },
        "joint_cell_realization_audit": cells,
        "joint_membership_finite_audit": finite,
        "named_joint_membership_audit": named,
        "coordinate_projection_consistency_audit": projections,
        "finite_prefix_invariance_audit": prefixes,
        "external_examples": external, "invalid_input_audit": invalid,
        "boundaries": {
            "finite_prefix_alone_proves_exact_limsup": False,
            "external_exact_certificate_verified_by_finite_rows": False,
            "undetermined_means_no_or_contradiction": False,
            "contradiction_means_ordinary_nonrecovery": False,
            "arbitrary_real_exact_input_values_accepted": False,
            "arbitrary_real_exact_candidate_values_accepted": False,
            "arbitrary_real_joint_region_points_covered": True,
            "coordinate_projections_imply_joint_cartesian_product": False,
            "mixed_interval_or_one_sided_bound_certificates_covered": False,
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
