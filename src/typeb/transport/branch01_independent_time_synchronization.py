"""Branch 01, round 102: synchronization transfer boundaries and minimal certificates."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import itertools
import json
from pathlib import Path
import sys

from typeb.transport import branch01_local_value_shifted_time as previous

base = previous.base
triples = previous.triples
round099 = previous.previous.previous
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-independent-time-synchronization.json"
INPUT_SCHEMA = "typeb.branch01.independent-time-synchronization-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.independent-time-synchronization.result.v1"
AUDIT_SCHEMA = "typeb.branch01.independent-time-synchronization.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T244", "B01-T245"]
PREVIOUS_WITNESS_SHA256 = "649c65a31aaf42fb1eb70ff829b86360664a857c083c8c567c75e47e971beed7"

canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
require = previous.require
path_label = previous.path_label
parse_json = previous.parse_json
strict_object = base.strict_object
nonnegative = previous.previous.nonnegative


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=triples.no_duplicate_pairs,
                      parse_float=triples.reject_float, parse_constant=triples.reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def stage(records, equivalent_common_time=None):
    return {"records": [{"component": component, "time": str(Fraction(time)),
                         "prefix_cost": str(Fraction(cost))} for component, time, cost in records],
            "equivalent_common_time": (None if equivalent_common_time is None
                                       else str(Fraction(equivalent_common_time)))}


def make_query(stages=None, components=(("left", 1), ("right", 1)), level="1"):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": component, "order": order} for component, order in components],
            "level": str(Fraction(level)), "stages": [] if stages is None else stages}


def one_stage_query(records, certificate=None, components=(("left", 1), ("right", 1))):
    return make_query([stage(records, certificate)], components=components)


def exact_noncommon_query():
    return one_stage_query([("left", 1, Fraction(17, 182)),
                            ("right", 15, Fraction(165, 182))], Fraction(13, 2))


def lower_time_query():
    return one_stage_query([("left", 1, 0), ("right", 15, 1)], Fraction(13, 2))


def upper_time_query():
    return one_stage_query([("left", 1, 1), ("right", 15, 0)], Fraction(13, 2))


def infinite_residual_query():
    return one_stage_query([("left", 0, 1), ("right", 15, 0)], 5)


def zero_gap_query():
    return one_stage_query([("left", 0, 0), ("right", 15, 0)])


def common_query(order_left=1, order_right=1, time=5):
    return one_stage_query([("left", time, Fraction(1, 2)),
                            ("right", time, Fraction(1, 4))],
                           components=(("left", order_left), ("right", order_right)))


def missing_certificate_query():
    return one_stage_query([("left", 1, 1), ("right", 15, 1)])


def mismatched_certificate_query():
    return one_stage_query([("left", 1, 1), ("right", 15, 1)], 5)


def sample_query():
    return make_query([
        stage([("left", 5, Fraction(1, 2)), ("right", 5, Fraction(1, 4))]),
        stage([("left", 1, Fraction(17, 182)), ("right", 15, Fraction(165, 182))], Fraction(13, 2)),
        stage([("left", 1, 0), ("right", 15, 1)], Fraction(13, 2)),
        stage([("left", 1, 1), ("right", 15, 0)], Fraction(13, 2)),
        stage([("left", 0, 1), ("right", 15, 0)], 5),
        stage([("left", 0, 0), ("right", 15, 0)]),
        stage([("left", 1, 1), ("right", 15, 1)]),
        stage([("left", 1, 1), ("right", 15, 1)], 5),
    ])


def normalize_query(query):
    strict_object(query, {"schema", "components", "level", "stages"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    require(type(query["stages"]) is list, "stages")
    adapted_stages = []
    certificates = []
    for raw_stage in query["stages"]:
        strict_object(raw_stage, {"records", "equivalent_common_time"}, "synchronization stage")
        certificate = raw_stage["equivalent_common_time"]
        if certificate is None:
            normalized_certificate = None
        else:
            normalized_certificate = nonnegative(certificate, "equivalent common time")
        adapted_stages.append({"records": copy.deepcopy(raw_stage["records"])})
        certificates.append(normalized_certificate)
    adapted = {"schema": previous.INPUT_SCHEMA, "components": copy.deepcopy(query["components"]),
               "level": query["level"], "stages": adapted_stages}
    components, level, stages = previous.normalize_query(adapted)
    for raw_stage, records, certificate in zip(query["stages"], stages, certificates):
        times = [records[name][0] for name in components]
        if times and all(time == times[0] for time in times):
            require(certificate is None or certificate == times[0], "common-time certificate mismatch")
    return components, level, stages, certificates


def to_previous_query(query):
    components, level, stages, certificates = normalize_query(query)
    return {"schema": previous.INPUT_SCHEMA,
            "components": [{"component": name, "order": order} for name, order in components.items()],
            "level": str(level), "stages": [{"records": [
                {"component": name, "time": str(records[name][0]),
                 "prefix_cost": str(records[name][1])} for name in sorted(records)]}
                for records in stages]}


def from_previous_query(query):
    require(type(query) is dict and query.get("schema") == previous.INPUT_SCHEMA,
            "explicit round101 schema")
    previous.normalize_query(query)
    return {"schema": INPUT_SCHEMA, "components": copy.deepcopy(query["components"]),
            "level": query["level"], "stages": [
                {"records": copy.deepcopy(old_stage["records"]), "equivalent_common_time": None}
                for old_stage in query["stages"]]}


def from_common_time_query(query):
    return from_previous_query(previous.from_common_time_query(query))


def common_envelope(components, common_time):
    return sum((previous.optimal_ray(order, common_time)[0]
                for _, order in sorted(components.items())), Fraction(0))


def extended_common_time(cost, common_time):
    if cost == 0:
        return Fraction(0)
    if common_time == 0:
        return "infinity"
    return cost / common_time


def extended_residual(independent, common):
    independent_text = str(independent)
    common_text = str(common)
    if independent_text == "infinity":
        if common_text == "infinity":
            return "0", "zero"
        return "infinity", "positive_infinite"
    if common_text == "infinity":
        return "-infinity", "negative_infinite"
    difference = Fraction(independent_text) - Fraction(common_text)
    status = "zero" if difference == 0 else ("positive" if difference > 0 else "negative")
    return str(difference), status


def analyze_normalized_stage(components, level, records, stage_index, certificate):
    row = previous.analyze_normalized_stage(components, level, records, stage_index)
    gap = Fraction(row["total_gap"])
    envelope = Fraction(row["composite_optimal_ray"])
    independent_time = row["time_relative"]
    times = [records[name][0] for name in components]
    common = times[0] if all(time == times[0] for time in times) else None
    canonical = None
    canonical_status = None
    common_time_relative = None
    residual = None
    residual_status = None
    exact = "undetermined"
    reason = None
    canonical_identity = None
    if common is not None:
        canonical = common
        canonical_status = "common_time"
        canonical_identity = common_envelope(components, canonical) == envelope
        require(canonical_identity, "common-time envelope identity")
        common_time_relative = extended_common_time(gap, canonical)
        residual, residual_status = extended_residual(independent_time, common_time_relative)
        require(residual_status == "zero", "common-time residual")
        exact, reason = "yes", "common_time_direct"
    elif gap == 0:
        require(independent_time == "0", "zero total gap implies zero independent time modulus")
        common_time_relative = Fraction(0)
        residual, residual_status = "0", "zero"
        exact, reason = "yes", "zero_gap_no_certificate_required"
        if certificate is None:
            canonical_status = "zero_gap_symbolic_inverse"
        elif common_envelope(components, certificate) == envelope:
            canonical = certificate
            canonical_status = "zero_gap_certified_inverse"
            canonical_identity = True
        else:
            canonical_status = "zero_gap_certificate_mismatch"
            canonical_identity = False
    elif certificate is None:
        canonical_status = "positive_gap_symbolic_inverse"
        reason = "missing_equivalent_common_time_certificate"
    elif common_envelope(components, certificate) != envelope:
        canonical_status = "certificate_envelope_mismatch"
        canonical_identity = False
        reason = "supplied_certificate_does_not_reproduce_envelope"
    else:
        canonical = certificate
        canonical_status = "certified_inverse"
        canonical_identity = True
        common_time_relative = extended_common_time(gap, canonical)
        residual, residual_status = extended_residual(independent_time, common_time_relative)
        exact = "yes" if residual_status == "zero" else "no"
        reason = ("certified_zero_time_residual" if exact == "yes"
                  else "certified_nonzero_time_residual")
    exponent = min(components.values()) + 1
    legacy_value = (Fraction(0) if gap == 0 else
                    None if canonical is None else gap ** exponent / (1 + canonical))
    row.update({
        "supplied_equivalent_common_time": None if certificate is None else str(certificate),
        "canonical_common_time": None if canonical is None else str(canonical),
        "canonical_common_time_status": canonical_status,
        "canonical_envelope_identity": canonical_identity,
        "canonical_common_envelope": None if canonical is None else str(envelope),
        "legacy_common_time_value_modulus": None if legacy_value is None else str(legacy_value),
        "independent_time_modulus_for_sync": independent_time,
        "canonical_common_time_relative": (None if common_time_relative is None
                                            else str(common_time_relative)),
        "synchronization_time_residual": residual,
        "synchronization_time_residual_status": residual_status,
        "exact_stage_transfer": exact,
        "exact_stage_transfer_reason": reason,
        "pointwise_lossless_common_time_representative_exists": (
            True if exact == "yes" else False if exact == "no" else None),
        "universal_all_cost_exact_transfer": common is not None,
        "automatic_common_time_inverse_performed": False,
        "numeric_root_finding_used": False,
        "finite_stage_limit_claimed": False,
    })
    return row


def analyze_target(query):
    components, level, stages, certificates = normalize_query(query)
    old = previous.analyze_target(to_previous_query(query))
    result_stages = [analyze_normalized_stage(components, level, records, index, certificates[index])
                     for index, records in enumerate(stages)]
    for new, inherited in zip(result_stages, old["stages"]):
        require(all(new[key] == value for key, value in inherited.items()), "round101 stage semantics")
    counts = dict(old["counts"])
    counts.update({
        "certified_exact_transfer_stage_count": sum(row["exact_stage_transfer"] == "yes"
                                                     and row["time_regime"] == "independent"
                                                     and row["total_gap"] != "0" for row in result_stages),
        "exact_transfer_yes_stage_count": sum(row["exact_stage_transfer"] == "yes" for row in result_stages),
        "exact_transfer_no_stage_count": sum(row["exact_stage_transfer"] == "no" for row in result_stages),
        "exact_transfer_undetermined_stage_count": sum(row["exact_stage_transfer"] == "undetermined"
                                                        for row in result_stages),
        "zero_gap_transfer_stage_count": sum(row["exact_stage_transfer_reason"] ==
                                               "zero_gap_no_certificate_required" for row in result_stages),
        "universal_common_time_stage_count": sum(row["universal_all_cost_exact_transfer"]
                                                  for row in result_stages),
    })
    transfer_values = [row["exact_stage_transfer"] for row in result_stages]
    if not transfer_values:
        sequence_transfer = "no_stages"
    elif "no" in transfer_values:
        sequence_transfer = "no"
    elif "undetermined" in transfer_values:
        sequence_transfer = "undetermined"
    else:
        sequence_transfer = "yes"
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "lowest_order": min(components.values()), "growth_power_denominator": min(components.values()) + 1,
            "counts": counts, "stages": result_stages,
            "pointwise_lossless_sequence_transfer": sequence_transfer,
            "old_limsup_tower_transfer_via_pointwise_lossless_representation": (
                True if sequence_transfer == "yes" else False if sequence_transfer == "no" else None),
            "limsup_only_subsequence_conditions_claimed_necessary": False,
            "definitions": {
                "H": "sum_alpha G_{a_alpha}(s), continuous strictly increasing and unbounded",
                "canonical_s": "unique H-inverse of the independent stage envelope F",
                "R": "legacy common-time C^(minimum_order+1)/(1+s), distinct from C/F",
                "Delta": "independent extended time modulus minus extended C/s at canonical s",
                "exact_transfer": "positive-gap exact transfer iff Delta=0; zero-gap stages transfer without a certificate"},
            "migration_tiers": {
                "unchanged": ["common-time submodel", "A implies V", "bounded C with T implies V",
                              "bounded-cost T to U to Lambda to V chain", "zero-gap stages"],
                "modified_certificate": ["canonical envelope-equivalent common time plus zero time residual",
                                          "positive-slope affine clocks with proved parameter changes"],
                "common_time_essential": ["cost-independent universal exact migration",
                                           "raw independent-time use of the old joint law, 17 regions, projections and fibers"]},
            "ordinary_analysis_proves_recovery_limit": False,
            "ordinary_analysis_proves_asymptotic_recovery": False,
            "automatic_independent_time_synchronization_performed": False,
            "general_independent_time_exact_limsup_triples_classified": False,
            "general_independent_time_17_regions_projections_or_fibers_classified": False,
            "finite_rows_authorize_recovery_or_clock_inference": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def permuted_query(query):
    answer = copy.deepcopy(query)
    answer["components"] = list(reversed(answer["components"]))
    for raw_stage in answer["stages"]:
        raw_stage["records"] = list(reversed(raw_stage["records"]))
    return answer


def stripped_stage(row):
    return {key: value for key, value in row.items() if key != "stage_index"}


def audit_section(rows, counts, violations):
    require(not violations, f"audit violations: {violations[:4]}")
    return {"rows": rows, "counts": dict(counts), "rows_sha256": sha256(canonical_bytes(rows)),
            "violation_count": len(violations)}


ORDERS = (1, 2, 3, 5)
ORDER_PAIRS = ((1, 1), (1, 2), (2, 1), (2, 3))
COMMON_TIMES = (0, Fraction(1, 2), 1, 5, 19)
COMMON_COST_PAIRS = ((0, 0), (Fraction(1, 2), Fraction(1, 4)), (1, 0), (0, 2))
NONCOMMON_ZERO_TIMES = ((0, 15), (1, 15), (3, 7))


def _compare_previous_result(query):
    actual = analyze_target(query)
    expected = previous.analyze_target(to_previous_query(query))
    require(len(actual["stages"]) == len(expected["stages"]), "round101 stage count")
    check_count = 0
    for new_row, old_row in zip(actual["stages"], expected["stages"]):
        for field, value in old_row.items():
            if field == "records":
                continue
            require(new_row[field] == value, "round101 field " + field)
            check_count += 1
        new_records = {row["component"]: row for row in new_row["records"]}
        for old_record in old_row["records"]:
            new_record = new_records[old_record["component"]]
            for field, value in old_record.items():
                require(new_record[field] == value, "round101 record field " + field)
                check_count += 1
    return actual, check_count


def canonical_certificate_audit():
    cases = (
        ("common_time", common_query(), "yes", "common_time_direct", "0", "5"),
        ("exact_noncommon", exact_noncommon_query(), "yes", "certified_zero_time_residual", "0", "13/2"),
        ("negative_residual", lower_time_query(), "no", "certified_nonzero_time_residual", "-17/195", "13/2"),
        ("positive_residual", upper_time_query(), "no", "certified_nonzero_time_residual", "11/13", "13/2"),
        ("infinite_residual", infinite_residual_query(), "no", "certified_nonzero_time_residual", "infinity", "5"),
        ("zero_gap", zero_gap_query(), "yes", "zero_gap_no_certificate_required", "0", None),
        ("missing_certificate", missing_certificate_query(), "undetermined",
         "missing_equivalent_common_time_certificate", None, None),
        ("mismatched_certificate", mismatched_certificate_query(), "undetermined",
         "supplied_certificate_does_not_reproduce_envelope", None, None),
    )
    rows, envelope_checks = [], 0
    for name, query, exact, reason, residual, canonical in cases:
        result = analyze_target(query)
        require(len(result["stages"]) == 1, "canonical certificate stage count")
        row = result["stages"][0]
        require((row["exact_stage_transfer"], row["exact_stage_transfer_reason"]) == (exact, reason), name)
        require(row["synchronization_time_residual"] == residual, name + " residual")
        require(row["canonical_common_time"] == canonical, name + " canonical time")
        require(row["universal_all_cost_exact_transfer"] == (name == "common_time"), name + " universal flag")
        require(row["automatic_common_time_inverse_performed"] is False and
                row["numeric_root_finding_used"] is False, name + " construction boundary")
        certificate = query["stages"][0]["equivalent_common_time"]
        if certificate is not None:
            components, _, _, certificates = normalize_query(query)
            certified = certificates[0]
            identity = common_envelope(components, certified) == Fraction(row["composite_optimal_ray"])
            expected_identity = name not in ("mismatched_certificate",)
            if name == "zero_gap":
                expected_identity = False
            require(identity == expected_identity, name + " supplied envelope")
            envelope_checks += 1
        rows.append({
            "name": name, "total_gap": row["total_gap"], "envelope": row["composite_optimal_ray"],
            "value_relative": row["value_relative"], "independent_time_modulus": row["time_relative"],
            "canonical_common_time": canonical, "canonical_common_time_status": row["canonical_common_time_status"],
            "canonical_envelope_identity": row["canonical_envelope_identity"],
            "legacy_R": row["legacy_common_time_value_modulus"],
            "common_time_modulus": row["canonical_common_time_relative"], "residual": residual,
            "residual_status": row["synchronization_time_residual_status"], "exact_stage_transfer": exact,
            "reason": reason, "universal_all_cost_exact_transfer": row["universal_all_cost_exact_transfer"]})
    components, _, _, _ = normalize_query(exact_noncommon_query())
    candidates = (0, 1, 5, Fraction(13, 2), 7, 15)
    matching = [value for value in candidates if common_envelope(components, Fraction(value)) == 9]
    require(matching == [Fraction(13, 2)], "finite inverse uniqueness probes")
    result = audit_section(rows, {
        "case_count": len(rows), "exact_yes_count": sum(row["exact_stage_transfer"] == "yes" for row in rows),
        "exact_no_count": sum(row["exact_stage_transfer"] == "no" for row in rows),
        "undetermined_count": sum(row["exact_stage_transfer"] == "undetermined" for row in rows),
        "certificate_envelope_check_count": envelope_checks,
        "inverse_uniqueness_probe_count": len(candidates)}, [])
    result.update({
        "general_inverse_proof": "H is continuous, strictly increasing and unbounded with H(0)=p; F>=p gives a unique s with H(s)=F",
        "positive_gap_necessity": "any common-time representative preserving C and F must have the same unique s; preserving T then forces Delta=0",
        "zero_gap_rule": "C=T=0 needs no numerical certificate; the canonical time exists symbolically even when not supplied",
        "undetermined_is_not_no": True, "finite_rows_replace_general_proof": False})
    return result


def universal_cost_forcing_audit():
    rows = []
    families = (
        ("positive_noncommon", (1, 15), Fraction(13, 2)),
        ("zero_singular_noncommon", (0, 15), 5),
    )
    for family, times, certificate in families:
        for costed_index in (0, 1):
            costs = [0, 0]
            costs[costed_index] = 1
            query = one_stage_query([("left", times[0], costs[0]), ("right", times[1], costs[1])], certificate)
            row = analyze_target(query)["stages"][0]
            require(row["exact_stage_transfer"] == "no" and
                    row["universal_all_cost_exact_transfer"] is False, family + " unit basis")
            rows.append({"family": family, "times": list(map(str, times)), "costed_component": costed_index,
                         "costs": list(map(str, costs)), "canonical_common_time": str(Fraction(certificate)),
                         "independent_time_modulus": row["time_relative"],
                         "common_time_modulus": row["canonical_common_time_relative"],
                         "residual": row["synchronization_time_residual"], "exact_stage_transfer": "no"})
    for costed_index in (0, 1):
        costs = [0, 0]
        costs[costed_index] = 1
        query = one_stage_query([("left", 5, costs[0]), ("right", 5, costs[1])])
        row = analyze_target(query)["stages"][0]
        require(row["exact_stage_transfer"] == "yes" and row["universal_all_cost_exact_transfer"] is True,
                "common unit basis")
        rows.append({"family": "common_time", "times": ["5", "5"], "costed_component": costed_index,
                     "costs": list(map(str, costs)), "canonical_common_time": "5",
                     "independent_time_modulus": row["time_relative"],
                     "common_time_modulus": row["canonical_common_time_relative"],
                     "residual": "0", "exact_stage_transfer": "yes"})
    fixed = analyze_target(exact_noncommon_query())["stages"][0]
    zero = analyze_target(zero_gap_query())["stages"][0]
    require(fixed["exact_stage_transfer"] == "yes" and fixed["universal_all_cost_exact_transfer"] is False,
            "fixed cost need not be universal")
    require(zero["exact_stage_transfer"] == "yes" and zero["universal_all_cost_exact_transfer"] is False,
            "zero gap need not be universal")
    result = audit_section(rows, {"unit_basis_probe_count": 6, "noncommon_unit_basis_count": 4,
                                  "common_unit_basis_count": 2,
                                  "fixed_cost_nonuniversal_example_count": 2}, [])
    result.update({
        "positive_q_forcing_proof": "if every cost vector transfers at a positive common q, unit cost at each component forces t_alpha=q by equality of time errors",
        "zero_q_forcing_proof": "at q=0 the common envelope is p; universal transfer with positive C forces F=p, hence every t_alpha=0",
        "conclusion": "cost-independent universal exact transfer holds exactly on the common-time submodel",
        "fixed_cost_transfer_does_not_imply_universal_transfer": True,
        "zero_gap_transfer_does_not_imply_universal_transfer": True,
        "finite_basis_checks_replace_general_forcing_proof": False})
    return result


def joint_law_boundary_audit():
    cases = (("zero_residual", exact_noncommon_query(), True),
             ("negative_residual", lower_time_query(), False),
             ("positive_residual", upper_time_query(), True))
    rows = []
    for name, query, expected_feasible in cases:
        result = analyze_target(query)
        row = result["stages"][0]
        require((row["total_gap"], row["composite_optimal_ray"], row["value_relative"]) == ("1", "9", "1/9"),
                name + " actual coordinates")
        a = Fraction(row["total_gap"])
        r = Fraction(row["legacy_common_time_value_modulus"])
        tau = row["independent_time_modulus_for_sync"]
        minimum_order = result["lowest_order"]
        require(minimum_order == 1 and r == Fraction(2, 15), name + " legacy R")
        boundary = a * r / (a ** (minimum_order + 1) - r)
        require(boundary == Fraction(2, 13), name + " sharp boundary")
        feasible = triples.theoretical_exact_feasible(str(a), str(r), tau, minimum_order)
        require(feasible == expected_feasible, name + " old joint law")
        require(r != Fraction(row["value_relative"]), "R must remain distinct from C/F")
        if name == "negative_residual":
            require(Fraction(tau) < boundary, "negative residual violates old joint law")
        rows.append({"name": name, "A": str(a), "R": str(r), "T": tau,
                     "actual_C_over_F": row["value_relative"], "B_1_A_R": str(boundary),
                     "old_joint_law_feasible": feasible, "residual": row["synchronization_time_residual"],
                     "exact_stage_transfer": row["exact_stage_transfer"],
                     "absolute_common_time_realizability_claimed": feasible})
    require(rows[1]["old_joint_law_feasible"] is False and rows[2]["old_joint_law_feasible"] is True,
            "negative and positive residual differ")
    result = audit_section(rows, {"joint_triple_count": 3, "legacy_R_identity_check_count": 3,
                                  "sharp_boundary_check_count": 3,
                                  "old_joint_law_cross_check_count": 3}, [])
    result.update({
        "coordinate_warning": "the old second coordinate is R=C^(m+1)/(1+s), never the current C/F",
        "negative_residual_conclusion": "(A,R,T)=(1,2/15,1/15) is excluded because T<2/13",
        "positive_residual_conclusion": "T=1 is realizable in some common-time model but not by the current lossless representative",
        "certificate_failure_is_not_absolute_unrealizability": True,
        "raw_independent_time_joint_law_classified": False})
    return result


def finite_synchronization_census():
    rows = []
    counts = {"query_count": 0, "common_time_query_count": 0, "zero_gap_noncommon_query_count": 0,
              "record_count": 0, "envelope_identity_check_count": 0, "zero_residual_check_count": 0,
              "legacy_R_identity_check_count": 0, "permutation_invariance_check_count": 0,
              "round101_comparison_count": 0, "round101_semantic_field_check_count": 0}
    for orders in ORDER_PAIRS:
        components = (("left", orders[0]), ("right", orders[1]))
        for time in COMMON_TIMES:
            for costs in COMMON_COST_PAIRS:
                query = one_stage_query([("left", time, costs[0]), ("right", time, costs[1])],
                                        components=components)
                result, semantic_checks = _compare_previous_result(query)
                row = result["stages"][0]
                gap = sum(map(Fraction, costs), Fraction(0))
                expected_r = gap ** (min(orders) + 1) / (1 + Fraction(time))
                require(row["canonical_common_time"] == str(Fraction(time)) and
                        row["canonical_envelope_identity"] is True, "common canonical identity")
                require(common_envelope(dict(components), Fraction(time)) ==
                        Fraction(row["composite_optimal_ray"]), "common envelope census")
                require(row["legacy_common_time_value_modulus"] == str(expected_r), "common legacy R")
                require(row["synchronization_time_residual"] == "0" and
                        row["exact_stage_transfer"] == "yes" and
                        row["universal_all_cost_exact_transfer"] is True, "common census transfer")
                require(result["pointwise_lossless_sequence_transfer"] == "yes" and
                        result["old_limsup_tower_transfer_via_pointwise_lossless_representation"] is True,
                        "common one-stage sequence")
                require(canonical_bytes(result) == canonical_bytes(analyze_target(permuted_query(query))),
                        "common census permutation")
                counts["common_time_query_count"] += 1
                counts["envelope_identity_check_count"] += 1
                counts["legacy_R_identity_check_count"] += 1
                counts["round101_semantic_field_check_count"] += semantic_checks
                counts["round101_comparison_count"] += 1
                counts["permutation_invariance_check_count"] += 1
                counts["zero_residual_check_count"] += 1
                counts["query_count"] += 1
                counts["record_count"] += 2
                rows.append({"kind": "common", "orders": list(orders), "times": [str(Fraction(time))] * 2,
                             "costs": list(map(str, costs)), "total_gap": row["total_gap"],
                             "envelope": row["composite_optimal_ray"], "canonical_common_time": str(Fraction(time)),
                             "legacy_R": row["legacy_common_time_value_modulus"], "residual": "0",
                             "exact_stage_transfer": "yes", "universal_all_cost_exact_transfer": True})
        for times in NONCOMMON_ZERO_TIMES:
            query = one_stage_query([("left", times[0], 0), ("right", times[1], 0)], components=components)
            result, semantic_checks = _compare_previous_result(query)
            row = result["stages"][0]
            require(row["total_gap"] == "0" and row["time_relative"] == "0" and
                    row["canonical_common_time"] is None and
                    row["canonical_common_time_status"] == "zero_gap_symbolic_inverse", "zero-gap symbolic inverse")
            require(row["legacy_common_time_value_modulus"] == "0" and
                    row["synchronization_time_residual"] == "0" and
                    row["exact_stage_transfer"] == "yes" and
                    row["universal_all_cost_exact_transfer"] is False, "zero-gap census transfer")
            require(result["pointwise_lossless_sequence_transfer"] == "yes" and
                    result["old_limsup_tower_transfer_via_pointwise_lossless_representation"] is True,
                    "zero-gap one-stage sequence")
            require(canonical_bytes(result) == canonical_bytes(analyze_target(permuted_query(query))),
                    "zero-gap census permutation")
            counts["zero_gap_noncommon_query_count"] += 1
            counts["legacy_R_identity_check_count"] += 1
            counts["round101_semantic_field_check_count"] += semantic_checks
            counts["round101_comparison_count"] += 1
            counts["permutation_invariance_check_count"] += 1
            counts["zero_residual_check_count"] += 1
            counts["query_count"] += 1
            counts["record_count"] += 2
            rows.append({"kind": "zero_gap_noncommon", "orders": list(orders), "times": list(map(str, times)),
                         "costs": ["0", "0"], "total_gap": "0",
                         "envelope": row["composite_optimal_ray"], "canonical_common_time": None,
                         "legacy_R": "0", "residual": "0", "exact_stage_transfer": "yes",
                         "universal_all_cost_exact_transfer": False})
    require(counts["query_count"] == 92 and counts["common_time_query_count"] == 80 and
            counts["zero_gap_noncommon_query_count"] == 12, "finite census size")
    result = audit_section(rows, counts, [])
    result.update({"finite_grid_replaces_inverse_or_migration_proof": False,
                   "finite_rows_infer_recovery_or_clock_law": False,
                   "automatic_inverse_or_numeric_root_finding_used": False})
    return result


def previous_independent_time_compatibility_audit():
    old_queries = [previous.sample_query(), previous.donor_query(5, 1, 2, (3,)),
                   previous.stall_query(5), previous.unbounded_query(5), previous.bounded_query(5, 2)]
    queries = [from_previous_query(query) for query in old_queries]
    queries.append(from_common_time_query(previous.base.sample_query()))
    rows, total_checks = [], 0
    for query in queries:
        result, checks = _compare_previous_result(query)
        total_checks += checks
        rows.append({"old_schema": previous.INPUT_SCHEMA, "new_schema": query["schema"],
                     "stage_count": len(result["stages"]), "semantic_field_check_count": checks,
                     "pointwise_lossless_sequence_transfer": result["pointwise_lossless_sequence_transfer"],
                     "result_sha256": sha256(canonical_bytes(result)),
                     "old_witness_used_to_construct_output": False})
    for old in (previous.sample_query(), previous.donor_query(3)):
        try:
            analyze_target(old)
            rejected = False
        except (ValueError, TypeError, KeyError, AttributeError):
            rejected = True
        require(rejected, "old schema must require explicit adaptation")
    result = audit_section(rows, {"old_query_count": len(rows), "semantic_field_check_count": total_checks,
                                  "old_schema_rejection_count": 2}, [])
    result.update({"old_schema_directly_accepted_by_new_parser": False,
                   "round101_semantics_preserved_and_strictly_extended": True,
                   "old_limsup_certificates_silently_reused": False,
                   "missing_certificates_produce_undetermined_not_no": True})
    return result


def external_example_queries():
    return [sample_query(), exact_noncommon_query(), lower_time_query(), upper_time_query(),
            infinite_residual_query(), zero_gap_query(), common_query(2, 3, 5), missing_certificate_query(),
            mismatched_certificate_query(), from_previous_query(previous.sample_query()),
            from_common_time_query(previous.base.sample_query())]


def external_examples():
    names = ("standard_mixed", "exact_noncommon", "negative_residual", "positive_residual",
             "infinite_residual", "zero_gap", "higher_order_common", "missing_certificate",
             "mismatched_certificate", "round101_adapter", "common_time_adapter")
    rows, check_count = [], 0
    semantic_fields = ("total_gap", "composite_optimal_ray", "time_relative", "value_relative",
                       "local_value_sum", "shifted_time_modulus", "canonical_common_time",
                       "legacy_common_time_value_modulus", "synchronization_time_residual", "exact_stage_transfer")
    for name, query in zip(names, external_example_queries()):
        baseline = analyze_target(query)
        permuted = analyze_target(permuted_query(query))
        require(canonical_bytes(baseline) == canonical_bytes(permuted), "external permutation")
        for left, right in zip(baseline["stages"], permuted["stages"]):
            for field in semantic_fields:
                require(left[field] == right[field], "external semantic field")
                check_count += 1
        rows.append({"name": name, "input_sha256": sha256(canonical_bytes(query)),
                     "result_sha256": sha256(canonical_bytes(baseline)),
                     "stage_count": len(baseline["stages"]),
                     "pointwise_lossless_sequence_transfer": baseline["pointwise_lossless_sequence_transfer"],
                     "permutation_invariant": True, "limit_inferred_from_finite_input": False})
    result = audit_section(rows, {"external_example_count": len(rows), "permutation_check_count": len(rows),
                                  "semantic_field_check_count": check_count}, [])
    result["finite_external_examples_replace_general_proof"] = False
    return result


def finite_prefix_audit():
    rows, semantic_checks = [], 0
    for index, query in enumerate(external_example_queries()):
        prefix_records = [{"component": row["component"], "time": "0", "prefix_cost": "7"}
                          for row in query["components"]]
        prefixed = copy.deepcopy(query)
        prefixed["stages"] = [{"records": prefix_records, "equivalent_common_time": None}] + prefixed["stages"]
        baseline = analyze_target(query)
        result = analyze_target(prefixed)
        require(len(result["stages"]) == len(baseline["stages"]) + 1, "prefix length")
        require(result["stages"][0]["exact_stage_transfer"] == "yes", "common zero-time prefix")
        for old_row, new_row in zip(baseline["stages"], result["stages"][1:]):
            for field in old_row:
                if field == "stage_index":
                    continue
                require(old_row[field] == new_row[field], "finite prefix semantic invariance")
                semantic_checks += 1
        rows.append({"query_index": index, "prefix_stage_count": 1,
                     "suffix_stage_count": len(baseline["stages"]), "suffix_semantics_invariant": True,
                     "prefix_proves_any_limsup_or_recovery_limit": False})
    result = audit_section(rows, {"prefixed_query_count": len(rows),
                                  "semantic_invariance_check_count": semantic_checks}, [])
    result.update({"finite_prefix_may_be_prepended_without_changing_tail_limits": True,
                   "finite_prefix_alone_proves_limit": False,
                   "finite_bad_stage_can_be_discarded_for_tail_transfer": True})
    return result


def invalid_input_audit():
    cases = []

    def add(name, mutation):
        query = copy.deepcopy(sample_query())
        mutation(query)
        cases.append((name, query))

    add("wrong_schema", lambda q: q.update(schema="wrong"))
    add("extra_top_field", lambda q: q.update(extra=0))
    add("missing_components", lambda q: q.pop("components"))
    add("empty_components", lambda q: q.update(components=[]))
    add("duplicate_component", lambda q: q["components"].append(copy.deepcopy(q["components"][0])))
    add("missing_component_order", lambda q: q["components"][0].pop("order"))
    add("boolean_order", lambda q: q["components"][0].update(order=True))
    add("zero_order", lambda q: q["components"][0].update(order=0))
    add("float_order", lambda q: q["components"][0].update(order=1.0))
    add("empty_component_name", lambda q: q["components"][0].update(component=""))
    add("missing_level", lambda q: q.pop("level"))
    add("negative_level", lambda q: q.update(level="-1"))
    add("boolean_level", lambda q: q.update(level=True))
    add("null_stages", lambda q: q.update(stages=None))
    add("old_common_time_stage", lambda q: q["stages"].__setitem__(0,
            {"common_time": "0", "records": q["stages"][0]["records"]}))
    add("extra_stage_field", lambda q: q["stages"][0].update(common_time="0"))
    add("missing_records", lambda q: q["stages"][0].pop("records"))
    add("missing_certificate_field", lambda q: q["stages"][0].pop("equivalent_common_time"))
    add("empty_records", lambda q: q["stages"][0].update(records=[]))
    add("duplicate_record_component", lambda q: q["stages"][0]["records"].append(
            copy.deepcopy(q["stages"][0]["records"][0])))
    add("unknown_record_component", lambda q: q["stages"][0]["records"].append(
            {"component": "unknown", "time": "0", "prefix_cost": "0"}))
    add("missing_record_coverage", lambda q: q["stages"][0]["records"].pop())
    add("extra_record_field", lambda q: q["stages"][0]["records"][0].update(extra=0))
    add("negative_time", lambda q: q["stages"][0]["records"][0].update(time="-1"))
    add("negative_cost", lambda q: q["stages"][0]["records"][0].update(prefix_cost="-1"))
    add("float_time", lambda q: q["stages"][0]["records"][0].update(time=0.5))
    add("boolean_cost", lambda q: q["stages"][0]["records"][0].update(prefix_cost=True))
    add("null_time", lambda q: q["stages"][0]["records"][0].update(time=None))
    add("old_record_without_time", lambda q: q["stages"][0]["records"][0].pop("time"))
    add("nonobject_stage", lambda q: q["stages"].__setitem__(0, None))
    add("nonobject_record", lambda q: q["stages"][0]["records"].__setitem__(0, None))
    add("negative_certificate", lambda q: q["stages"][1].update(equivalent_common_time="-1"))
    add("float_certificate", lambda q: q["stages"][1].update(equivalent_common_time=6.5))
    add("boolean_certificate", lambda q: q["stages"][1].update(equivalent_common_time=True))
    add("object_certificate", lambda q: q["stages"][1].update(equivalent_common_time={}))
    add("common_time_certificate_mismatch", lambda q: q["stages"][0].update(equivalent_common_time="6"))
    rows = []
    for name, query in cases:
        try:
            analyze_target(query)
            rejected = False
        except (ValueError, TypeError, KeyError, AttributeError):
            rejected = True
        rows.append({"name": name, "rejected": rejected})
    raw_cases = [("invalid_utf8", b"\xff"), ("malformed_json", b"{"),
                 ("nan_constant", b'{"schema":NaN}'), ("infinity_constant", b'{"schema":Infinity}'),
                 ("duplicate_json_key", b'{"schema":"x","schema":"y"}'),
                 ("json_float", canonical_bytes(sample_query()).replace(b'"level":"1"', b'"level":1.0'))]
    for name, raw in raw_cases:
        try:
            analyze_input_bytes(raw)
            rejected = False
        except (ValueError, TypeError, KeyError, AttributeError):
            rejected = True
        rows.append({"name": name, "rejected": rejected})
    violations = [row["name"] for row in rows if not row["rejected"]]
    require(not violations, "invalid inputs must be rejected")
    return {"rows": rows, "invalid_case_count": len(rows), "violation_count": len(violations),
            "all_invalid_cases_rejected": True,
            "noncommon_certificate_envelope_mismatch_is_valid_undetermined_input": True}


def build_audit():
    canonical = canonical_certificate_audit()
    universal = universal_cost_forcing_audit()
    joint = joint_law_boundary_audit()
    finite = finite_synchronization_census()
    compatibility = previous_independent_time_compatibility_audit()
    prefixes = finite_prefix_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (canonical, universal, joint, finite, compatibility, prefixes, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    previous_path = ROOT / "见证/运输/branch01-local-value-shifted-time.json"
    require(sha256(previous_path.read_bytes()) == PREVIOUS_WITNESS_SHA256, "round101 witness identity")
    return {"schema": AUDIT_SCHEMA, "branch": "01", "round": 102, "date": "2026-12-16",
            "claim_ids": CLAIM_IDS,
            "previous_witness": {"path": "见证/运输/branch01-local-value-shifted-time.json",
                                 "sha256": PREVIOUS_WITNESS_SHA256},
            "construction": {
                "round101_claims_used_as_direct_predecessor": ["B01-T242", "B01-T243"],
                "round093_exact_joint_law_used": ["B01-T226", "B01-T227"],
                "main_uses_round101_exact_optimal_rays_and_sorted_aggregation": True,
                "independent_dynamically_loads_only_round101_read_only_endpoint": True,
                "strict_independent_time_synchronization_query_schema": True,
                "explicit_round101_and_common_time_adapters_only": True,
                "canonical_certificate_audit_separately_named": True,
                "universal_cost_forcing_audit_separately_named": True,
                "joint_law_boundary_audit_separately_named": True,
                "finite_synchronization_census_separately_named": True,
                "previous_independent_time_compatibility_audit_separately_named": True,
                "finite_prefix_audit_separately_named": True,
                "external_examples_and_invalid_input_audit_separately_named": True,
                "reads_saved_round102_target": False, "solver_used": False,
                "automatic_common_time_inverse_performed": False, "numeric_root_finding_used": False,
                "finite_samples_used_as_general_limit_proof": False,
                "finite_stages_used_to_infer_recovery_or_clock_law": False},
            "definitions": {
                "component_time": "each component has its own arbitrary nonnegative time t_alpha,n",
                "gap": "C_n=sum_alpha c_alpha,n after own-time reoptimization",
                "envelope": "F_n=sum_alpha G_{a_alpha}(t_alpha,n)",
                "common_envelope": "H(s)=sum_alpha G_{a_alpha}(s)",
                "canonical_common_time": "the unique s satisfying H(s)=F_n",
                "time_relative": "T_n=sum_alpha theta(c_alpha,n,t_alpha,n)",
                "common_time_relative": "Theta(C_n,s), zero for C=0, infinity for C>0=s, otherwise C/s",
                "synchronization_residual": "Delta_n=T_n-Theta(C_n,s) with infinity minus infinity conventionally zero",
                "legacy_R": "C_n^(minimum_order+1)/(1+s), distinct from the actual V_n=C_n/F_n"},
            "canonical_certificate_audit": canonical,
            "universal_cost_forcing_audit": universal,
            "joint_law_boundary_audit": joint,
            "finite_synchronization_census": finite,
            "previous_independent_time_compatibility_audit": compatibility,
            "finite_prefix_audit": prefixes, "external_examples": external,
            "invalid_input_audit": invalid,
            "migration_tiers": {
                "unchanged": ["common-time submodel", "zero-gap stages", "round101 recovery implications"],
                "modified_certificate": ["positive-gap fixed-cost exact transfer with H(s)=F and Delta=0",
                                          "previously proved positive-slope affine-clock parameter changes"],
                "common_time_essential": ["cost-independent universal exact migration",
                                           "direct use of old joint law, regions, projections and realization fibers"]},
            "boundaries": {
                "fixed_finite_positive_integer_algebraic_tail_components_covered": True,
                "unique_envelope_equivalent_common_time_exists_for_every_stage": True,
                "positive_gap_fixed_cost_exact_transfer_iff_zero_residual_proved": True,
                "zero_gap_exact_transfer_without_certificate_proved": True,
                "all_stage_zero_residual_suffices_for_pointwise_lossless_old_limsup_tower_transfer": True,
                "cost_independent_universal_exact_transfer_iff_common_time_proved": True,
                "negative_residual_old_joint_law_counterexample_proved": True,
                "positive_residual_distinguished_from_absolute_unrealizability": True,
                "missing_or_mismatched_certificate_is_undetermined_not_no": True,
                "limsup_only_subsequence_synchronization_classified": False,
                "zero_residual_claimed_necessary_for_every_limsup_only_migration_form": False,
                "arbitrary_independent_time_exact_limsup_triples_classified": False,
                "independent_time_joint_regions_projections_or_fibers_classified": False,
                "automatic_independent_time_synchronization_performed": False,
                "arbitrary_real_exact_inputs_accepted": False, "arbitrary_real_orders_covered": False,
                "infinite_component_families_covered": False,
                "finite_stage_list_proves_recovery_limit": False,
                "finite_grid_used_as_general_proof": False, "round066_formal_objects_created": False,
                "further_independent_time_projection_tower_authorized": False},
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
