"""Independent standard-library verifier for branch 01, round 082."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-certificate-composition.json"
INPUT_SCHEMA = "typeb.branch01.certificate-composition-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.certificate-composition.result.v1"
AUDIT_SCHEMA = "typeb.branch01.certificate-composition.audit.v1"
CLAIM_IDS = ["B01-T204", "B01-T205"]
PREVIOUS_WITNESS_SHA256 = "04857a1067a88bd98ff40adb506d0f11318f6878741ed798f70f16d1aa69f955"
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2))
AUDIT_VALUES = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(3))


def require(condition, message="invalid input"):
    if not condition:
        raise ValueError(message)


def canonical_bytes(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def no_duplicate_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def reject_float(text):
    raise ValueError("JSON floating-point numbers are not accepted: " + text)


def reject_constant(text):
    raise ValueError("non-finite JSON constants are not accepted: " + text)


def parse_json(raw):
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicate_pairs,
                          parse_float=reject_float, parse_constant=reject_constant)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid JSON input") from exc


def exact_rational(value, field):
    require(type(value) is int or type(value) is str, field)
    try:
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(field) from exc
    return answer


def exact_text(value):
    return "infinity" if value == math.inf else str(value)


def unique_strings(values, field, nonempty=True):
    require(type(values) is list and (bool(values) or not nonempty), field)
    require(all(type(value) is str and bool(value) for value in values), field)
    require(len(set(values)) == len(values), field + " must be unique")
    return sorted(values)


def normalize_query(query):
    fields = {"schema", "universe", "certificates", "level"}
    require(type(query) is dict and set(query) == fields, "query fields")
    require(query["schema"] == INPUT_SCHEMA, "input schema")
    universe = unique_strings(query["universe"], "universe")
    certificates = query["certificates"]
    require(type(certificates) is list and bool(certificates), "certificates")
    normalized = []
    identifiers = []
    for certificate in certificates:
        require(type(certificate) is dict and set(certificate) ==
                {"id", "compatible", "lower", "upper", "sources"}, "certificate fields")
        identifier = certificate["id"]
        require(type(identifier) is str and bool(identifier), "certificate id")
        identifiers.append(identifier)
        compatible = unique_strings(certificate["compatible"], "compatible extensions")
        require(set(compatible) <= set(universe), "compatible extension outside universe")
        lower = exact_rational(certificate["lower"], "certificate lower")
        require(lower >= 0, "certificate lower must be nonnegative")
        if certificate["upper"] == "infinity":
            upper = math.inf
            upper_text = "infinity"
        else:
            upper = exact_rational(certificate["upper"], "certificate upper")
            require(upper >= 0, "certificate upper must be nonnegative")
            upper_text = str(upper)
        require(lower <= upper, "certificate interval must be nonempty")
        sources = unique_strings(certificate["sources"], "certificate sources")
        normalized.append({"id": identifier, "compatible": compatible,
                           "lower": str(lower), "upper": upper_text, "sources": sources})
    require(len(set(identifiers)) == len(identifiers), "certificate ids must be unique")
    normalized.sort(key=lambda certificate: certificate["id"])
    level = exact_rational(query["level"], "level")
    require(level >= 0, "level must be nonnegative")
    return {"schema": INPUT_SCHEMA, "universe": universe,
            "certificates": normalized, "level": str(level)}


def certificate_upper(certificate):
    return math.inf if certificate["upper"] == "infinity" else Fraction(certificate["upper"])


def common_extensions(certificates, universe):
    return [extension for extension in universe
            if all(extension in certificate["compatible"] for certificate in certificates)]


def inclusion_minimal_empty_core(certificates, universe):
    core = list(certificates)
    while len(core) > 1:
        for index in range(len(core)):
            candidate = core[:index] + core[index + 1:]
            if not common_extensions(candidate, universe):
                core = candidate
                break
        else:
            break
    return [certificate["id"] for certificate in core]


def interval_answers(lower, upper, level):
    level_answer = ("member" if upper <= level else
                    "nonmember" if lower > level else "undetermined")
    exact_answer = "yes" if upper == 0 else "no" if lower > 0 else "undetermined"
    return level_answer, exact_answer


def positive_witness(upper, level=None):
    if upper != math.inf:
        return upper
    return Fraction(1) if level is None else level + 1


def assemble_result(normalized, join, lower, upper):
    certificates = normalized["certificates"]
    level = Fraction(normalized["level"])
    lower_attainers = [certificate["id"] for certificate in certificates
                       if Fraction(certificate["lower"]) == lower]
    upper_attainers = [certificate["id"] for certificate in certificates
                       if certificate_upper(certificate) == upper]
    selected_lower = lower_attainers[0]
    selected_upper = upper_attainers[0]
    by_id = {certificate["id"]: certificate for certificate in certificates}
    source_union = sorted({source for certificate in certificates
                           for source in certificate["sources"]})
    raw_bounds = {"lower": exact_text(lower), "upper": exact_text(upper)}
    consistent = bool(join) and lower <= upper
    contradiction = None
    if not join:
        core_ids = inclusion_minimal_empty_core(certificates, normalized["universe"])
        contradiction = {
            "kind": "empty_compatible_intersection",
            "common_extension": None,
            "observation_core_certificate_ids": core_ids,
            "observation_core_sources": sorted({source for identifier in core_ids
                                                for source in by_id[identifier]["sources"]}),
            "observation_core_is_inclusion_minimal": True,
            "minimum_cardinality_core_claimed": False,
            "numeric_conflict_certificate_ids": None,
            "numeric_conflict_sources": None,
            "numeric_overlap_does_not_imply_compatibility": True,
        }
    elif lower > upper:
        pair = sorted({selected_lower, selected_upper})
        contradiction = {
            "kind": "empty_certified_interval",
            "common_extension": join[0],
            "observation_core_certificate_ids": None,
            "observation_core_sources": None,
            "observation_core_is_inclusion_minimal": None,
            "minimum_cardinality_core_claimed": False,
            "numeric_conflict_certificate_ids": pair,
            "numeric_conflict_sources": sorted({source for identifier in pair
                                                for source in by_id[identifier]["sources"]}),
            "numeric_overlap_does_not_imply_compatibility": True,
        }
    level_answer, exact_answer = interval_answers(lower, upper, level)
    level_witnesses = {"applicable": consistent and level_answer == "undetermined",
                       "member": None, "nonmember": None}
    exact_witnesses = {"applicable": consistent and exact_answer == "undetermined",
                       "zero": None, "positive": None}
    if consistent and level_answer == "undetermined":
        require(lower <= level < upper)
        level_witnesses.update({
            "member": {"extension": join[0], "threshold": str(lower)},
            "nonmember": {"extension": join[0],
                          "threshold": exact_text(positive_witness(upper, level))},
        })
    if consistent and exact_answer == "undetermined":
        require(lower == 0 < upper)
        exact_witnesses.update({
            "zero": {"extension": join[0], "threshold": "0"},
            "positive": {"extension": join[0],
                         "threshold": exact_text(positive_witness(upper))},
        })
    return {
        "schema": OUTPUT_SCHEMA,
        "input": normalized,
        "status": "consistent" if consistent else "contradictory",
        "composition": {
            "common_extensions": join,
            "common_extension_count": len(join),
            "raw_merged_bounds": raw_bounds,
            "certified_interval": raw_bounds if consistent else None,
            "lower_rule": "max of certificate lower bounds",
            "upper_rule": "min of certificate upper bounds",
            "merged_bounds_are_fixed_actual_extrema": None,
            "fixed_actual_sharpness_inferred": False,
            "numeric_overlap_implies_nonempty_observation_intersection": False,
        },
        "contradiction": contradiction,
        "provenance": {
            "certificate_ids": [certificate["id"] for certificate in certificates],
            "source_union": source_union,
            "lower_attainer_certificate_ids": lower_attainers,
            "upper_attainer_certificate_ids": upper_attainers,
            "selected_lower_certificate_id": selected_lower,
            "selected_upper_certificate_id": selected_upper,
            "selected_lower_sources": by_id[selected_lower]["sources"],
            "selected_upper_sources": by_id[selected_upper]["sources"],
            "minimum_source_core_claimed": False,
        },
        "decision": {
            "semantics": "all designated-extension threshold models satisfying the certificate conjunction",
            "level": str(level),
            "absolute_level": level_answer if consistent else "not_applicable",
            "exact_sequence": exact_answer if consistent else "not_applicable",
            "strongest_sound_answer": True if consistent else None,
            "complete_for_all_certificate_models": True if consistent else None,
            "fixed_actual_threshold_answer_claimed": False,
            "level_undetermined_witnesses": level_witnesses,
            "exact_undetermined_witnesses": exact_witnesses,
        },
        "construction_reads_saved_target": False,
        "solver_used": False,
    }


def analyze_target(query):
    normalized = normalize_query(query)
    certificates = normalized["certificates"]
    join = []
    point_intervals = {}
    for extension in normalized["universe"]:
        active = [certificate for certificate in certificates
                  if extension in certificate["compatible"]]
        if not active:
            continue
        point_lower = max(Fraction(certificate["lower"]) for certificate in active)
        point_upper = min(certificate_upper(certificate) for certificate in active)
        point_intervals[extension] = (point_lower, point_upper)
        if len(active) == len(certificates):
            join.append(extension)
    if join:
        lower, upper = point_intervals[join[0]]
        if lower <= upper:
            completion = {extension: max((Fraction(certificate["lower"])
                                          for certificate in certificates
                                          if extension in certificate["compatible"]), default=Fraction(0))
                          for extension in normalized["universe"]}
            for certificate in certificates:
                require(all(Fraction(certificate["lower"]) <= completion[extension] <=
                            certificate_upper(certificate)
                            for extension in certificate["compatible"]))
    else:
        lower = max(Fraction(certificate["lower"]) for certificate in certificates)
        upper = min(certificate_upper(certificate) for certificate in certificates)
    return assemble_result(normalized, join, lower, upper)


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def certificate_pool():
    return [
        {"id": "A", "compatible": ["r0", "r1"], "lower": "0", "upper": "1",
         "sources": ["audit:A", "shared"]},
        {"id": "B", "compatible": ["r1", "r2"], "lower": "0", "upper": "1",
         "sources": ["audit:B"]},
        {"id": "C", "compatible": ["r0"], "lower": "0", "upper": "0",
         "sources": ["audit:C", "shared"]},
        {"id": "D", "compatible": ["r0", "r1", "r2"], "lower": "2", "upper": "infinity",
         "sources": ["audit:D"]},
        {"id": "E", "compatible": ["r0", "r1"], "lower": "1/2", "upper": "infinity",
         "sources": ["audit:E"]},
        {"id": "F", "compatible": ["r1"], "lower": "0", "upper": "infinity",
         "sources": ["audit:F"]},
        {"id": "G", "compatible": ["r2"], "lower": "0", "upper": "1",
         "sources": ["audit:G", "shared"]},
        {"id": "H", "compatible": ["r0", "r1", "r2"], "lower": "0", "upper": "infinity",
         "sources": ["audit:H"]},
    ]


def make_query(indices, level=Fraction(0)):
    pool = certificate_pool()
    return {"schema": INPUT_SCHEMA, "universe": ["r0", "r1", "r2"],
            "certificates": [dict(pool[index]) for index in indices],
            "level": str(level)}


def brute_force_models(normalized):
    universe = normalized["universe"]
    certificates = normalized["certificates"]
    join = [extension for extension in universe
            if sum(extension in certificate["compatible"] for certificate in certificates) ==
            len(certificates)]
    pairs = set()
    state = {"valid": 0, "visits": 0}
    if not join:
        return {"pairs": pairs, "valid_assignment_count": 0, "visits": 0}
    assignment = {}

    def visit(position):
        if position < len(universe):
            for value in AUDIT_VALUES:
                assignment[universe[position]] = value
                visit(position + 1)
            assignment.pop(universe[position], None)
            return
        state["visits"] += 1
        valid = True
        for certificate in certificates:
            lower = Fraction(certificate["lower"])
            upper = certificate_upper(certificate)
            for extension in certificate["compatible"]:
                if not lower <= assignment[extension] <= upper:
                    valid = False
                    break
            if not valid:
                break
        if valid:
            state["valid"] += 1
            for extension in join:
                pairs.add((extension, assignment[extension]))

    visit(0)
    return {"pairs": pairs, "valid_assignment_count": state["valid"],
            "visits": state["visits"]}


def finite_certificate_census():
    keys = (
        "family_count", "consistent_family_count", "empty_compatible_intersection_count",
        "empty_certified_interval_count", "brute_force_assignment_visit_count",
        "valid_assignment_count", "designated_model_pair_count",
        "level_query_count", "exact_zero_query_count", "complete_answer_check_count",
        "contradiction_not_applicable_check_count", "level_member", "level_nonmember",
        "level_undetermined", "level_not_applicable", "exact_visibility_yes",
        "exact_visibility_no", "exact_visibility_undetermined", "exact_not_applicable",
        "level_undetermined_witness_pair_count", "exact_undetermined_witness_pair_count",
        "observation_core_check_count", "numeric_core_check_count",
        "provenance_check_count", "selected_bound_check_count",
        "one_certificate_refinement_count", "refinement_endpoint_check_count",
        "refinement_preservation_check_count", "refinement_to_contradiction_count",
        "contradiction_persistence_check_count",
    )
    counts = dict.fromkeys(keys, 0)
    result_cache = {}
    model_cache = {}
    rows = []

    def get_result(indices, level=Fraction(0)):
        key = (indices, level)
        if key not in result_cache:
            result_cache[key] = analyze_target(make_query(indices, level))
        return result_cache[key]

    for size in (1, 2, 3):
        for indices in itertools.combinations(range(8), size):
            base = get_result(indices)
            normalized = base["input"]
            by_id = {certificate["id"]: certificate for certificate in normalized["certificates"]}
            models = brute_force_models(normalized)
            model_cache[indices] = models
            pairs = models["pairs"]
            counts["family_count"] += 1
            counts["brute_force_assignment_visit_count"] += models["visits"]
            counts["valid_assignment_count"] += models["valid_assignment_count"]
            counts["designated_model_pair_count"] += len(pairs)
            status = base["status"]
            if status == "consistent":
                counts["consistent_family_count"] += 1
                require(pairs and models["valid_assignment_count"] > 0)
            else:
                require(not pairs and models["valid_assignment_count"] == 0)
                kind = base["contradiction"]["kind"]
                counts[kind + "_count"] += 1
            join = base["composition"]["common_extensions"]
            lower = Fraction(base["composition"]["raw_merged_bounds"]["lower"])
            upper_text = base["composition"]["raw_merged_bounds"]["upper"]
            upper = math.inf if upper_text == "infinity" else Fraction(upper_text)
            expected_sources = sorted({source for certificate in normalized["certificates"]
                                       for source in certificate["sources"]})
            require(base["provenance"]["source_union"] == expected_sources)
            counts["provenance_check_count"] += 1
            selected_lower = by_id[base["provenance"]["selected_lower_certificate_id"]]
            selected_upper = by_id[base["provenance"]["selected_upper_certificate_id"]]
            require(Fraction(selected_lower["lower"]) == lower)
            require(certificate_upper(selected_upper) == upper)
            counts["selected_bound_check_count"] += 2
            contradiction = base["contradiction"]
            if contradiction is not None and contradiction["kind"] == "empty_compatible_intersection":
                core_ids = contradiction["observation_core_certificate_ids"]
                core = [by_id[identifier] for identifier in core_ids]
                require(not common_extensions(core, normalized["universe"]))
                for identifier in core_ids:
                    remainder = [certificate for certificate in core
                                 if certificate["id"] != identifier]
                    require(common_extensions(remainder, normalized["universe"]))
                counts["observation_core_check_count"] += 1 + len(core_ids)
            elif contradiction is not None:
                require(Fraction(selected_lower["lower"]) > certificate_upper(selected_upper))
                common = contradiction["common_extension"]
                require(common in selected_lower["compatible"] and
                        common in selected_upper["compatible"])
                require(set(contradiction["numeric_conflict_certificate_ids"]) ==
                        {selected_lower["id"], selected_upper["id"]})
                counts["numeric_core_check_count"] += 3
            level_answers = {}
            for level in LEVELS:
                current = get_result(indices, level)
                decision = current["decision"]
                answer = decision["absolute_level"]
                level_answers[str(level)] = answer
                counts["level_query_count"] += 1
                counts["level_" + answer] += 1
                if status == "contradictory":
                    require(answer == "not_applicable" and not pairs)
                    counts["contradiction_not_applicable_check_count"] += 1
                    continue
                expected = ("member" if all(value <= level for _, value in pairs) else
                            "nonmember" if all(value > level for _, value in pairs)
                            else "undetermined")
                require(answer == expected)
                counts["complete_answer_check_count"] += 1
                witnesses = decision["level_undetermined_witnesses"]
                if answer == "undetermined":
                    require(witnesses["applicable"])
                    member = witnesses["member"]
                    nonmember = witnesses["nonmember"]
                    member_value = Fraction(member["threshold"])
                    nonmember_value = Fraction(nonmember["threshold"])
                    require(member_value <= level < nonmember_value)
                    require((member["extension"], member_value) in pairs)
                    require((nonmember["extension"], nonmember_value) in pairs)
                    counts["level_undetermined_witness_pair_count"] += 1
                else:
                    require(not witnesses["applicable"])
            exact = base["decision"]["exact_sequence"]
            counts["exact_zero_query_count"] += 1
            counts["exact_" + ("visibility_" if exact in ("yes", "no", "undetermined") else "") + exact] += 1
            if status == "consistent":
                expected_exact = ("yes" if all(value == 0 for _, value in pairs) else
                                  "no" if all(value > 0 for _, value in pairs)
                                  else "undetermined")
                require(exact == expected_exact)
                counts["complete_answer_check_count"] += 1
                witnesses = base["decision"]["exact_undetermined_witnesses"]
                if exact == "undetermined":
                    zero = witnesses["zero"]
                    positive = witnesses["positive"]
                    positive_value = Fraction(positive["threshold"])
                    require((zero["extension"], Fraction(0)) in pairs)
                    require(positive_value > 0 and
                            (positive["extension"], positive_value) in pairs)
                    counts["exact_undetermined_witness_pair_count"] += 1
            else:
                require(exact == "not_applicable")
                counts["contradiction_not_applicable_check_count"] += 1
            rows.append({
                "certificate_ids": [pool_id for pool_id in
                                    base["provenance"]["certificate_ids"]],
                "status": status, "common_extensions": join,
                "raw_merged_bounds": base["composition"]["raw_merged_bounds"],
                "level_answers": level_answers, "exact_zero_answer": exact,
                "contradiction_kind": None if contradiction is None else contradiction["kind"],
                "observation_core": (None if contradiction is None else
                                     contradiction["observation_core_certificate_ids"]),
                "numeric_core": (None if contradiction is None else
                                 contradiction["numeric_conflict_certificate_ids"]),
                "valid_assignment_count": models["valid_assignment_count"],
                "designated_model_pair_count": len(pairs),
            })
    for size in (1, 2):
        for indices in itertools.combinations(range(8), size):
            for extra in range(8):
                if extra in indices:
                    continue
                refined_indices = tuple(sorted(indices + (extra,)))
                old = get_result(indices)
                new = get_result(refined_indices)
                counts["one_certificate_refinement_count"] += 1
                if old["status"] == "contradictory":
                    require(new["status"] == "contradictory")
                    counts["contradiction_persistence_check_count"] += 1
                    continue
                if new["status"] == "contradictory":
                    counts["refinement_to_contradiction_count"] += 1
                    continue
                old_composition = old["composition"]
                new_composition = new["composition"]
                require(set(new_composition["common_extensions"]) <=
                        set(old_composition["common_extensions"]))
                old_lower = Fraction(old_composition["certified_interval"]["lower"])
                new_lower = Fraction(new_composition["certified_interval"]["lower"])
                old_upper_text = old_composition["certified_interval"]["upper"]
                new_upper_text = new_composition["certified_interval"]["upper"]
                old_upper = math.inf if old_upper_text == "infinity" else Fraction(old_upper_text)
                new_upper = math.inf if new_upper_text == "infinity" else Fraction(new_upper_text)
                require(old_lower <= new_lower and new_upper <= old_upper)
                counts["refinement_endpoint_check_count"] += 3
                for level in LEVELS:
                    old_answer = get_result(indices, level)["decision"]["absolute_level"]
                    new_answer = get_result(refined_indices, level)["decision"]["absolute_level"]
                    require(old_answer == "undetermined" or new_answer == old_answer)
                    counts["refinement_preservation_check_count"] += 1
                old_exact = old["decision"]["exact_sequence"]
                new_exact = new["decision"]["exact_sequence"]
                require(old_exact == "undetermined" or new_exact == old_exact)
                counts["refinement_preservation_check_count"] += 1
    require(counts["family_count"] == 92)
    require(counts["one_certificate_refinement_count"] == 224)
    require(counts["consistent_family_count"] > 0 and
            counts["empty_compatible_intersection_count"] > 0 and
            counts["empty_certified_interval_count"] > 0)
    return {
        "name": "separately_named_finite_certificate_model_enumeration_audit",
        "universe": ["r0", "r1", "r2"], "certificate_pool": certificate_pool(),
        "family_sizes": [1, 2, 3], "levels": [str(level) for level in LEVELS],
        "enumeration_values": [str(value) for value in AUDIT_VALUES],
        "counts": counts, "rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
        "main_algorithm_enumerates_threshold_assignments": False,
        "finite_audit_replaces_general_proof": False,
        "violation_count": 0,
    }


def external_examples():
    cases = [
        ("consistent_interval_refinement", (0, 4), Fraction(1, 2)),
        ("observation_contradiction_with_numeric_overlap", (1, 2), Fraction(0)),
        ("numeric_contradiction_with_common_extension", (0, 3), Fraction(1)),
        ("definite_member_and_zero", (0, 2), Fraction(0)),
        ("definite_nonmember_and_positive", (3,), Fraction(1)),
        ("identity_certificate_retains_provenance", (0, 7), Fraction(1, 2)),
        ("nontrivial_observation_core", (0, 1, 2), Fraction(0)),
    ]
    rows = []
    for name, indices, level in cases:
        query = make_query(indices, level)
        rows.append({"name": name, "query": query, "result": analyze_target(query)})
    by_name = {row["name"]: row["result"] for row in rows}
    refined = by_name["consistent_interval_refinement"]
    require(refined["composition"]["certified_interval"] == {"lower": "1/2", "upper": "1"})
    require(refined["decision"]["absolute_level"] == "undetermined")
    observation = by_name["observation_contradiction_with_numeric_overlap"]
    require(observation["status"] == "contradictory" and
            observation["contradiction"]["kind"] == "empty_compatible_intersection")
    require(observation["composition"]["raw_merged_bounds"] == {"lower": "0", "upper": "0"})
    numeric = by_name["numeric_contradiction_with_common_extension"]
    require(numeric["composition"]["common_extensions"] and
            numeric["composition"]["raw_merged_bounds"] == {"lower": "2", "upper": "1"})
    require(numeric["contradiction"]["kind"] == "empty_certified_interval")
    require(by_name["definite_member_and_zero"]["decision"]["exact_sequence"] == "yes")
    require(by_name["definite_nonmember_and_positive"]["decision"]["exact_sequence"] == "no")
    identity = by_name["identity_certificate_retains_provenance"]
    require(identity["provenance"]["source_union"] == ["audit:A", "audit:H", "shared"])
    core = by_name["nontrivial_observation_core"]["contradiction"]
    require(core["observation_core_certificate_ids"] == ["B", "C"])
    query = make_query((0, 4), Fraction(1, 2))
    permuted = {"schema": INPUT_SCHEMA, "universe": ["r2", "r0", "r1"],
                "certificates": [dict(query["certificates"][1], sources=list(reversed(query["certificates"][1]["sources"]))),
                                 dict(query["certificates"][0], compatible=list(reversed(query["certificates"][0]["compatible"])))],
                "level": "1/2"}
    require(canonical_bytes(analyze_target(query)) == canonical_bytes(analyze_target(permuted)))
    return {"rows": rows, "certificate_order_and_list_permutation_invariant": True}


def fixed_actual_counterexample():
    query = {
        "schema": INPUT_SCHEMA, "universe": ["a", "b", "d", "e", "f"],
        "certificates": [
            {"id": "left", "compatible": ["a", "b", "d"], "lower": "0", "upper": "10",
             "sources": ["actual:left"]},
            {"id": "right", "compatible": ["b", "e", "f"], "lower": "2", "upper": "8",
             "sources": ["actual:right"]},
        ], "level": "4",
    }
    actual = {"a": Fraction(0), "b": Fraction(5), "d": Fraction(10),
              "e": Fraction(2), "f": Fraction(8)}
    result = analyze_target(query)
    left_values = [actual[name] for name in ("a", "b", "d")]
    right_values = [actual[name] for name in ("b", "e", "f")]
    require((min(left_values), max(left_values)) == (Fraction(0), Fraction(10)))
    require((min(right_values), max(right_values)) == (Fraction(2), Fraction(8)))
    require(result["composition"]["common_extensions"] == ["b"])
    require(result["composition"]["certified_interval"] == {"lower": "2", "upper": "8"})
    require(result["decision"]["absolute_level"] == "undetermined")
    require(actual["b"] > 4)
    return {
        "name": "separately_sharp_certificates_need_not_be_sharp_after_conjunction",
        "query": query, "actual_thresholds": {key: str(value) for key, value in actual.items()},
        "left_actual_extrema": ["0", "10"], "right_actual_extrema": ["2", "8"],
        "intersection_actual_extrema": ["5", "5"], "merged_bounds": ["2", "8"],
        "each_input_certificate_is_sharp_on_its_own_compatible_set": True,
        "merged_bounds_are_sharp_for_the_fixed_actual_function_on_intersection": False,
        "certificate_model_answer_at_level_4": result["decision"]["absolute_level"],
        "fixed_actual_answer_at_level_4": "nonmember",
        "distinction": "certificate-model completeness is not fixed-actual-function completeness",
    }


def invalid_input_audit():
    valid = make_query((0, 4), Fraction(1, 2))
    cases = []

    def add_object(name, query):
        cases.append((name, canonical_bytes(query)))

    def one_certificate(name, certificate):
        add_object(name, dict(valid, certificates=[certificate]))

    add_object("unknown_outer_field", dict(valid, extra=0))
    add_object("wrong_schema", dict(valid, schema="wrong"))
    add_object("empty_universe", dict(valid, universe=[]))
    add_object("duplicate_universe_entry", dict(valid, universe=["r0", "r0", "r1"]))
    add_object("empty_certificate_list", dict(valid, certificates=[]))
    add_object("duplicate_certificate_id", dict(valid, certificates=[valid["certificates"][0],
                                                                     valid["certificates"][0]]))
    one_certificate("unknown_certificate_field", dict(valid["certificates"][0], extra=0))
    one_certificate("empty_compatible_set", dict(valid["certificates"][0], compatible=[]))
    one_certificate("duplicate_compatible_entry", dict(valid["certificates"][0],
                                                       compatible=["r0", "r0"]))
    one_certificate("unknown_compatible_extension", dict(valid["certificates"][0],
                                                         compatible=["outside"]))
    one_certificate("empty_sources", dict(valid["certificates"][0], sources=[]))
    one_certificate("duplicate_source", dict(valid["certificates"][0], sources=["s", "s"]))
    one_certificate("boolean_source", dict(valid["certificates"][0], sources=[True]))
    one_certificate("negative_lower", dict(valid["certificates"][0], lower="-1"))
    one_certificate("boolean_lower", dict(valid["certificates"][0], lower=True))
    one_certificate("lower_above_upper", dict(valid["certificates"][0], lower="2", upper="1"))
    one_certificate("wrong_infinity_spelling", dict(valid["certificates"][0], upper="inf"))
    add_object("negative_level", dict(valid, level="-1"))
    raw = canonical_bytes(valid)
    cases.extend([
        ("duplicate_outer_key", raw.replace(b'"level":"1/2"', b'"level":"1/2","level":"1/2"')),
        ("duplicate_nested_key", raw.replace(b'"lower":"0"', b'"lower":"0","lower":"0"')),
        ("nested_float", raw.replace(b'"level":"1/2"', b'"level":0.5')),
        ("nonfinite_constant", b'{"schema":NaN}'),
        ("infinity_constant", raw.replace(b'"upper":"1"', b'"upper":Infinity')),
        ("invalid_utf8", b"\xff"),
        ("top_level_array", b"[]"),
    ])
    rows = []
    for name, raw_case in cases:
        try:
            analyze_input_bytes(raw_case)
        except (ValueError, AssertionError):
            rows.append({"name": name, "rejected": True})
        else:
            raise AssertionError("invalid round-082 input accepted: " + name)
    return {"invalid_input_count": len(rows), "rows": rows, "violation_count": 0}


def general_laws():
    return {
        "B01-T204": {
            "certificate": "C=(E,ell,u,S), with nonempty finite E, 0<=ell<=u, and source set S",
            "model": "a designated common extension R in the intersection of E_i and a threshold assignment satisfying every certificate on its own E_i",
            "consistency": "a model exists iff the common extension set is nonempty and max lower <= min upper",
            "merged_bounds": "on a nonempty common extension set, max lower and min upper are reliable",
            "feasible_designated_values": "exactly the merged interval; every value in it has a global model completion",
            "level_rule": "member iff merged upper<=L; nonmember iff merged lower>L; otherwise undetermined",
            "zero_rule": "yes iff merged upper=0; no iff merged lower>0; otherwise undetermined",
            "certificate_model_completeness": True,
            "fixed_actual_extrema_inferred": False,
            "numeric_overlap_implies_observation_compatibility": False,
            "contradiction_is_not_undetermined_or_no": True,
        },
        "B01-T205": {
            "semantic_refinement": "smaller common extension set, higher lower bound, and lower upper bound",
            "consistent_conjunction_universal_property": "it refines every input and every common refinement refines it",
            "definite_answers_persist_under_consistent_refinement": True,
            "empty_intersection_core": "repeated deletion ends at an inclusion-minimal empty-intersection subfamily",
            "minimum_cardinality_core_claimed": False,
            "numeric_conflict_core": "one attaining lower certificate, one attaining upper certificate, and one common extension",
            "source_union_and_endpoint_attainers_recorded": True,
            "canonical_input_ordering_makes_composition_permutation_invariant": True,
            "native_input_schema": INPUT_SCHEMA, "native_output_schema": OUTPUT_SCHEMA,
            "main_analysis_enumerates_threshold_assignments": False,
            "finite_model_enumeration_is_audit_only": True,
            "round080_gateway_modified": False,
            "arbitrary_infinite_universe_algorithm_claimed": False,
        },
    }


def build():
    census = finite_certificate_census()
    examples = external_examples()
    counterexample = fixed_actual_counterexample()
    invalid = invalid_input_audit()
    result = {
        "schema": AUDIT_SCHEMA, "round": 82, "direct_previous_round": 81,
        "title": "认证区间与证书组合代数", "status": "PASS",
        "claims": CLAIM_IDS, "general_laws": general_laws(),
        "finite_certificate_model_census": census,
        "external_examples": examples,
        "fixed_actual_counterexample": counterexample,
        "invalid_input_audit": invalid,
        "construction": {
            "reads_saved_round082_target": False, "solver_used": False,
            "ordinary_analysis_reads_repository_files": False,
            "main_analysis_enumerates_threshold_assignments": False,
            "finite_enumeration_audit_separately_named": True,
            "independent_enumeration_is_not_main_algorithm": True,
        },
        "boundaries": {
            "round066_formal_objects_created": False,
            "previous_witnesses_modified": False,
            "merged_bounds_called_fixed_actual_extrema": False,
            "numeric_overlap_called_observation_compatibility": False,
            "contradiction_called_undetermined_or_no": False,
            "minimum_cardinality_core_claimed": False,
            "arbitrary_infinite_universe_algorithm_claimed": False,
            "round080_gateway_modified": False,
            "finite_audit_replaces_general_proof": False,
            "next_round_authorized": False,
            "remote_upload_performed": False, "package_created": False,
        },
        "previous_round": {
            "round": 81, "witness_sha256": PREVIOUS_WITNESS_SHA256,
            "seal_status_at_round082_start": "FINAL_READONLY_SEAL_OK",
        },
        "violation_count": census["violation_count"] + invalid["violation_count"],
    }
    require(result["violation_count"] == 0)
    return result


def audit_payload(audit):
    counts = audit["finite_certificate_model_census"]["counts"]
    invalid = audit["invalid_input_audit"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA, "round": 82, "claims": CLAIM_IDS,
        "status": audit["status"],
        "family_count": counts["family_count"],
        "consistent_family_count": counts["consistent_family_count"],
        "empty_compatible_intersection_count": counts["empty_compatible_intersection_count"],
        "empty_certified_interval_count": counts["empty_certified_interval_count"],
        "brute_force_assignment_visit_count": counts["brute_force_assignment_visit_count"],
        "level_query_count": counts["level_query_count"],
        "exact_zero_query_count": counts["exact_zero_query_count"],
        "complete_answer_check_count": counts["complete_answer_check_count"],
        "one_certificate_refinement_count": counts["one_certificate_refinement_count"],
        "refinement_preservation_check_count": counts["refinement_preservation_check_count"],
        "invalid_input_count": invalid["invalid_input_count"],
        "rows_sha256": audit["finite_certificate_model_census"]["rows_sha256"],
        "violation_count": audit["violation_count"],
        "construction_reads_saved_target": False, "solver_used": False,
        "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
        "witness": str(WITNESS.relative_to(ROOT)),
        "witness_bytes": len(raw), "witness_sha256": sha256(raw),
    }


def read_witness(path=None):
    path = WITNESS if path is None else Path(path)
    raw = path.read_bytes()
    saved = parse_json(raw)
    require(type(saved) is dict and saved.get("schema") == AUDIT_SCHEMA)
    require(canonical_bytes(saved) == raw, "witness must be canonical")
    return saved


def verify_witness(saved):
    require(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 82)
    require(saved["claims"] == CLAIM_IDS and saved["status"] == "PASS")
    fresh = build()
    require(canonical_bytes(saved) == canonical_bytes(fresh), "frozen witness mismatch")
    return audit_payload(fresh)


def replay_saved(saved):
    require(canonical_bytes(saved) == canonical_bytes(build()))
    return audit_payload(saved)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay-read-only", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--analyze", type=Path)
    args = parser.parse_args(argv)
    require(sum(bool(value) for value in (args.verify, args.replay_read_only,
                                          args.analyze is not None)) <= 1,
            "choose at most one operation")
    if args.verify:
        print(canonical_bytes(verify_witness(read_witness(args.witness))).decode())
    elif args.replay_read_only:
        print(canonical_bytes(replay_saved(read_witness(args.witness))).decode())
    elif args.analyze is not None:
        raw = sys.stdin.buffer.read() if str(args.analyze) == "-" else args.analyze.read_bytes()
        print(canonical_bytes(analyze_input_bytes(raw)).decode())
    else:
        print(canonical_bytes(audit_payload(build())).decode())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
