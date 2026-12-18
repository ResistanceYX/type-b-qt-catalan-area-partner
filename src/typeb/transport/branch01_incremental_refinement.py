"""Branch 01, round 083: incremental observations and multi-prefix refinement."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from typeb.transport import branch01_certificate_composition as composition

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-incremental-refinement.json"
INPUT_SCHEMA = "typeb.branch01.incremental-refinement-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.incremental-refinement.result.v1"
AUDIT_SCHEMA = "typeb.branch01.incremental-refinement.audit.v1"
CLAIM_IDS = ["B01-T206", "B01-T207"]
PREVIOUS_WITNESS_SHA256 = "e70ceb579bc1617c995046729e2ffe855a9d898589d4fcf48314dc297b15a715"
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2))
TAIL_LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2))


def require(condition, message="invalid input"):
    if not condition:
        raise ValueError(message)


def canonical_bytes(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def exact_text(value):
    return "infinity" if value == math.inf else str(value)


def upper_value(certificate):
    return composition.certificate_upper(certificate)


def parse_tail(tail):
    require(type(tail) is dict and type(tail.get("kind")) is str, "tail")
    kind = tail["kind"]
    if kind == "constant":
        require(set(tail) == {"kind"}, "constant tail fields")
        return {"kind": kind}
    require(kind == "geometric", "tail kind")
    require(set(tail) == {"kind", "lower_limit", "upper_limit", "ratio"},
            "geometric tail fields")
    lower = composition.exact_rational(tail["lower_limit"], "tail lower limit")
    upper = composition.exact_rational(tail["upper_limit"], "tail upper limit")
    ratio = composition.exact_rational(tail["ratio"], "tail ratio")
    require(lower >= 0 and upper >= 0 and lower <= upper, "tail limit interval")
    require(Fraction(0) <= ratio < 1, "tail ratio must be in [0,1)")
    return {"kind": kind, "lower_limit": str(lower),
            "upper_limit": str(upper), "ratio": str(ratio)}


def normalize_stream(query):
    fields = {"schema", "universe", "initial_certificates", "increments", "level", "tail"}
    require(type(query) is dict and set(query) == fields, "query fields")
    require(query["schema"] == INPUT_SCHEMA, "input schema")
    require(type(query["initial_certificates"]) is list and query["initial_certificates"],
            "initial certificates")
    require(type(query["increments"]) is list, "increments")
    tail = parse_tail(query["tail"])

    def stage_query(certificates):
        return {"schema": composition.INPUT_SCHEMA, "universe": query["universe"],
                "certificates": certificates, "level": query["level"]}

    cumulative = list(query["initial_certificates"])
    first = composition.normalize_query(stage_query(cumulative))
    stage_inputs = [first]
    normalized_increments = []
    seen = {certificate["id"] for certificate in first["certificates"]}
    for increment in query["increments"]:
        require(type(increment) is list, "increment must be a list")
        new_ids = []
        for certificate in increment:
            require(type(certificate) is dict and type(certificate.get("id")) is str,
                    "increment certificate")
            new_ids.append(certificate["id"])
        require(len(set(new_ids)) == len(new_ids), "duplicate identifiers inside increment")
        require(not (set(new_ids) & seen), "certificate identifiers must be globally unique")
        cumulative.extend(increment)
        normalized = composition.normalize_query(stage_query(cumulative))
        by_id = {certificate["id"]: certificate for certificate in normalized["certificates"]}
        normalized_increments.append([by_id[identifier] for identifier in sorted(new_ids)])
        seen.update(new_ids)
        stage_inputs.append(normalized)
    normalized = {
        "schema": INPUT_SCHEMA,
        "universe": first["universe"],
        "initial_certificates": first["certificates"],
        "increments": normalized_increments,
        "level": first["level"],
        "tail": tail,
    }
    return normalized, stage_inputs


def summarize_stage(stage, result):
    comp = result["composition"]
    bounds = comp["raw_merged_bounds"]
    return {
        "stage": stage,
        "new_certificate_ids": [],
        "cumulative_certificate_ids": result["provenance"]["certificate_ids"],
        "cumulative_certificate_count": len(result["provenance"]["certificate_ids"]),
        "source_union": result["provenance"]["source_union"],
        "status": result["status"],
        "contradiction_kind": (result["contradiction"]["kind"]
                               if result["contradiction"] is not None else None),
        "common_extensions": comp["common_extensions"],
        "lower": bounds["lower"], "upper": bounds["upper"],
        "absolute_level": result["decision"]["absolute_level"],
        "exact_sequence": result["decision"]["exact_sequence"],
    }


def interval_answers(lower, upper, level):
    return composition.interval_answers(lower, upper, level)


def geometric_bounds(last_lower, last_upper, lower_limit, upper_limit, ratio, step):
    factor = ratio ** step
    lower = lower_limit - (lower_limit - last_lower) * factor
    upper = upper_limit + (last_upper - upper_limit) * factor
    return lower, upper


def first_attainment(stages, key, target):
    for row in stages:
        value = upper_value(row) if key == "upper" else Fraction(row[key])
        if value == target:
            return row["stage"]
    return None


def build_limit(normalized, stages):
    last = stages[-1]
    tail = normalized["tail"]
    last_lower = Fraction(last["lower"])
    last_upper = upper_value({"upper": last["upper"]})
    if tail["kind"] == "constant":
        lower, upper = last_lower, last_upper
        lower_stage = first_attainment(stages, "lower", lower)
        upper_stage = first_attainment(stages, "upper", upper)
        ratio = None
    else:
        require(last_upper != math.inf,
                "geometric tail requires a finite last observed upper bound")
        lower = Fraction(tail["lower_limit"])
        upper = Fraction(tail["upper_limit"])
        ratio = Fraction(tail["ratio"])
        require(last_lower <= lower <= upper <= last_upper,
                "geometric limits must refine the last observed interval")
        lower_stage = first_attainment(stages, "lower", lower)
        upper_stage = first_attainment(stages, "upper", upper)
        if ratio == 0:
            if lower_stage is None:
                lower_stage = last["stage"] + 1
            if upper_stage is None:
                upper_stage = last["stage"] + 1
    if tail["kind"] == "constant":
        require(lower_stage is not None and upper_stage is not None)
    return {
        "model_exists": True,
        "semantics": "all joint certificate models satisfying every finite prefix",
        "tail_kind": tail["kind"],
        "ratio": exact_text(ratio) if ratio is not None else None,
        "common_extensions": last["common_extensions"],
        "lower": exact_text(lower), "upper": exact_text(upper),
        "lower_attained_at_finite_stage": lower_stage is not None,
        "upper_attained_at_finite_stage": upper_stage is not None,
        "lower_attainment_stage": lower_stage,
        "upper_attainment_stage": upper_stage,
        "fixed_actual_extrema_inferred": False,
    }


def first_geometric_step(last, normalized, predicate):
    tail = normalized["tail"]
    require(tail["kind"] == "geometric", "geometric tail required")
    ratio = Fraction(tail["ratio"])
    last_lower = Fraction(last["lower"])
    last_upper = upper_value({"upper": last["upper"]})
    lower_limit = Fraction(tail["lower_limit"])
    upper_limit = Fraction(tail["upper_limit"])

    def holds(step):
        lower, upper = geometric_bounds(last_lower, last_upper, lower_limit,
                                        upper_limit, ratio, step)
        return predicate(lower, upper)

    if holds(0):
        return 0
    if ratio == 0:
        return 1 if holds(1) else None
    low, high = 0, 1
    while not holds(high):
        low = high
        high *= 2
    while low + 1 < high:
        middle = (low + high) // 2
        if holds(middle):
            high = middle
        else:
            low = middle
    return high


def first_stage(stages, normalized, limit, answer_kind):
    last = stages[-1]
    if answer_kind == "member":
        key, definite = "absolute_level", "member"
        predicate = lambda lower, upper: upper <= Fraction(normalized["level"])
        limit_allows = upper_value(limit) < Fraction(normalized["level"]) or (
            upper_value(limit) == Fraction(normalized["level"]) and
            limit["upper_attainment_stage"] is not None)
    elif answer_kind == "nonmember":
        key, definite = "absolute_level", "nonmember"
        predicate = lambda lower, upper: lower > Fraction(normalized["level"])
        limit_allows = Fraction(limit["lower"]) > Fraction(normalized["level"])
    elif answer_kind == "yes":
        key, definite = "exact_sequence", "yes"
        predicate = lambda lower, upper: upper == 0
        limit_allows = (upper_value(limit) == 0 and
                        limit["upper_attainment_stage"] is not None)
    elif answer_kind == "no":
        key, definite = "exact_sequence", "no"
        predicate = lambda lower, upper: lower > 0
        limit_allows = Fraction(limit["lower"]) > 0
    else:
        raise AssertionError(answer_kind)
    for row in stages:
        if row[key] == definite:
            return row["stage"]
    if normalized["tail"]["kind"] == "constant" or not limit_allows:
        return None
    step = first_geometric_step(last, normalized, predicate)
    require(step is not None, "resolution promised by the limit must occur")
    return last["stage"] + step


def limit_witnesses(limit, level, kind):
    lower = Fraction(limit["lower"])
    upper = upper_value({"upper": limit["upper"]})
    answer, exact = interval_answers(lower, upper, level)
    extension = limit["common_extensions"][0]
    if kind == "absolute_level":
        if answer != "undetermined":
            return None
        positive = composition.positive_witness(upper, level)
        return {"member": {"extension": extension, "threshold": str(lower)},
                "nonmember": {"extension": extension, "threshold": exact_text(positive)}}
    if exact != "undetermined":
        return None
    positive = composition.positive_witness(upper)
    return {"zero": {"extension": extension, "threshold": "0"},
            "positive": {"extension": extension, "threshold": exact_text(positive)}}


def consistent_evolution(normalized, stages, limit, kind):
    level = Fraction(normalized["level"])
    lower = Fraction(limit["lower"])
    upper = upper_value({"upper": limit["upper"]})
    level_answer, exact_answer = interval_answers(lower, upper, level)
    limit_answer = level_answer if kind == "absolute_level" else exact_answer
    if kind == "absolute_level":
        first_positive = first_stage(stages, normalized, limit, "member")
        first_negative = first_stage(stages, normalized, limit, "nonmember")
        positive_name, negative_name = "member", "nonmember"
        first_positive_key, first_negative_key = "first_member_stage", "first_nonmember_stage"
    else:
        first_positive = first_stage(stages, normalized, limit, "yes")
        first_negative = first_stage(stages, normalized, limit, "no")
        positive_name, negative_name = "yes", "no"
        first_positive_key, first_negative_key = "first_yes_stage", "first_no_stage"
    require(first_positive is None or first_negative is None)
    finite_answer = (positive_name if first_positive is not None else
                     negative_name if first_negative is not None else "undetermined")
    observed_answer = stages[-1][kind]
    discrepancy = finite_answer != limit_answer
    if discrepancy:
        require(finite_answer == "undetermined")
        require((kind == "absolute_level" and limit_answer == "member") or
                (kind == "exact_sequence" and limit_answer == "yes"))
        discrepancy_kind = ("nonattained_upper_limit_at_level"
                            if kind == "absolute_level" else
                            "nonattained_zero_upper_limit")
    else:
        discrepancy_kind = "none"
    result = {
        "stage_answers": [row[kind] for row in stages],
        "observed_answer": observed_answer,
        "eventual_finite_answer": finite_answer,
        "limit_answer": limit_answer,
        first_positive_key: first_positive,
        first_negative_key: first_negative,
        "first_definite_stage": min(value for value in (first_positive, first_negative)
                                    if value is not None) if finite_answer != "undetermined" else None,
        "persistent_undetermined": finite_answer == "undetermined",
        "finite_limit_discrepancy": discrepancy,
        "discrepancy_kind": discrepancy_kind,
        "limit_undetermined_witnesses": limit_witnesses(limit, level, kind),
        "definite_answers_never_reverse_under_consistent_refinement": True,
    }
    return result


def contradictory_evolution(stages, kind):
    return {
        "stage_answers": [row[kind] for row in stages],
        "observed_answer": stages[-1][kind],
        "eventual_finite_answer": "not_applicable",
        "limit_answer": "not_applicable",
        ("first_member_stage" if kind == "absolute_level" else "first_yes_stage"): None,
        ("first_nonmember_stage" if kind == "absolute_level" else "first_no_stage"): None,
        "first_definite_stage": None,
        "persistent_undetermined": False,
        "finite_limit_discrepancy": False,
        "discrepancy_kind": "not_applicable",
        "limit_undetermined_witnesses": None,
        "definite_answers_never_reverse_under_consistent_refinement": True,
    }


def analyze_target(query):
    normalized, stage_inputs = normalize_stream(query)
    stages = []
    # Replace the temporary new-ID field below with the actual increment IDs.
    for index, stage_input in enumerate(stage_inputs):
        raw = composition.analyze_target(stage_input)
        row = summarize_stage(index, raw)
        ids = (normalized["initial_certificates"] if index == 0
               else normalized["increments"][index - 1])
        row["new_certificate_ids"] = [certificate["id"] for certificate in ids]
        stages.append(row)
    contradiction_stages = [row["stage"] for row in stages if row["status"] == "contradictory"]
    first_contradiction = min(contradiction_stages) if contradiction_stages else None
    if first_contradiction is None:
        limit = build_limit(normalized, stages)
        absolute = consistent_evolution(normalized, stages, limit, "absolute_level")
        exact = consistent_evolution(normalized, stages, limit, "exact_sequence")
        status = "consistent"
    else:
        limit = {
            "model_exists": False,
            "semantics": "all joint certificate models satisfying every finite prefix",
            "tail_kind": normalized["tail"]["kind"],
            "ratio": normalized["tail"].get("ratio"),
            "common_extensions": None, "lower": None, "upper": None,
            "lower_attained_at_finite_stage": None,
            "upper_attained_at_finite_stage": None,
            "lower_attainment_stage": None, "upper_attainment_stage": None,
            "fixed_actual_extrema_inferred": False,
            "reason": "contradictory_finite_prefix",
        }
        absolute = contradictory_evolution(stages, "absolute_level")
        exact = contradictory_evolution(stages, "exact_sequence")
        status = "contradictory"
    return {
        "schema": OUTPUT_SCHEMA, "input": normalized, "status": status,
        "observed_stage_count": len(stages), "stages": stages,
        "first_contradiction_stage": first_contradiction,
        "contradiction_is_absorbing": True,
        "limit": limit,
        "evolution": {"absolute_level": absolute, "exact_sequence": exact},
        "construction_reads_saved_target": False,
        "ordinary_analysis_reads_repository_files": False,
        "solver_used": False,
        "arbitrary_infinite_stream_algorithm_claimed": False,
        "fixed_actual_threshold_answer_claimed": False,
    }


def analyze_input_bytes(raw):
    return analyze_target(composition.parse_json(raw))


def make_stream(indices, level=Fraction(0), tail=None):
    pool = composition.certificate_pool()
    return {
        "schema": INPUT_SCHEMA, "universe": ["r0", "r1", "r2"],
        "initial_certificates": [dict(pool[indices[0]])],
        "increments": [[dict(pool[index])] for index in indices[1:]],
        "level": str(level),
        "tail": {"kind": "constant"} if tail is None else tail,
    }


def geometric_query(lower_limit, upper_limit, ratio, level):
    return {
        "schema": INPUT_SCHEMA, "universe": ["r0", "r1"],
        "initial_certificates": [{
            "id": "base", "compatible": ["r0", "r1"], "lower": "0", "upper": "2",
            "sources": ["audit:base"],
        }],
        "increments": [[{
            "id": "narrow", "compatible": ["r0"], "lower": "0", "upper": "2",
            "sources": ["audit:narrow"],
        }]],
        "level": str(level),
        "tail": {"kind": "geometric", "lower_limit": str(lower_limit),
                 "upper_limit": str(upper_limit), "ratio": str(ratio)},
    }


def finite_prefix_stream_census():
    rows = []
    counts = {
        "history_count": 0, "query_count": 0, "stage_result_count": 0,
        "consistent_query_count": 0, "contradictory_query_count": 0,
        "monotonic_bound_check_count": 0, "common_extension_subset_check_count": 0,
        "consistent_definite_preservation_check_count": 0,
        "contradiction_absorption_check_count": 0,
        "constant_limit_check_count": 0, "first_decision_check_count": 0,
        "level_member": 0, "level_nonmember": 0, "level_undetermined": 0,
        "level_not_applicable": 0, "exact_yes": 0, "exact_no": 0,
        "exact_undetermined": 0, "exact_not_applicable": 0,
    }
    pool = composition.certificate_pool()
    for length in (1, 2, 3):
        for indices in itertools.permutations(range(len(pool)), length):
            counts["history_count"] += 1
            for level in LEVELS:
                result = analyze_target(make_stream(indices, level))
                counts["query_count"] += 1
                stages = result["stages"]
                counts["stage_result_count"] += len(stages)
                for before, after in zip(stages, stages[1:]):
                    require(Fraction(before["lower"]) <= Fraction(after["lower"]))
                    require(upper_value(before) >= upper_value(after))
                    counts["monotonic_bound_check_count"] += 2
                    require(set(after["common_extensions"]) <= set(before["common_extensions"]))
                    counts["common_extension_subset_check_count"] += 1
                    for key, definite in (("absolute_level", {"member", "nonmember"}),
                                          ("exact_sequence", {"yes", "no"})):
                        if before[key] in definite and after["status"] == "consistent":
                            require(after[key] == before[key])
                            counts["consistent_definite_preservation_check_count"] += 1
                        if before["status"] == "contradictory":
                            require(after["status"] == "contradictory" and
                                    after[key] == "not_applicable")
                if result["first_contradiction_stage"] is not None:
                    counts["contradictory_query_count"] += 1
                    stage = result["first_contradiction_stage"]
                    require(all(row["status"] == "contradictory" for row in stages[stage:]))
                    counts["contradiction_absorption_check_count"] += len(stages) - stage
                else:
                    counts["consistent_query_count"] += 1
                    last = stages[-1]
                    require(result["limit"]["lower"] == last["lower"] and
                            result["limit"]["upper"] == last["upper"])
                    counts["constant_limit_check_count"] += 1
                    for kind, prefix in (("absolute_level", "level"),
                                         ("exact_sequence", "exact")):
                        evolution = result["evolution"][kind]
                        require(evolution["eventual_finite_answer"] == last[kind])
                        require(evolution["limit_answer"] == last[kind])
                        counts[prefix + "_" + last[kind]] += 1
                        for answer, key in (("member", "first_member_stage"),
                                            ("nonmember", "first_nonmember_stage"),
                                            ("yes", "first_yes_stage"),
                                            ("no", "first_no_stage")):
                            if key not in evolution:
                                continue
                            expected = next((row["stage"] for row in stages
                                             if row[kind] == answer), None)
                            require(evolution[key] == expected)
                            counts["first_decision_check_count"] += 1
                rows.append({
                    "indices": list(indices), "level": str(level),
                    "status": result["status"],
                    "first_contradiction_stage": result["first_contradiction_stage"],
                    "stage_bounds": [[row["lower"], row["upper"]] for row in stages],
                    "stage_common_extension_counts": [len(row["common_extensions"]) for row in stages],
                    "level_evolution": result["evolution"]["absolute_level"]["stage_answers"],
                    "exact_evolution": result["evolution"]["exact_sequence"]["stage_answers"],
                    "level_limit": result["evolution"]["absolute_level"]["limit_answer"],
                    "exact_limit": result["evolution"]["exact_sequence"]["limit_answer"],
                })
    return {
        "name": "finite_prefix_stream_census", "family_sizes": [1, 2, 3],
        "levels": [str(level) for level in LEVELS], "tail_kind": "constant",
        "counts": counts, "rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
        "finite_audit_replaces_general_proof": False,
        "main_analysis_enumerates_future_stages": False,
        "violation_count": 0,
    }


def audit_first_stage(stages, tail, key, answer, level):
    for row in stages:
        if row[key] == answer:
            return row["stage"]
    if tail["kind"] == "constant":
        return None
    last = stages[-1]
    last_lower = Fraction(last["lower"])
    last_upper = Fraction(last["upper"])
    lower_limit = Fraction(tail["lower_limit"])
    upper_limit = Fraction(tail["upper_limit"])
    ratio = Fraction(tail["ratio"])
    for step in range(1, 129):
        lower, upper = geometric_bounds(last_lower, last_upper, lower_limit,
                                        upper_limit, ratio, step)
        if key == "absolute_level":
            current = ("member" if upper <= level else
                       "nonmember" if lower > level else "undetermined")
        elif key == "exact_sequence":
            current = "yes" if upper == 0 else "no" if lower > 0 else "undetermined"
        else:
            raise AssertionError(key)
        if current == answer:
            return last["stage"] + step
    return None


def geometric_tail_census():
    values = [Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2)]
    ratios = [Fraction(0), Fraction(1, 2), Fraction(2, 3)]
    rows = []
    counts = {
        "query_count": 0, "tail_formula_step_count": 0,
        "tail_bound_check_count": 0, "tail_monotonicity_check_count": 0,
        "attainment_check_count": 0, "limit_answer_check_count": 0,
        "finite_answer_check_count": 0, "discrepancy_check_count": 0,
        "finite_limit_discrepancy_count": 0,
        "nonattained_member_discrepancy_count": 0,
        "nonattained_zero_discrepancy_count": 0,
        "level_member": 0, "level_nonmember": 0, "level_undetermined": 0,
        "exact_yes": 0, "exact_no": 0, "exact_undetermined": 0,
    }
    for lower_limit in values:
        for upper_limit in values:
            if lower_limit > upper_limit:
                continue
            for ratio in ratios:
                for level in TAIL_LEVELS:
                    query = geometric_query(lower_limit, upper_limit, ratio, level)
                    result = analyze_target(query)
                    require(result["status"] == "consistent")
                    counts["query_count"] += 1
                    stages = result["stages"]
                    tail = query["tail"]
                    last = stages[-1]
                    last_lower, last_upper = Fraction(last["lower"]), Fraction(last["upper"])
                    previous = (last_lower, last_upper)
                    for step in range(17):
                        lower, upper = geometric_bounds(last_lower, last_upper, lower_limit,
                                                        upper_limit, ratio, step)
                        require(last_lower <= lower <= lower_limit)
                        require(upper_limit <= upper <= last_upper)
                        require(lower <= upper)
                        counts["tail_bound_check_count"] += 4
                        if step:
                            require(previous[0] <= lower and previous[1] >= upper)
                            counts["tail_monotonicity_check_count"] += 2
                        previous = (lower, upper)
                        counts["tail_formula_step_count"] += 1
                    limit = result["limit"]
                    require(limit["lower"] == str(lower_limit) and
                            limit["upper"] == str(upper_limit))
                    for key, target in (("lower", lower_limit), ("upper", upper_limit)):
                        expected = first_attainment(stages, key, target)
                        if expected is None and ratio == 0:
                            expected = last["stage"] + 1
                        require(limit[key + "_attainment_stage"] == expected)
                        counts["attainment_check_count"] += 1
                    absolute = result["evolution"]["absolute_level"]
                    exact = result["evolution"]["exact_sequence"]
                    expected_level, expected_exact = interval_answers(lower_limit, upper_limit, level)
                    require(absolute["limit_answer"] == expected_level)
                    require(exact["limit_answer"] == expected_exact)
                    counts["limit_answer_check_count"] += 2
                    counts["level_" + expected_level] += 1
                    counts["exact_" + expected_exact] += 1
                    # Independently iterate both query semantics over the geometric tail.
                    for kind, evolution, pairs in (
                            ("absolute_level", absolute,
                             (("member", "first_member_stage"),
                              ("nonmember", "first_nonmember_stage"))),
                            ("exact_sequence", exact,
                             (("yes", "first_yes_stage"), ("no", "first_no_stage")))):
                        for answer, key in pairs:
                            actual = audit_first_stage(stages, tail, kind, answer, level)
                            if actual is None and evolution[key] is not None:
                                raise AssertionError((tail, level, answer, evolution[key]))
                            if actual is not None:
                                require(evolution[key] == actual)
                            counts["finite_answer_check_count"] += 1
                    for evolution, kind in ((absolute, "absolute_level"), (exact, "exact_sequence")):
                        discrepancy = evolution["finite_limit_discrepancy"]
                        expected_discrepancy = (
                            evolution["eventual_finite_answer"] != evolution["limit_answer"])
                        require(discrepancy == expected_discrepancy)
                        if discrepancy:
                            require(evolution["persistent_undetermined"])
                            counts["finite_limit_discrepancy_count"] += 1
                            if kind == "absolute_level":
                                require(expected_level == "member" and
                                        lower_limit <= level == upper_limit and
                                        limit["upper_attainment_stage"] is None)
                                counts["nonattained_member_discrepancy_count"] += 1
                            else:
                                require(expected_exact == "yes" and upper_limit == 0 and
                                        limit["upper_attainment_stage"] is None)
                                counts["nonattained_zero_discrepancy_count"] += 1
                        counts["discrepancy_check_count"] += 1
                    rows.append({
                        "lower_limit": str(lower_limit), "upper_limit": str(upper_limit),
                        "ratio": str(ratio), "level": str(level),
                        "level_finite": absolute["eventual_finite_answer"],
                        "level_limit": expected_level,
                        "exact_finite": exact["eventual_finite_answer"],
                        "exact_limit": expected_exact,
                        "first_member_stage": absolute["first_member_stage"],
                        "first_nonmember_stage": absolute["first_nonmember_stage"],
                        "first_yes_stage": exact["first_yes_stage"],
                        "first_no_stage": exact["first_no_stage"],
                        "upper_attainment_stage": limit["upper_attainment_stage"],
                        "level_discrepancy": absolute["finite_limit_discrepancy"],
                        "exact_discrepancy": exact["finite_limit_discrepancy"],
                    })
    return {
        "name": "geometric_tail_census",
        "levels": [str(level) for level in TAIL_LEVELS],
        "ratios": [str(ratio) for ratio in ratios],
        "observed_tail_steps_per_query": 17,
        "counts": counts, "rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
        "finite_iteration_proves_general_limit": False,
        "violation_count": 0,
    }


def external_examples():
    specifications = [
        ("constant_member", make_stream((0, 2), Fraction(0))),
        ("constant_nonmember", make_stream((0, 4), Fraction(0))),
        ("constant_persistent_undetermined", make_stream((0,), Fraction(1, 2))),
        ("nonattained_limit_member", geometric_query(0, 1, Fraction(1, 2), 1)),
        ("attained_limit_member", geometric_query(0, 1, 0, 1)),
        ("strict_crossing_before_limit", geometric_query(0, Fraction(1, 2), Fraction(1, 2), 1)),
        ("limit_nonmember", geometric_query(Fraction(3, 2), 2, Fraction(1, 2), 1)),
        ("nonattained_limit_zero", geometric_query(0, 0, Fraction(1, 2), 0)),
        ("contradiction_absorbing", make_stream((0, 3, 4), Fraction(1))),
    ]
    rows = []
    for name, query in specifications:
        result = analyze_target(query)
        level = result["evolution"]["absolute_level"]
        exact = result["evolution"]["exact_sequence"]
        if name == "constant_member":
            require(level["eventual_finite_answer"] == "member" and
                    level["first_member_stage"] == 1)
        elif name == "constant_nonmember":
            require(level["eventual_finite_answer"] == "nonmember" and
                    level["first_nonmember_stage"] == 1)
        elif name == "nonattained_limit_member":
            require(level["finite_limit_discrepancy"] and level["limit_answer"] == "member")
        elif name == "attained_limit_member":
            require(not level["finite_limit_discrepancy"] and
                    level["first_member_stage"] == 2)
        elif name == "strict_crossing_before_limit":
            require(level["first_member_stage"] == 3)
        elif name == "limit_nonmember":
            require(level["first_nonmember_stage"] == 3 and exact["first_no_stage"] == 2)
        elif name == "nonattained_limit_zero":
            require(exact["finite_limit_discrepancy"] and exact["limit_answer"] == "yes")
        elif name == "contradiction_absorbing":
            require(result["first_contradiction_stage"] == 1 and
                    result["stages"][-1]["status"] == "contradictory")
        rows.append({
            "name": name, "query": query, "status": result["status"],
            "first_contradiction_stage": result["first_contradiction_stage"],
            "limit": result["limit"], "evolution": result["evolution"],
        })
    shuffled = geometric_query(0, 1, Fraction(1, 2), 1)
    shuffled["universe"].reverse()
    shuffled["initial_certificates"][0]["compatible"].reverse()
    shuffled["initial_certificates"][0]["sources"].reverse()
    canonical = analyze_target(geometric_query(0, 1, Fraction(1, 2), 1))
    require(canonical_bytes(analyze_target(shuffled)) == canonical_bytes(canonical))
    empty = make_stream((0,), Fraction(1, 2))
    empty["increments"] = [[], []]
    empty_result = analyze_target(empty)
    require([row["new_certificate_ids"] for row in empty_result["stages"]] ==
            [[composition.certificate_pool()[0]["id"]], [], []])
    return {
        "rows": rows, "row_count": len(rows),
        "universe_and_certificate_list_permutation_invariant": True,
        "increment_order_is_semantic_and_not_permuted": True,
        "empty_increments_preserve_state": True,
        "rows_sha256": sha256(canonical_bytes(rows)),
    }


def invalid_input_audit():
    valid = geometric_query(0, 1, Fraction(1, 2), 1)
    invalid = [
        dict(valid, schema="wrong"), dict(valid, extra=0),
        dict(valid, universe=[]), dict(valid, initial_certificates=[]),
        dict(valid, increments={}), dict(valid, increments=[{}]),
        dict(valid, level="-1"), dict(valid, tail={"kind": "unknown"}),
        dict(valid, tail={"kind": "constant", "extra": 0}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "0", "upper_limit": "1"}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "0", "upper_limit": "1", "ratio": "1"}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "0", "upper_limit": "1", "ratio": "-1/2"}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "2", "upper_limit": "1", "ratio": "1/2"}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "0", "upper_limit": "3", "ratio": "1/2"}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "3", "upper_limit": "3", "ratio": "1/2"}),
    ]
    duplicate = geometric_query(0, 1, Fraction(1, 2), 1)
    duplicate["increments"] = [[duplicate["initial_certificates"][0]]]
    invalid.append(duplicate)
    infinite_upper = make_stream((4,), Fraction(1))
    infinite_upper["tail"] = {"kind": "geometric", "lower_limit": "1/2",
                              "upper_limit": "2", "ratio": "1/2"}
    invalid.append(infinite_upper)
    rows = []
    for index, query in enumerate(invalid):
        try:
            analyze_target(query)
        except ValueError:
            rows.append({"index": index, "kind": "structured", "rejected": True})
        else:
            raise AssertionError(("accepted invalid structured input", index))
    raw = canonical_bytes(valid)
    malformed = [
        raw.replace(b'"level":"1"', b'"level":"1","level":"1"'),
        raw.replace(b'"lower":"0"', b'"lower":"0","lower":"0"'),
        raw.replace(b'"level":"1"', b'"level":1.0'),
        b"\xff", b'{"schema":NaN}', b"[]",
    ]
    for value in malformed:
        for endpoint in (analyze_input_bytes,):
            try:
                endpoint(value)
            except ValueError:
                rows.append({"index": len(rows), "kind": "bytes", "rejected": True})
            else:
                raise AssertionError("accepted invalid byte input")
    return {"invalid_input_count": len(rows), "rows": rows,
            "all_rejected": True, "violation_count": 0}


def general_laws():
    return {
        "B01-T206": {
            "consistent_finite_prefixes_imply_infinite_limit_model_on_finite_universe": True,
            "definite_answers_absorbing_under_consistent_refinement": True,
            "contradiction_absorbing": True,
            "eventual_nonmember_iff_limit_lower_strictly_above_level": True,
            "eventual_member_iff_upper_strictly_below_or_attained_at_level": True,
            "persistent_undetermined_iff_limit_undetermined_or_nonattained_limit_member": True,
            "exact_zero_nonattainment_analogue_proved": True,
            "fixed_actual_function_semantics_inferred": False,
        },
        "B01-T207": {
            "strict_incremental_schema": True,
            "constant_and_geometric_tails_exact": True,
            "geometric_resolution_stage_exact_integer_search": True,
            "independent_pointwise_stream_construction": True,
            "arbitrary_infinite_tail_algorithm_claimed": False,
            "finite_audit_replaces_general_proof": False,
            "integrated_round080_gateway": False,
        },
    }


def build_audit():
    finite = finite_prefix_stream_census()
    geometric = geometric_tail_census()
    examples = external_examples()
    invalid = invalid_input_audit()
    result = {
        "schema": AUDIT_SCHEMA, "round": 83, "direct_previous_round": 82,
        "title": "增量观测与多前缀细化", "status": "PASS",
        "claims": CLAIM_IDS, "general_laws": general_laws(),
        "finite_prefix_stream_census": finite,
        "geometric_tail_census": geometric,
        "external_examples": examples, "invalid_input_audit": invalid,
        "construction": {
            "reads_saved_round083_target": False, "solver_used": False,
            "ordinary_analysis_reads_repository_files": False,
            "main_analysis_enumerates_arbitrary_infinite_tail": False,
            "finite_enumeration_audit_separately_named": True,
            "geometric_resolution_uses_exact_integer_search": True,
            "independent_iteration_is_not_main_algorithm": True,
        },
        "boundaries": {
            "round066_formal_objects_created": False,
            "previous_witnesses_modified": False,
            "persistent_undetermined_called_limit_undetermined": False,
            "nonattained_limit_member_called_finite_member": False,
            "contradiction_called_undetermined_or_no": False,
            "fixed_actual_extrema_inferred": False,
            "arbitrary_infinite_stream_algorithm_claimed": False,
            "round080_gateway_modified": False,
            "round082_composition_module_modified": False,
            "finite_audit_replaces_general_proof": False,
            "next_round_authorized": False,
            "remote_upload_performed": False, "package_created": False,
        },
        "previous_round": {
            "round": 82, "witness_sha256": PREVIOUS_WITNESS_SHA256,
            "seal_status_at_round083_start": "FINAL_READONLY_SEAL_OK",
        },
        "violation_count": finite["violation_count"] + geometric["violation_count"] + invalid["violation_count"],
    }
    require(result["violation_count"] == 0)
    return result


def audit_payload(audit):
    finite = audit["finite_prefix_stream_census"]
    geometric = audit["geometric_tail_census"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA, "round": 83, "claims": CLAIM_IDS,
        "status": audit["status"],
        "history_count": finite["counts"]["history_count"],
        "finite_query_count": finite["counts"]["query_count"],
        "stage_result_count": finite["counts"]["stage_result_count"],
        "geometric_query_count": geometric["counts"]["query_count"],
        "tail_formula_step_count": geometric["counts"]["tail_formula_step_count"],
        "finite_limit_discrepancy_count": geometric["counts"]["finite_limit_discrepancy_count"],
        "nonattained_member_discrepancy_count": geometric["counts"]["nonattained_member_discrepancy_count"],
        "nonattained_zero_discrepancy_count": geometric["counts"]["nonattained_zero_discrepancy_count"],
        "invalid_input_count": audit["invalid_input_audit"]["invalid_input_count"],
        "finite_rows_sha256": finite["rows_sha256"],
        "geometric_rows_sha256": geometric["rows_sha256"],
        "violation_count": audit["violation_count"],
        "construction_reads_saved_target": False, "solver_used": False,
        "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
        "witness": str(WITNESS.relative_to(ROOT)),
        "witness_bytes": len(raw), "witness_sha256": sha256(raw),
    }


def write_witness(audit=None):
    if audit is None:
        audit = build_audit()
    require(audit["status"] == "PASS" and audit["violation_count"] == 0)
    with WITNESS.open("xb") as stream:
        stream.write(canonical_bytes(audit))


def read_witness(path=None):
    path = WITNESS if path is None else Path(path)
    raw = path.read_bytes()
    saved = composition.parse_json(raw)
    require(type(saved) is dict and saved.get("schema") == AUDIT_SCHEMA)
    require(canonical_bytes(saved) == raw, "witness must be canonical")
    return saved


def verify_witness(saved):
    require(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 83)
    require(saved["claims"] == CLAIM_IDS and saved["status"] == "PASS")
    fresh = build_audit()
    require(canonical_bytes(saved) == canonical_bytes(fresh), "frozen witness mismatch")
    return audit_payload(fresh)


def replay_saved(saved):
    require(canonical_bytes(saved) == canonical_bytes(build_audit()))
    return audit_payload(saved)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay-read-only", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--analyze", type=Path)
    args = parser.parse_args(argv)
    require(sum(bool(value) for value in (args.write_witness, args.verify,
                args.replay_read_only, args.analyze is not None)) <= 1,
            "choose at most one operation")
    if args.write_witness:
        write_witness()
        print(canonical_bytes({"status": "WROTE_ONCE",
                               "witness": str(WITNESS.relative_to(ROOT)),
                               "witness_bytes": WITNESS.stat().st_size,
                               "witness_sha256": sha256(WITNESS.read_bytes())}).decode())
    elif args.verify:
        print(canonical_bytes(verify_witness(read_witness(args.witness))).decode())
    elif args.replay_read_only:
        print(canonical_bytes(replay_saved(read_witness(args.witness))).decode())
    elif args.analyze is not None:
        raw = sys.stdin.buffer.read() if str(args.analyze) == "-" else args.analyze.read_bytes()
        print(canonical_bytes(analyze_input_bytes(raw)).decode())
    else:
        print(canonical_bytes(audit_payload(build_audit())).decode())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
