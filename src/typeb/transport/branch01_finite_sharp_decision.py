"""Branch 01, round 081: sharp three-valued decisions on finite additive cylinders."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-finite-sharp-decision.json"
INPUT_SCHEMA = "typeb.branch01.finite-additive-cylinder-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.finite-additive-cylinder-decision.result.v1"
AUDIT_SCHEMA = "typeb.branch01.finite-sharp-decision.audit.v1"
CLAIM_IDS = ["B01-T202", "B01-T203"]
PREVIOUS_WITNESS_SHA256 = "4cab8bb23410e6fbd5446eeb0f6b2ab472a2d85e186bc325ad42343e407ca113"
FAMILIES = ("zero", "unit", "dyadic", "mixed")
LEVELS = (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(2))
MAX_COORDINATES = 4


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


def normalize_query(query):
    fields = {"schema", "weights", "fixed", "level", "outer_bounds"}
    require(type(query) is dict and set(query) == fields, "query fields")
    require(query["schema"] == INPUT_SCHEMA, "input schema")
    require(type(query["weights"]) is list, "weights must be an array")
    weights = []
    for raw in query["weights"]:
        value = exact_rational(raw, "weight")
        require(value >= 0, "weights must be nonnegative")
        weights.append(str(value))
    n = len(weights)
    require(type(query["fixed"]) is dict, "fixed must be an object")
    fixed = {}
    for key, bit in query["fixed"].items():
        require(type(key) is str and key.isdigit() and (key == "0" or not key.startswith("0")),
                "fixed coordinate key")
        coordinate = int(key)
        require(0 <= coordinate < n, "fixed coordinate out of range")
        require(type(bit) is int and bit in (0, 1), "fixed bit")
        fixed[key] = bit
    level = exact_rational(query["level"], "level")
    require(level >= 0, "level must be nonnegative")
    outer = query["outer_bounds"]
    if outer is not None:
        require(type(outer) is dict and set(outer) == {"lower", "upper"}, "outer bound fields")
        lower = exact_rational(outer["lower"], "outer lower")
        require(lower >= 0, "outer lower must be nonnegative")
        if outer["upper"] == "infinity":
            upper = "infinity"
        else:
            value = exact_rational(outer["upper"], "outer upper")
            require(value >= 0, "outer upper must be nonnegative")
            upper = str(value)
        outer = {"lower": str(lower), "upper": upper}
    return {"schema": INPUT_SCHEMA, "weights": weights, "fixed": fixed,
            "level": str(level), "outer_bounds": outer}


def interval_answers(lower, upper, level):
    level_answer = ("member" if upper <= level else
                    "nonmember" if lower > level else "undetermined")
    exact_answer = "yes" if upper == 0 else "no" if lower > 0 else "undetermined"
    return level_answer, exact_answer


def comparison_view(outer, lower, upper, level, sharp_level, sharp_exact):
    if outer is None:
        return {
            "applicable": False, "bounds": None,
            "absolute_level": "not_applicable", "exact_sequence": "not_applicable",
            "bounds_are_true_extrema": None,
            "complete_for_all_level_and_zero_queries": None,
            "sharp_answer_resolves_coarse_level": None,
            "sharp_answer_resolves_coarse_exact": None,
        }
    coarse_lower = Fraction(outer["lower"])
    coarse_upper = math.inf if outer["upper"] == "infinity" else Fraction(outer["upper"])
    require(coarse_lower <= lower and upper <= coarse_upper,
            "outer bounds are not reliable for the declared cylinder")
    coarse_level, coarse_exact = interval_answers(coarse_lower, coarse_upper, level)
    require(coarse_level == "undetermined" or coarse_level == sharp_level)
    require(coarse_exact == "undetermined" or coarse_exact == sharp_exact)
    exact_extrema = coarse_lower == lower and coarse_upper == upper
    return {
        "applicable": True, "bounds": outer, "reliable": True,
        "absolute_level": coarse_level, "exact_sequence": coarse_exact,
        "bounds_are_true_extrema": exact_extrema,
        "complete_for_all_level_and_zero_queries": exact_extrema,
        "sharp_answer_resolves_coarse_level": (
            coarse_level == "undetermined" and sharp_level != "undetermined"),
        "sharp_answer_resolves_coarse_exact": (
            coarse_exact == "undetermined" and sharp_exact != "undetermined"),
        "outer_bounds_used_to_construct_sharp_answer": False,
        "definite_answer_consistency_violation_count": 0,
    }


def assemble_result(normalized, weights, lower, upper, minimum_assignment, maximum_assignment):
    level = Fraction(normalized["level"])
    level_answer, exact_answer = interval_answers(lower, upper, level)
    free_count = len(weights) - len(normalized["fixed"])
    level_witnesses = {"applicable": level_answer == "undetermined",
                       "member": None, "nonmember": None}
    if level_answer == "undetermined":
        require(lower <= level < upper)
        level_witnesses.update({
            "member": {"assignment": minimum_assignment, "threshold": str(lower)},
            "nonmember": {"assignment": maximum_assignment, "threshold": str(upper)},
        })
    exact_witnesses = {"applicable": exact_answer == "undetermined",
                       "zero": None, "positive": None}
    if exact_answer == "undetermined":
        require(lower == 0 < upper)
        exact_witnesses.update({
            "zero": {"assignment": minimum_assignment, "threshold": str(lower)},
            "positive": {"assignment": maximum_assignment, "threshold": str(upper)},
        })
    return {
        "schema": OUTPUT_SCHEMA,
        "input": normalized,
        "compatible_extensions": {
            "coordinate_count": len(weights),
            "fixed_coordinate_count": len(normalized["fixed"]),
            "free_coordinate_count": free_count,
            "extension_count": 2 ** free_count,
            "threshold_minimum": str(lower), "threshold_maximum": str(upper),
            "minimum_attained": True, "maximum_attained": True,
            "minimum_witness": {"assignment": minimum_assignment, "threshold": str(lower)},
            "maximum_witness": {"assignment": maximum_assignment, "threshold": str(upper)},
        },
        "visibility": {
            "level": str(level), "absolute_level": level_answer,
            "exact_sequence": exact_answer,
            "strongest_sound_answer": True,
            "complete_for_declared_compatible_set": True,
            "level_undetermined_witnesses": level_witnesses,
            "exact_undetermined_witnesses": exact_witnesses,
        },
        "outer_bound_comparison": comparison_view(
            normalized["outer_bounds"], lower, upper, level, level_answer, exact_answer),
        "sharp_algorithm": {
            "method": "fixed-one sum plus free-weight sum",
            "closed_form_algorithm_enumerates_extensions": False,
            "coordinate_arithmetic_steps": "O(n)",
            "exact_rational_bit_complexity_included_in_O_n": False,
        },
        "construction_reads_saved_target": False,
        "solver_used": False,
    }


def analyze_target(query):
    normalized = normalize_query(query)
    weights = [Fraction(value) for value in normalized["weights"]]
    fixed = normalized["fixed"]
    free = [index for index in range(len(weights)) if str(index) not in fixed]
    lower = sum((weights[index] for index in range(len(weights))
                 if fixed.get(str(index)) == 1), Fraction(0))
    upper = lower + sum((weights[index] for index in free), Fraction(0))
    minimum_assignment = [fixed.get(str(index), 0) for index in range(len(weights))]
    maximum_assignment = [fixed.get(str(index), 1) for index in range(len(weights))]
    return assemble_result(normalized, weights, lower, upper,
                           minimum_assignment, maximum_assignment)


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def property_answer(compatible, true_set):
    compatible = tuple(compatible)
    true_set = set(true_set)
    require(compatible and len(set(compatible)) == len(compatible))
    positives = [name for name in compatible if name in true_set]
    negatives = [name for name in compatible if name not in true_set]
    if not negatives:
        answer = "yes"
    elif not positives:
        answer = "no"
    else:
        answer = "undetermined"
    return {
        "answer": answer,
        "satisfying_witness": positives[0] if positives else None,
        "falsifying_witness": negatives[0] if negatives else None,
    }


def family_weights(family, n):
    require(family in FAMILIES and type(n) is int and n >= 0)
    if family == "zero":
        return [Fraction(0) for _ in range(n)]
    if family == "unit":
        return [Fraction(1) for _ in range(n)]
    if family == "dyadic":
        return [Fraction(1, 2 ** (index + 1)) for index in range(n)]
    pattern = (Fraction(0), Fraction(1, 2), Fraction(2), Fraction(1, 3))
    return [pattern[index % len(pattern)] for index in range(n)]


def fixed_from_code(code, n):
    require(type(code) is int and type(n) is int and 0 <= code < 3 ** n)
    fixed = {}
    states = []
    remainder = code
    for _ in range(n):
        states.append(remainder % 3)
        remainder //= 3
    for index, state in enumerate(states):
        if state:
            fixed[str(index)] = state - 1
    return fixed


def make_query(family, n, code, level=Fraction(0), outer_bounds=None):
    return {
        "schema": INPUT_SCHEMA,
        "weights": [str(value) for value in family_weights(family, n)],
        "fixed": fixed_from_code(code, n),
        "level": str(level), "outer_bounds": outer_bounds,
    }


def assignment_thresholds(weights, fixed):
    free = [index for index in range(len(weights)) if str(index) not in fixed]
    rows = []
    for mask in range(2 ** len(free)):
        assignment = [fixed.get(str(index), 0) for index in range(len(weights))]
        for position, index in enumerate(free):
            assignment[index] = (mask >> position) & 1
        threshold = sum((weights[index] * assignment[index]
                         for index in range(len(weights))), Fraction(0))
        rows.append((assignment, threshold))
    return rows


def finite_cylinder_census():
    keys = (
        "observation_count", "brute_force_extension_visit_count",
        "extremum_identity_check_count", "extremum_witness_check_count",
        "level_query_count", "exact_zero_query_count", "complete_answer_check_count",
        "level_member", "level_nonmember", "level_undetermined",
        "exact_visibility_yes", "exact_visibility_no", "exact_visibility_undetermined",
        "level_undetermined_witness_pair_count", "exact_undetermined_witness_pair_count",
        "one_step_refinement_count", "refinement_endpoint_check_count",
        "refinement_preservation_check_count",
    )
    totals = dict.fromkeys(keys, 0)
    all_rows = []
    per_families = []
    for family in FAMILIES:
        counts = dict.fromkeys(keys, 0)
        family_rows = []
        for n in range(MAX_COORDINATES + 1):
            weights = family_weights(family, n)
            for code in range(3 ** n):
                base = make_query(family, n, code)
                result = analyze_target(base)
                fixed = result["input"]["fixed"]
                compatible = assignment_thresholds(weights, fixed)
                values = [value for _, value in compatible]
                lower, upper = min(values), max(values)
                extrema = result["compatible_extensions"]
                require(Fraction(extrema["threshold_minimum"]) == lower)
                require(Fraction(extrema["threshold_maximum"]) == upper)
                require(extrema["extension_count"] == len(compatible))
                counts["extremum_identity_check_count"] += 3
                for witness, target in ((extrema["minimum_witness"], lower),
                                        (extrema["maximum_witness"], upper)):
                    assignment = witness["assignment"]
                    require(len(assignment) == n)
                    require(all(fixed.get(str(index), bit) == bit
                                for index, bit in enumerate(assignment)))
                    actual = sum((weights[index] * assignment[index]
                                  for index in range(n)), Fraction(0))
                    require(actual == target == Fraction(witness["threshold"]))
                    counts["extremum_witness_check_count"] += 1
                level_answers = {}
                for level in LEVELS:
                    query = dict(base, level=str(level))
                    current = analyze_target(query)
                    answer = current["visibility"]["absolute_level"]
                    expected = ("member" if all(value <= level for value in values) else
                                "nonmember" if all(value > level for value in values)
                                else "undetermined")
                    require(answer == expected)
                    level_answers[str(level)] = answer
                    counts["level_query_count"] += 1
                    counts["complete_answer_check_count"] += 1
                    counts["level_" + answer] += 1
                    witnesses = current["visibility"]["level_undetermined_witnesses"]
                    if answer == "undetermined":
                        require(witnesses["applicable"])
                        require(Fraction(witnesses["member"]["threshold"]) <= level)
                        require(Fraction(witnesses["nonmember"]["threshold"]) > level)
                        counts["level_undetermined_witness_pair_count"] += 1
                    else:
                        require(not witnesses["applicable"])
                exact = result["visibility"]["exact_sequence"]
                expected_exact = ("yes" if all(value == 0 for value in values) else
                                  "no" if all(value > 0 for value in values) else "undetermined")
                require(exact == expected_exact)
                counts["exact_zero_query_count"] += 1
                counts["complete_answer_check_count"] += 1
                counts["exact_visibility_" + exact] += 1
                exact_witnesses = result["visibility"]["exact_undetermined_witnesses"]
                if exact == "undetermined":
                    require(Fraction(exact_witnesses["zero"]["threshold"]) == 0)
                    require(Fraction(exact_witnesses["positive"]["threshold"]) > 0)
                    counts["exact_undetermined_witness_pair_count"] += 1
                counts["observation_count"] += 1
                counts["brute_force_extension_visit_count"] += len(compatible)
                row = {
                    "family": family, "coordinate_count": n, "fixed_code": code,
                    "fixed": fixed, "compatible_extension_count": len(compatible),
                    "threshold_minimum": str(lower), "threshold_maximum": str(upper),
                    "minimum_assignment": extrema["minimum_witness"]["assignment"],
                    "maximum_assignment": extrema["maximum_witness"]["assignment"],
                    "level_answers": level_answers, "exact_zero_answer": exact,
                }
                family_rows.append(row)
                all_rows.append(row)
                for coordinate in range(n):
                    if str(coordinate) in fixed:
                        continue
                    for bit in (0, 1):
                        refined_fixed = dict(fixed)
                        refined_fixed[str(coordinate)] = bit
                        refined_base = dict(base, fixed=refined_fixed)
                        refined = analyze_target(refined_base)
                        refined_extrema = refined["compatible_extensions"]
                        new_lower = Fraction(refined_extrema["threshold_minimum"])
                        new_upper = Fraction(refined_extrema["threshold_maximum"])
                        require(lower <= new_lower <= new_upper <= upper)
                        if bit:
                            require(new_lower == lower + weights[coordinate] and new_upper == upper)
                        else:
                            require(new_lower == lower and new_upper == upper - weights[coordinate])
                        counts["refinement_endpoint_check_count"] += 4
                        for level in LEVELS:
                            old_answer = level_answers[str(level)]
                            new_answer = analyze_target(dict(refined_base, level=str(level))
                                                        )["visibility"]["absolute_level"]
                            require(old_answer == "undetermined" or new_answer == old_answer)
                            counts["refinement_preservation_check_count"] += 1
                        new_exact = refined["visibility"]["exact_sequence"]
                        require(exact == "undetermined" or new_exact == exact)
                        counts["refinement_preservation_check_count"] += 1
                        counts["one_step_refinement_count"] += 1
        per_families.append({
            "family": family, "counts": counts,
            "rows_sha256": sha256(canonical_bytes(family_rows)),
        })
        for key in keys:
            totals[key] += counts[key]
    require(totals["observation_count"] == 4 * sum(3 ** n for n in range(5)))
    require(totals["brute_force_extension_visit_count"] == 4 * sum(4 ** n for n in range(5)))
    require(totals["one_step_refinement_count"] ==
            4 * sum(2 * n * 3 ** (n - 1) for n in range(1, 5)))
    require(totals["refinement_preservation_check_count"] ==
            6 * totals["one_step_refinement_count"])
    totals.update({
        "name": "separately_named_finite_additive_cylinder_enumeration_audit",
        "family_count": len(FAMILIES), "coordinate_counts": list(range(5)),
        "levels": [str(value) for value in LEVELS],
        "per_families": per_families,
        "all_rows_sha256": sha256(canonical_bytes(all_rows)),
        "main_algorithm_enumerates_extensions": False,
        "finite_audit_replaces_general_proof": False,
        "violation_count": 0,
    })
    return totals


def finite_property_census():
    universe = ("r0", "r1", "r2")
    subsets = [tuple(universe[index] for index in range(3) if mask & (1 << index))
               for mask in range(8)]
    observations = subsets[1:]
    rows = []
    counts = {"yes": 0, "no": 0, "undetermined": 0}
    witness_checks = 0
    answers = {}
    for compatible in observations:
        for true_set in subsets:
            result = property_answer(compatible, true_set)
            answer = result["answer"]
            counts[answer] += 1
            satisfying = set(compatible) & set(true_set)
            falsifying = set(compatible) - set(true_set)
            expected = "yes" if not falsifying else "no" if not satisfying else "undetermined"
            require(answer == expected)
            if result["satisfying_witness"] is not None:
                require(result["satisfying_witness"] in satisfying)
                witness_checks += 1
            if result["falsifying_witness"] is not None:
                require(result["falsifying_witness"] in falsifying)
                witness_checks += 1
            if answer == "undetermined":
                require(result["satisfying_witness"] is not None)
                require(result["falsifying_witness"] is not None)
            answers[(compatible, true_set)] = answer
            rows.append({"compatible": list(compatible), "property_true": list(true_set),
                         **result})
    refinement_checks = 0
    for fine in observations:
        for coarse in observations:
            if not set(fine) <= set(coarse):
                continue
            for true_set in subsets:
                old = answers[(coarse, true_set)]
                new = answers[(fine, true_set)]
                require(old == "undetermined" or new == old)
                refinement_checks += 1
    require(len(rows) == 56 and refinement_checks == 152)
    return {
        "name": "separately_named_arbitrary_finite_property_audit",
        "extension_universe": list(universe), "observation_count": 7,
        "property_count_per_observation": 8, "query_count": 56,
        "yes_count": counts["yes"], "no_count": counts["no"],
        "undetermined_count": counts["undetermined"],
        "witness_check_count": witness_checks,
        "refinement_preservation_check_count": refinement_checks,
        "rows": rows, "finite_audit_replaces_general_proof": False,
        "violation_count": 0,
    }


def external_examples():
    fixed_half = {"0": 1, "1": 0}
    cases = [
        ("loose_bounds_member_resolved", ["1/2", "1/3"], fixed_half, "1/2",
         {"lower": "0", "upper": "1"}),
        ("loose_bounds_nonmember_resolved", ["1/2", "1/3"], fixed_half, "1/3",
         {"lower": "0", "upper": "1"}),
        ("exact_bounds_mixed_level", ["1/2", "1/3"], {"0": 1}, "1/2",
         {"lower": "1/2", "upper": "5/6"}),
        ("loose_bounds_zero_resolved", ["0", "0"], {}, "0",
         {"lower": "0", "upper": "1"}),
        ("exact_bounds_zero_and_positive", ["0", "1"], {}, "0",
         {"lower": "0", "upper": "1"}),
        ("nonsharp_bounds_still_answer_one_query", ["2"], {"0": 1}, "1",
         {"lower": "3/2", "upper": "3"}),
    ]
    rows = []
    for name, weights, fixed, level, outer in cases:
        query = {"schema": INPUT_SCHEMA, "weights": weights, "fixed": fixed,
                 "level": level, "outer_bounds": outer}
        result = analyze_target(query)
        rows.append({"name": name, "query": query, "result": result})
    by_name = {row["name"]: row["result"] for row in rows}
    for name in ("loose_bounds_member_resolved", "loose_bounds_nonmember_resolved",
                 "loose_bounds_zero_resolved"):
        comparison = by_name[name]["outer_bound_comparison"]
        require(comparison["sharp_answer_resolves_coarse_level"])
        require(comparison["sharp_answer_resolves_coarse_exact"])
        require(not comparison["bounds_are_true_extrema"])
    exact = by_name["exact_bounds_mixed_level"]["outer_bound_comparison"]
    require(exact["bounds_are_true_extrema"] and exact["complete_for_all_level_and_zero_queries"])
    require(by_name["exact_bounds_mixed_level"]["visibility"]["absolute_level"] == "undetermined")
    require(by_name["exact_bounds_zero_and_positive"]["visibility"]["exact_sequence"] ==
            "undetermined")
    nonsharp = by_name["nonsharp_bounds_still_answer_one_query"]
    require(nonsharp["visibility"]["absolute_level"] == "nonmember")
    require(nonsharp["outer_bound_comparison"]["absolute_level"] == "nonmember")
    require(not nonsharp["outer_bound_comparison"]["bounds_are_true_extrema"])
    return rows


def invalid_input_audit():
    valid = {"schema": INPUT_SCHEMA, "weights": ["1/2", "1/3"],
             "fixed": {"0": 1}, "level": "1/2",
             "outer_bounds": {"lower": "0", "upper": "1"}}
    cases = []

    def add_object(name, query):
        cases.append((name, canonical_bytes(query)))

    add_object("unknown_outer_field", dict(valid, extra=0))
    add_object("wrong_schema", dict(valid, schema="wrong"))
    add_object("negative_weight", dict(valid, weights=["-1", "1/3"]))
    add_object("boolean_weight", dict(valid, weights=[True, "1/3"]))
    add_object("negative_level", dict(valid, level="-1"))
    add_object("out_of_range_fixed_coordinate", dict(valid, fixed={"2": 1}))
    add_object("noncanonical_fixed_coordinate", dict(valid, fixed={"00": 1}))
    add_object("boolean_fixed_bit", dict(valid, fixed={"0": True}))
    add_object("unreliable_lower_bound", dict(
        valid, outer_bounds={"lower": "3/4", "upper": "1"}))
    add_object("unreliable_upper_bound", dict(
        valid, outer_bounds={"lower": "0", "upper": "1/4"}))
    add_object("unknown_outer_bound_field", dict(
        valid, outer_bounds={"lower": "0", "upper": "1", "extra": 0}))
    raw = canonical_bytes(valid)
    cases.extend([
        ("duplicate_outer_key", raw.replace(b'"level":"1/2"', b'"level":"1/2","level":"1/2"')),
        ("duplicate_nested_key", raw.replace(b'"lower":"0"', b'"lower":"0","lower":"0"')),
        ("nested_float", raw.replace(b'"1/2"', b'0.5', 1)),
        ("nonfinite_constant", b'{"schema":NaN}'),
        ("invalid_utf8", b"\xff"),
    ])
    rows = []
    for name, raw_case in cases:
        try:
            analyze_input_bytes(raw_case)
        except (ValueError, AssertionError):
            rows.append({"name": name, "rejected": True})
        else:
            raise AssertionError("invalid round-081 input accepted: " + name)
    return {"invalid_input_count": len(rows), "rows": rows, "violation_count": 0}


def general_laws():
    return {
        "B01-T202": {
            "finite_compatible_set": "nonempty finite E with an extended nonnegative threshold tau",
            "true_extrema": "m=min_{R in E}tau(R), M=max_{R in E}tau(R), both attained",
            "level_rule": "member iff M<=L; nonmember iff m>L; undetermined iff m<=L<M",
            "zero_rule": "yes iff M=0; no iff m>0; undetermined iff 0=m<M",
            "undetermined_has_two_opposite_threshold_witnesses": True,
            "arbitrary_property": "yes if E is contained in P; no if E misses P; undetermined otherwise",
            "refinement": "definite answers persist whenever the compatible set shrinks to a nonempty subset",
            "sound_but_incomplete_bounds": "valid ell,u may be strictly looser than m,M and lose a definite answer",
            "all_query_completeness_iff_true_extrema": True,
            "arbitrary_infinite_input_algorithm_claimed": False,
        },
        "B01-T203": {
            "model": "tau(x)=sum_i a_i x_i on a finite binary cylinder",
            "free_coordinates": "indices not fixed by the observation",
            "minimum": "sum of weights at fixed-one coordinates",
            "maximum": "minimum plus sum of weights at all free coordinates",
            "minimum_witness": "all free coordinates are zero",
            "maximum_witness": "all free coordinates are one",
            "fix_free_to_one": "m increases by a_i and M stays fixed",
            "fix_free_to_zero": "m stays fixed and M decreases by a_i",
            "coordinate_arithmetic_complexity": "O(n), without enumerating 2^free extensions",
            "exact_rational_bit_complexity_separate": True,
            "external_bounds_role": "soundness comparison only; never the source of sharp extrema",
            "native_input_schema": INPUT_SCHEMA, "native_output_schema": OUTPUT_SCHEMA,
            "arbitrary_finite_property_external_query_claimed": False,
            "arbitrary_nonadditive_or_infinite_model_classified": False,
        },
    }


def build_audit():
    census = finite_cylinder_census()
    properties = finite_property_census()
    examples = external_examples()
    invalid = invalid_input_audit()
    result = {
        "schema": AUDIT_SCHEMA, "round": 81, "direct_previous_round": 80,
        "title": "有限兼容扩展的锐利三值判定", "status": "PASS",
        "claims": CLAIM_IDS, "general_laws": general_laws(),
        "finite_additive_cylinder_census": census,
        "arbitrary_finite_property_census": properties,
        "outer_bound_examples": examples,
        "invalid_input_audit": invalid,
        "construction": {
            "reads_saved_round081_target": False, "solver_used": False,
            "ordinary_analysis_reads_repository_files": False,
            "sharp_answers_use_outer_bounds": False,
            "finite_enumeration_audit_separately_named": True,
            "independent_enumeration_is_not_main_complexity_claim": True,
        },
        "boundaries": {
            "round066_formal_objects_created": False,
            "previous_witnesses_modified": False,
            "arbitrary_infinite_observation_algorithm_claimed": False,
            "arbitrary_nonadditive_model_classified": False,
            "external_bounds_called_sharp_without_extremum_equality": False,
            "finite_audit_replaces_general_proof": False,
            "next_round_authorized": False,
            "remote_upload_performed": False, "package_created": False,
        },
        "previous_round": {
            "round": 80, "witness_sha256": PREVIOUS_WITNESS_SHA256,
            "seal_status_at_round081_start": "FINAL_READONLY_SEAL_OK",
        },
        "violation_count": (census["violation_count"] + properties["violation_count"] +
                            invalid["violation_count"]),
    }
    require(result["violation_count"] == 0)
    return result


def audit_payload(audit):
    census = audit["finite_additive_cylinder_census"]
    properties = audit["arbitrary_finite_property_census"]
    invalid = audit["invalid_input_audit"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA, "round": 81, "claims": CLAIM_IDS,
        "status": audit["status"],
        "observation_count": census["observation_count"],
        "brute_force_extension_visit_count": census["brute_force_extension_visit_count"],
        "level_query_count": census["level_query_count"],
        "exact_zero_query_count": census["exact_zero_query_count"],
        "complete_answer_check_count": census["complete_answer_check_count"],
        "one_step_refinement_count": census["one_step_refinement_count"],
        "refinement_preservation_check_count": census["refinement_preservation_check_count"],
        "arbitrary_property_query_count": properties["query_count"],
        "arbitrary_property_refinement_checks": properties["refinement_preservation_check_count"],
        "invalid_input_count": invalid["invalid_input_count"],
        "all_rows_sha256": census["all_rows_sha256"],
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
    saved = parse_json(raw)
    require(type(saved) is dict and saved.get("schema") == AUDIT_SCHEMA)
    require(canonical_bytes(saved) == raw, "witness must be canonical")
    return saved


def verify_witness(saved):
    require(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 81)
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
