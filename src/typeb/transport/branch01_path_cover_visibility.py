"""Branch 01, round 079: non-marker path covers and mixed composition."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-path-cover-visibility.json"
INPUT_SCHEMA = "typeb.branch01.path-cover-prefix-view.v1"
OUTPUT_SCHEMA = "typeb.branch01.path-cover-prefix-view.result.v1"
AUDIT_SCHEMA = "typeb.branch01.path-cover-visibility.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T198", "B01-T199"]
PREVIOUS_WITNESS_SHA256 = "65387189390cd08e6346a4fd262a593f8dd9bd58920eb18e5febf6d83cc98aae"
SHARED_FAMILIES = ("zero", "geometric_half", "geometric_quarter")
INCREMENT_FAMILIES = ("unit", "linear", "summable_half", "mixed", "exponential_4")
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2))
MAX_PREFIX = 4
MIXED_MAX_PREFIX = 4
COVER_COUNTS = (1, 3, 8, 21, 55)


def require(condition, message="invalid input"):
    if not condition:
        raise ValueError(message)


def no_duplicate_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def canonical_bytes(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")


def path_label(path):
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def exact_rational(value, field):
    require(type(value) is int or type(value) is str, field)
    try:
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(field) from exc
    return answer


def normalize_view(view):
    fields = {"schema", "shared_prefix", "increment_prefix", "a_prefix", "b_prefix", "level"}
    require(type(view) is dict and set(view) == fields, "view fields")
    require(view["schema"] == INPUT_SCHEMA, "input schema")
    names = ("shared_prefix", "increment_prefix", "a_prefix", "b_prefix")
    require(all(type(view[name]) is list for name in names), "prefix arrays")
    length = len(view["shared_prefix"])
    require(all(len(view[name]) == length for name in names), "prefix length mismatch")
    shared = []
    increments = []
    for raw in view["shared_prefix"]:
        value = exact_rational(raw, "shared weight")
        require(value >= 0, "shared weights must be nonnegative")
        shared.append(str(value))
    for raw in view["increment_prefix"]:
        value = exact_rational(raw, "increment weight")
        require(value >= 0, "increment weights must be nonnegative")
        increments.append(str(value))
    a_bits = view["a_prefix"]
    b_bits = view["b_prefix"]
    require(all(type(bit) is int and bit in (0, 1) for bit in a_bits + b_bits), "cover bits")
    for index in range(length):
        require(a_bits[index] or b_bits[index], "internal edge is uncovered")
        if index + 1 < length:
            require(b_bits[index] or a_bits[index + 1], "internal boundary is uncovered")
    level = exact_rational(view["level"], "level")
    require(level >= 0, "level must be nonnegative")
    return {
        "schema": INPUT_SCHEMA,
        "shared_prefix": shared,
        "increment_prefix": increments,
        "a_prefix": list(a_bits),
        "b_prefix": list(b_bits),
        "level": str(level),
    }


def local_gap(shared: Fraction, increment: Fraction, a_bit: int, b_bit: int):
    require(type(shared) is Fraction and type(increment) is Fraction)
    require(shared >= 0 and increment >= 0)
    require(type(a_bit) is int and type(b_bit) is int)
    require(a_bit in (0, 1) and b_bit in (0, 1) and (a_bit or b_bit))
    if not b_bit:
        return Fraction(0)
    if a_bit:
        return shared + increment
    return increment


def common_cutoff(length: int, threshold: Fraction) -> int:
    require(type(length) is int and length >= 0)
    require(type(threshold) is Fraction and threshold >= 0)
    return length + math.ceil(length * threshold)


def path_certificate(prefix_cost: Fraction, cutoff: int):
    require(type(prefix_cost) is Fraction and prefix_cost >= 0)
    require(type(cutoff) is int and cutoff >= 0)
    time = 2 ** cutoff
    q = Fraction(1, time)
    base_offset = prefix_cost + cutoff + q
    ray_offset = cutoff + 1 + q
    gap = base_offset + time * q - ray_offset
    require(gap == prefix_cost)
    return {
        "time_exponent": cutoff,
        "time": str(time),
        "prefix_cost": str(prefix_cost),
        "base_cost_offset": str(base_offset),
        "direction_cost": str(q),
        "optimal_ray_offset": str(ray_offset),
        "gap": str(gap),
        "exact_optimal": gap == 0,
        "time_relative_ratio": str(prefix_cost / time),
        "value_relative_upper_bound": str(prefix_cost / ray_offset),
        "common_time": True,
        "common_cutoff": True,
    }


def analyze_target(view):
    normalized = normalize_view(view)
    shared = [Fraction(value) for value in normalized["shared_prefix"]]
    increments = [Fraction(value) for value in normalized["increment_prefix"]]
    a_bits = normalized["a_prefix"]
    b_bits = normalized["b_prefix"]
    length = len(shared)
    gaps = [local_gap(shared[index], increments[index], a_bits[index], b_bits[index])
            for index in range(length)]
    total = sum(gaps, Fraction(0))
    cutoff = common_cutoff(length, total)
    certificate = path_certificate(total, cutoff)
    if length:
        require(Fraction(certificate["time_relative_ratio"]) <= Fraction(1, length))
        require(Fraction(certificate["value_relative_upper_bound"]) <= Fraction(1, length))
    level = Fraction(normalized["level"])
    level_answer = "nonmember" if total > level else "undetermined"
    exact_answer = "no" if total > 0 else "undetermined"
    return {
        "schema": OUTPUT_SCHEMA,
        "input": normalized,
        "local_gaps": [str(gap) for gap in gaps],
        "prefix": {
            "length": length,
            "shared_prefix_sum": str(sum(shared, Fraction(0))),
            "increment_prefix_sum": str(sum(increments, Fraction(0))),
            "threshold_lower": str(total),
            "threshold_upper": "infinity",
            "threshold_upper_is_extended": True,
            "full_shared_sum_numeric": False,
            "full_shared_summability": "external_promise",
            "finite_threshold_certified": False,
            "infinite_threshold_certified": False,
            "tail_information_available": False,
            "baseline_extension_threshold": str(total),
            "positive_future_gap_can_force_infinite_threshold": True,
        },
        "path_certificate": certificate,
        "visibility": {
            "level": str(level),
            "absolute_level": level_answer,
            "exact_sequence": exact_answer,
            "member_certificate_from_prefix_only": False,
            "yes_certificate_from_prefix_only": False,
            "strict_nonmember_eventually_detectable": True,
            "positive_threshold_eventually_detectable": True,
            "finite_member_eventually_decidable": False,
            "zero_threshold_eventually_decidable_from_prefix_only": False,
            "baseline_extension_preserves_prefix_cost": True,
            "future_blocks_can_add_arbitrary_cost": True,
        },
        "construction_reads_saved_target": False,
        "solver_used": False,
    }


def analyze_input_bytes(raw):
    try:
        view = json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicate_pairs)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid JSON input") from exc
    return analyze_target(view)


def branch_cover(sequence):
    require(all(type(bit) is int and bit in (0, 1) for bit in sequence))
    previous = 0
    a_bits = []
    b_bits = []
    for bit in sequence:
        b_bits.append(bit)
        a_bits.append(0 if previous == 1 and bit == 1 else 1)
        previous = bit
    return a_bits, b_bits


def binary_branch_view(shared_prefix, increment_prefix, sequence, level=Fraction(0)):
    require(len(shared_prefix) == len(increment_prefix) == len(sequence))
    a_bits, b_bits = branch_cover(sequence)
    return {
        "schema": INPUT_SCHEMA,
        "shared_prefix": [str(value) for value in shared_prefix],
        "increment_prefix": [str(value) for value in increment_prefix],
        "a_prefix": a_bits,
        "b_prefix": b_bits,
        "level": str(level),
    }


def mixed_composition_certificate(component_costs, cutoff: int, baseline_sum: Fraction):
    costs = list(component_costs)
    require(costs and all(type(cost) is Fraction and cost >= 0 for cost in costs))
    require(type(cutoff) is int and cutoff >= 0)
    require(type(baseline_sum) is Fraction and baseline_sum >= 0)
    count = len(costs)
    total = sum(costs, Fraction(0))
    time = 2 ** cutoff
    q = Fraction(1, time)
    base_offset = total + count * (cutoff + q)
    direction = count * q
    ray_offset = count * (cutoff + 1 + q)
    base_cost = baseline_sum + base_offset
    optimal_ray = baseline_sum + ray_offset
    gap = base_cost + time * direction - optimal_ray
    require(gap == total)
    return {
        "component_count": count,
        "baseline_sum": str(baseline_sum),
        "time_exponent": cutoff,
        "time": str(time),
        "prefix_cost": str(total),
        "base_cost_offset": str(base_offset),
        "base_cost": str(base_cost),
        "direction_cost": str(direction),
        "optimal_ray_offset": str(ray_offset),
        "optimal_ray": str(optimal_ray),
        "gap": str(gap),
        "exact_optimal": gap == 0,
        "time_relative_ratio": str(total / time),
        "value_relative_ratio": str(total / optimal_ray),
        "common_time": True,
        "common_cutoff": True,
    }


def family_weight(family: str, index: int) -> Fraction:
    require(type(index) is int and index >= 1)
    if family == "zero":
        return Fraction(0)
    if family == "geometric_half":
        return Fraction(1, 2 ** index)
    if family == "geometric_quarter":
        return Fraction(1, 4 ** index)
    if family == "unit":
        return Fraction(1)
    if family == "linear":
        return Fraction(index)
    if family == "summable_half":
        return Fraction(1, 2 ** index)
    if family == "mixed":
        return Fraction(1) if index % 2 else Fraction(1, 2 ** (index // 2))
    if family == "exponential_4":
        return Fraction(4 ** index)
    raise ValueError(family)


def family_partial_formula(family: str, length: int) -> Fraction:
    require(type(length) is int and length >= 0)
    if family == "zero":
        return Fraction(0)
    if family in ("geometric_half", "summable_half"):
        return 1 - Fraction(1, 2 ** length)
    if family == "geometric_quarter":
        return Fraction(4 ** length - 1, 3 * 4 ** length)
    if family == "unit":
        return Fraction(length)
    if family == "linear":
        return Fraction(length * (length + 1), 2)
    if family == "mixed":
        return Fraction((length + 1) // 2) + 1 - Fraction(1, 2 ** (length // 2))
    if family == "exponential_4":
        return Fraction(4) * (4 ** length - 1) / 3
    raise ValueError(family)


def cover_from_code(code: int, length: int):
    require(type(code) is int and type(length) is int)
    require(0 <= code < 3 ** length and length >= 0)
    states = []
    remainder = code
    for _ in range(length):
        states.append(remainder % 3)
        remainder //= 3
    a_bits = []
    b_bits = []
    for state in states:
        a_bit, b_bit = ((1, 0), (0, 1), (1, 1))[state]
        a_bits.append(a_bit)
        b_bits.append(b_bit)
    for index in range(length - 1):
        if not (b_bits[index] or a_bits[index + 1]):
            return None
    return a_bits, b_bits


def make_view(shared_family, increment_family, length, code, level=Fraction(0)):
    cover = cover_from_code(code, length)
    require(cover is not None, "invalid cover code")
    a_bits, b_bits = cover
    return {
        "schema": INPUT_SCHEMA,
        "shared_prefix": [str(family_weight(shared_family, index))
                          for index in range(1, length + 1)],
        "increment_prefix": [str(family_weight(increment_family, index))
                             for index in range(1, length + 1)],
        "a_prefix": a_bits,
        "b_prefix": b_bits,
        "level": str(level),
    }


def finite_path_cover_census():
    keys = (
        "view_count", "nonempty_view_count", "weight_prefix_formula_check_count",
        "local_gap_identity_check_count", "path_gap_identity_check_count",
        "relative_bound_check_count", "baseline_extension_check_count",
        "level_query_count", "level_soundness_check_count",
        "level_member", "level_nonmember", "level_undetermined",
        "exact_visibility_yes", "exact_visibility_no", "exact_visibility_undetermined",
        "exact_optimal_certificate_count",
    )
    totals = dict.fromkeys(keys, 0)
    pair_summaries = []
    all_rows = []
    observed_cover_counts = []
    for length in range(MAX_PREFIX + 1):
        observed_cover_counts.append(sum(
            cover_from_code(code, length) is not None for code in range(3 ** length)))
    require(tuple(observed_cover_counts) == COVER_COUNTS)
    for shared_family in SHARED_FAMILIES:
        for increment_family in INCREMENT_FAMILIES:
            counts = dict.fromkeys(keys, 0)
            pair_rows = []
            for length in range(MAX_PREFIX + 1):
                for code in range(3 ** length):
                    if cover_from_code(code, length) is None:
                        continue
                    view = make_view(shared_family, increment_family, length, code)
                    result = analyze_target(view)
                    certificate = result["path_certificate"]
                    gaps = [Fraction(value) for value in result["local_gaps"]]
                    total = sum(gaps, Fraction(0))
                    shared = [Fraction(value) for value in view["shared_prefix"]]
                    increments = [Fraction(value) for value in view["increment_prefix"]]
                    a_bits = view["a_prefix"]
                    b_bits = view["b_prefix"]
                    require(sum(shared, Fraction(0)) == family_partial_formula(shared_family, length))
                    require(sum(increments, Fraction(0)) == family_partial_formula(increment_family, length))
                    counts["weight_prefix_formula_check_count"] += 2
                    direct = sum((shared[index] * (a_bits[index] - 1)
                                  + (shared[index] + increments[index]) * b_bits[index]
                                  for index in range(length)), Fraction(0))
                    require(direct == total)
                    counts["local_gap_identity_check_count"] += 1
                    require(Fraction(certificate["gap"]) == total)
                    counts["path_gap_identity_check_count"] += 1
                    if length:
                        require(Fraction(certificate["time_relative_ratio"]) <= Fraction(1, length))
                        counts["relative_bound_check_count"] += 1
                        require(Fraction(certificate["value_relative_upper_bound"]) <= Fraction(1, length))
                        counts["relative_bound_check_count"] += 1
                    extended = {
                        "schema": INPUT_SCHEMA,
                        "shared_prefix": view["shared_prefix"] + [
                            str(family_weight(shared_family, index))
                            for index in range(length + 1, length + 3)],
                        "increment_prefix": view["increment_prefix"] + [
                            str(family_weight(increment_family, index))
                            for index in range(length + 1, length + 3)],
                        "a_prefix": a_bits + [1, 1],
                        "b_prefix": b_bits + [0, 0],
                        "level": "0",
                    }
                    extension_result = analyze_target(extended)
                    require(extension_result["prefix"]["threshold_lower"] == str(total))
                    counts["baseline_extension_check_count"] += 1
                    level_answers = []
                    for level in LEVELS:
                        leveled = dict(view)
                        leveled["level"] = str(level)
                        answer = analyze_target(leveled)["visibility"]["absolute_level"]
                        level_answers.append(answer)
                        counts["level_query_count"] += 1
                        counts["level_" + answer] += 1
                        require((answer == "nonmember") == (total > level))
                        require(answer != "member")
                        counts["level_soundness_check_count"] += 1
                    exact_answer = result["visibility"]["exact_sequence"]
                    counts["exact_visibility_" + exact_answer] += 1
                    require((exact_answer == "no") == (total > 0))
                    counts["exact_optimal_certificate_count"] += int(certificate["exact_optimal"])
                    counts["view_count"] += 1
                    counts["nonempty_view_count"] += int(length > 0)
                    row = {
                        "shared_family": shared_family,
                        "increment_family": increment_family,
                        "length": length,
                        "cover_code": code,
                        "a_prefix": a_bits,
                        "b_prefix": b_bits,
                        "local_gaps": result["local_gaps"],
                        "total_cost": str(total),
                        "cutoff": certificate["time_exponent"],
                        "time_relative_ratio": certificate["time_relative_ratio"],
                        "value_relative_upper_bound": certificate["value_relative_upper_bound"],
                        "level_answers": level_answers,
                        "exact_answer": exact_answer,
                    }
                    pair_rows.append(row)
                    all_rows.append(row)
            pair_summaries.append({
                "shared_family": shared_family,
                "increment_family": increment_family,
                "counts": counts,
                "rows_sha256": hashlib.sha256(canonical_bytes(pair_rows)).hexdigest(),
            })
            for key in keys:
                totals[key] += counts[key]
    require(totals["view_count"] == 1320)
    require(totals["nonempty_view_count"] == 1305)
    require(totals["level_query_count"] == 5280)
    require(totals["relative_bound_check_count"] == 2610)
    require(totals["level_member"] == 0 and totals["exact_visibility_yes"] == 0)
    totals.update({
        "family_pair_count": len(pair_summaries),
        "distinct_cover_prefix_count": sum(COVER_COUNTS),
        "cover_counts_by_length": list(COVER_COUNTS),
        "violation_count": 0,
        "per_family_pairs": pair_summaries,
        "all_rows_sha256": hashlib.sha256(canonical_bytes(all_rows)).hexdigest(),
    })
    return totals


def binary_branch_census():
    keys = ("view_count", "cover_validity_check_count", "cost_formula_check_count")
    totals = dict.fromkeys(keys, 0)
    pair_summaries = []
    all_rows = []
    for shared_family in SHARED_FAMILIES:
        for increment_family in INCREMENT_FAMILIES:
            counts = dict.fromkeys(keys, 0)
            pair_rows = []
            for length in range(MAX_PREFIX + 1):
                for sequence_code in range(2 ** length):
                    sequence = [(sequence_code >> index) & 1 for index in range(length)]
                    shared = [family_weight(shared_family, index)
                              for index in range(1, length + 1)]
                    increments = [family_weight(increment_family, index)
                                  for index in range(1, length + 1)]
                    view = binary_branch_view(shared, increments, sequence)
                    result = analyze_target(view)
                    previous = 0
                    formula = Fraction(0)
                    run_starts = []
                    for index, bit in enumerate(sequence):
                        if bit:
                            formula += increments[index] + (1 - previous) * shared[index]
                            if not previous:
                                run_starts.append(index + 1)
                        previous = bit
                    require(result["prefix"]["threshold_lower"] == str(formula))
                    counts["cost_formula_check_count"] += 1
                    a_bits, b_bits = branch_cover(sequence)
                    for index in range(length):
                        require(a_bits[index] or b_bits[index])
                        if index + 1 < length:
                            require(b_bits[index] or a_bits[index + 1])
                    counts["cover_validity_check_count"] += 1
                    counts["view_count"] += 1
                    row = {
                        "shared_family": shared_family,
                        "increment_family": increment_family,
                        "length": length,
                        "sequence_code": sequence_code,
                        "sequence": "".join(map(str, sequence)),
                        "a_prefix": a_bits,
                        "b_prefix": b_bits,
                        "run_starts": run_starts,
                        "total_cost": str(formula),
                    }
                    pair_rows.append(row)
                    all_rows.append(row)
            pair_summaries.append({
                "shared_family": shared_family,
                "increment_family": increment_family,
                "counts": counts,
                "rows_sha256": hashlib.sha256(canonical_bytes(pair_rows)).hexdigest(),
            })
            for key in keys:
                totals[key] += counts[key]
    require(totals["view_count"] == 465)
    totals.update({
        "family_pair_count": len(pair_summaries),
        "violation_count": 0,
        "per_family_pairs": pair_summaries,
        "all_rows_sha256": hashlib.sha256(canonical_bytes(all_rows)).hexdigest(),
    })
    return totals


def coupling_examples():
    shared = [Fraction(1, 2 ** index) for index in range(1, 5)]
    increments = [Fraction(0) for _ in range(4)]
    rows = []
    expected = {"0101": Fraction(5, 16), "0011": Fraction(1, 8)}
    for sequence_text in ("0101", "0011"):
        sequence = [int(character) for character in sequence_text]
        result = analyze_target(binary_branch_view(shared, increments, sequence))
        require(Fraction(result["prefix"]["threshold_lower"]) == expected[sequence_text])
        _, b_bits = branch_cover(sequence)
        run_starts = [index + 1 for index, bit in enumerate(sequence)
                      if bit and (index == 0 or not sequence[index - 1])]
        rows.append({
            "sequence": sequence_text,
            "active_count": sum(sequence),
            "b_prefix": b_bits,
            "run_starts": run_starts,
            "local_gaps": result["local_gaps"],
            "threshold": result["prefix"]["threshold_lower"],
        })
    require(rows[0]["active_count"] == rows[1]["active_count"] == 2)
    require(rows[0]["threshold"] != rows[1]["threshold"])
    return {
        "shared_weights": "C_i=2^-i",
        "increment_weights": "D_i=0",
        "same_activation_count": True,
        "costs_differ": True,
        "encoding": "y_i=s_i; x_i=0 iff s_(i-1)=s_i=1",
        "rows": rows,
    }


def mixed_composition_certificates():
    rows = []
    gap_checks = 0
    relative_checks = 0
    for length in range(1, MIXED_MAX_PREFIX + 1):
        shared = [family_weight("geometric_half", index)
                  for index in range(1, length + 1)]
        increments = [family_weight("exponential_4", index)
                      for index in range(1, length + 1)]
        sequence = [1] * length
        path_result = analyze_target(binary_branch_view(shared, increments, sequence))
        path_cost = Fraction(path_result["prefix"]["threshold_lower"])
        marker_cost = family_partial_formula("linear", length)
        total = path_cost + marker_cost
        cutoff = common_cutoff(length, total)
        certificate = mixed_composition_certificate(
            [path_cost, marker_cost], cutoff, Fraction(1))
        require(Fraction(certificate["gap"]) == total)
        gap_checks += 1
        require(Fraction(certificate["time_relative_ratio"]) <= Fraction(1, length))
        relative_checks += 1
        require(Fraction(certificate["value_relative_ratio"]) <= Fraction(1, 2 * length))
        relative_checks += 1
        rows.append({
            "length": length,
            "path_sequence": "1" * length,
            "path_cost": str(path_cost),
            "marker_cost": str(marker_cost),
            "total_cost": str(total),
            "path_baseline_sum": "1",
            "marker_baseline_sum": "0",
            "certificate": certificate,
        })
    return {
        "sample_count": len(rows),
        "gap_identity_check_count": gap_checks,
        "relative_bound_check_count": relative_checks,
        "component_types": ["non_marker_path_cover", "independent_marker_edges"],
        "common_cutoff": "k_n=n+ceiling(n*(c_path,n+c_marker,n))",
        "time_relative_bound": "1/n",
        "value_relative_bound": "1/(p*n)",
        "rows": rows,
    }


def external_examples():
    empty = {
        "schema": INPUT_SCHEMA, "shared_prefix": [], "increment_prefix": [],
        "a_prefix": [], "b_prefix": [], "level": "0",
    }
    sample = {
        "schema": INPUT_SCHEMA,
        "shared_prefix": ["1", "1/2", "1/4"],
        "increment_prefix": ["0", "1", "1/2"],
        "a_prefix": [1, 1, 0],
        "b_prefix": [0, 1, 1],
        "level": "3/2",
    }
    at_level = dict(sample)
    at_level["level"] = "2"
    zero = {
        "schema": INPUT_SCHEMA,
        "shared_prefix": ["0", "0"],
        "increment_prefix": ["0", "0"],
        "a_prefix": [1, 0],
        "b_prefix": [1, 1],
        "level": "0",
    }
    results = [analyze_target(view) for view in (empty, sample, at_level, zero)]
    certificate = results[1]["path_certificate"]
    require(results[1]["local_gaps"] == ["0", "3/2", "1/2"])
    require(results[1]["prefix"]["threshold_lower"] == "2")
    require(certificate["time_exponent"] == 9)
    require(certificate["time"] == "512")
    require(certificate["base_cost_offset"] == "5633/512")
    require(certificate["optimal_ray_offset"] == "5121/512")
    require(certificate["time_relative_ratio"] == "1/256")
    require(certificate["value_relative_upper_bound"] == "1024/5121")
    require(results[1]["visibility"]["absolute_level"] == "nonmember")
    require(results[2]["visibility"]["absolute_level"] == "undetermined")
    require(results[3]["visibility"]["exact_sequence"] == "undetermined")
    return results


def build_audit():
    census = finite_path_cover_census()
    binary = binary_branch_census()
    coupling = coupling_examples()
    mixed = mixed_composition_certificates()
    examples = external_examples()
    require(census["violation_count"] == 0)
    require(binary["violation_count"] == 0)
    require(mixed["relative_bound_check_count"] == 2 * MIXED_MAX_PREFIX)
    return {
        "schema": AUDIT_SCHEMA,
        "round": 79,
        "title": "非标记路径覆盖与混合复合",
        "status": "PASS",
        "claims": CLAIM_IDS,
        "certificate_assumptions": {
            "shared_weights_are_summable": "external_promise",
            "increment_weights_are_arbitrary_nonnegative": True,
            "path_nodes_are_shared_by_adjacent_edges": True,
            "prefixes_are_exact": True,
            "last_prefix_boundary_can_use_baseline_suffix": True,
            "finite_prefix_validates_tail_claim": False,
            "finite_prefix_determines_full_shared_sum": False,
            "independent_marker_support_argument_reused": False,
        },
        "path_cover_laws": {
            "local_gap": "h_i=0 if y_i=0; C_i+D_i if x_i=y_i=1; D_i if x_i=0,y_i=1",
            "path_cost_identity": "w(R)-C=sum_i h_i",
            "optimal_ray": "F(t)=C+G(t)",
            "common_cutoff": "k_n=n+ceiling(n*c_n)",
            "gap_at_common_time": "c_n",
            "extended_threshold": "sum_i h_i",
            "absolute_level": "c(R)<=L",
            "exact_visible_locus": "c(R)=0",
            "time_and_value_visible_locus": "all zero-direction path covers",
            "left_germ": "c<L or (c=L and infinitely many positive local-gap blocks)",
            "lower_bound_method": "finite path-prefix cylinders plus nonnegative local gaps",
        },
        "binary_branch_laws": {
            "encoding": "y_i=s_i; x_i=0 iff s_(i-1)=s_i=1",
            "continuous": True,
            "injective": True,
            "cost": "sum_i s_i*(D_i+(1-s_(i-1))*C_i)",
            "run_start_pays_shared_weight": True,
            "position_independent_marker_cost": False,
        },
        "finite_path_cover_census": census,
        "binary_branch_census": binary,
        "coupling_examples": coupling,
        "mixed_composition_certificates": mixed,
        "external_examples": examples,
        "construction": {
            "reads_saved_target": False,
            "solver_used": False,
            "common_cutoff_reads_total_prefix_cost": True,
            "finite_audit_is_separate": True,
            "full_shared_sum_fabricated": False,
        },
        "limits": [
            "Only the shared-node infinite path-cover model is classified here.",
            "Mixed composition is limited to finitely many known marker and path-cover components.",
            "No classification of arbitrary connected hypergraphs or arbitrary non-marker models is claimed.",
            "Finite prefixes do not certify membership, exact visibility, or finite versus infinite threshold.",
            "The full shared sum is an external summability promise, not a computed prefix value.",
            "Finite enumeration supplements rather than replaces the general proof.",
            "Round 080 unification and final acceptance are outside this round.",
        ],
    }


def audit_payload(audit):
    census = audit["finite_path_cover_census"]
    binary = audit["binary_branch_census"]
    mixed = audit["mixed_composition_certificates"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA,
        "round": 79,
        "claims": CLAIM_IDS,
        "status": audit["status"],
        "family_pair_count": census["family_pair_count"],
        "distinct_cover_prefix_count": census["distinct_cover_prefix_count"],
        "view_count": census["view_count"],
        "nonempty_view_count": census["nonempty_view_count"],
        "level_query_count": census["level_query_count"],
        "level_soundness_check_count": census["level_soundness_check_count"],
        "relative_bound_check_count": census["relative_bound_check_count"],
        "baseline_extension_check_count": census["baseline_extension_check_count"],
        "level_member": census["level_member"],
        "level_nonmember": census["level_nonmember"],
        "level_undetermined": census["level_undetermined"],
        "exact_visibility_yes": census["exact_visibility_yes"],
        "exact_visibility_no": census["exact_visibility_no"],
        "exact_visibility_undetermined": census["exact_visibility_undetermined"],
        "exact_optimal_certificate_count": census["exact_optimal_certificate_count"],
        "violation_count": census["violation_count"],
        "all_rows_sha256": census["all_rows_sha256"],
        "binary_branch_view_count": binary["view_count"],
        "binary_branch_rows_sha256": binary["all_rows_sha256"],
        "mixed_sample_count": mixed["sample_count"],
        "mixed_relative_bound_check_count": mixed["relative_bound_check_count"],
        "construction_reads_saved_target": False,
        "solver_used": False,
        "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
        "witness": path_label(WITNESS),
        "witness_bytes": len(raw),
        "witness_sha256": hashlib.sha256(raw).hexdigest(),
    }


def write_witness(audit=None):
    if audit is None:
        audit = build_audit()
    with WITNESS.open("xb") as stream:
        stream.write(canonical_bytes(audit))
    return WITNESS


def read_witness(path=None):
    if path is None:
        path = WITNESS
    raw = Path(path).read_bytes()
    try:
        saved = json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicate_pairs)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid witness encoding") from exc
    require(canonical_bytes(saved) == raw, "witness must be canonical")
    return saved


def verify_witness(saved):
    require(saved["schema"] == WITNESS_SCHEMA, "witness schema")
    require(saved["round"] == 79)
    require(saved["claims"] == CLAIM_IDS)
    require(saved["status"] == "PASS")
    census = saved["finite_path_cover_census"]
    require(census["view_count"] == 1320)
    require(census["nonempty_view_count"] == 1305)
    require(census["level_query_count"] == 5280)
    require(census["relative_bound_check_count"] == 2610)
    require(census["level_member"] == 0)
    require(census["violation_count"] == 0)
    require(saved["binary_branch_census"]["view_count"] == 465)
    require(saved["mixed_composition_certificates"]["relative_bound_check_count"] == 8)
    require(not saved["construction"]["reads_saved_target"])
    require(not saved["construction"]["solver_used"])
    require(not saved["construction"]["full_shared_sum_fabricated"])
    require(not saved["certificate_assumptions"]["independent_marker_support_argument_reused"])
    require(canonical_bytes(saved) == canonical_bytes(build_audit()), "witness differs from fresh audit")
    return True


def replay_saved(saved):
    verify_witness(saved)
    return saved


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay", "--replay-read-only", dest="replay", action="store_true")
    parser.add_argument("--analyze", type=Path)
    parser.add_argument("--stdin", action="store_true")
    arguments = parser.parse_args(argv)
    require(not (arguments.analyze and arguments.stdin), "choose one external input")
    require(sum(map(bool, (arguments.write_witness, arguments.verify, arguments.replay))) <= 1)
    if arguments.analyze or arguments.stdin:
        use_stdin = arguments.stdin or str(arguments.analyze) == "-"
        raw = sys.stdin.buffer.read() if use_stdin else arguments.analyze.read_bytes()
        print(canonical_bytes(analyze_input_bytes(raw)).decode("utf-8"))
        return 0
    if arguments.verify or arguments.replay:
        saved = read_witness(arguments.witness)
        if arguments.replay:
            replay_saved(saved)
        else:
            verify_witness(saved)
        print(canonical_bytes(audit_payload(saved)).decode("utf-8"))
        return 0
    audit = build_audit()
    if arguments.write_witness:
        write_witness(audit)
        report = audit_payload(audit)
        report["status"] = "WROTE_ONCE"
        print(canonical_bytes(report).decode("utf-8"))
        return 0
    print(canonical_bytes(audit_payload(audit)).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
