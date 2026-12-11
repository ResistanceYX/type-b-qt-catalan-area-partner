#!/usr/bin/env python3
"""Branch 01, Round 004: multi-H signatures and quadratic double-H fibers.

The arbitrary-order proofs are in the branch document.  This module constructs
any number of separated H-cores, inverts complete double-H subfamily fibers,
and certifies the periodic internal family and its eventual sharp rank law.
Cross-skeleton actual-key collisions are retained explicitly: a double-H
subfamily fiber is not silently called a complete unrestricted actual fiber.
No saved coefficient target or solver is used; finite censuses are evidence.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from . import branch01_fixed_gap_cores as cores
from . import branch01_gap_five_token_fibers as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-multi-h-signature-fibers.json"
VerificationError = cores.VerificationError
require = cores.require
canonical_bytes = cores.canonical_bytes
validate_order = cores.validate_order
path_record = cores.path_record
root_filter_partition = cores.root_filter_partition
path_from_partition = cores.path_from_partition
partition_from_losses = cores.partition_from_losses
ballot_words = cores.ballot_words
safe_binomial = cores.safe_binomial
base = cores.base

BRANCH = "01"
ROUND = 4
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = "eee958eed7ef3f7eaac50a209b41e2283861bed5"
PREVIOUS_ROUND_COMMIT = "098571cec1a0739779bd38f0d22941284e5ff485"
FULL_CENSUS_ORDERS = tuple(range(1, 11))
READING_CENSUS_ORDERS = tuple(range(5, 17))
FULL_INVERSE_READING_ORDERS = tuple(range(5, 15))
SHARP_RANKS = (3, 4, 5, 6, 7, 8, 9, 10, 25, 100, 1000)


def validate_even_rows(n: int, even_rows) -> tuple[int, ...]:
    validate_order(n, 2)
    rows = tuple(even_rows)
    require(list(rows) == sorted(set(rows)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in rows), rows)
    return rows


def ordinary_closure(n: int, even_rows) -> set[int]:
    rows = validate_even_rows(n, even_rows)
    return set(rows) | {row + 1 for row in rows if row + 1 < n}


def h_token(n: int, heavy: int) -> set[int]:
    validate_order(n, 2)
    require(type(heavy) is int and 0 <= heavy <= n - 2, (n, heavy))
    return {heavy} | ({heavy + 2} if heavy + 2 < n else set())


def signature_from_zero_even(n: int, zero: set[int], even_rows) -> tuple[int, ...]:
    rows = validate_even_rows(n, even_rows)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    even = {2 * row + 2 for row in rows}
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(even | odd))


def multi_h_parameters(n: int, heavy_starts, even_rows) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Separated H-cores: adjacent positive-loss runs need a zero-loss separator."""
    heavy = tuple(heavy_starts)
    rows = validate_even_rows(n, even_rows)
    require(heavy and list(heavy) == sorted(set(heavy)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in heavy), heavy)
    require(n >= 3 * len(heavy) - 1, (n, heavy, "too many H-cores"))
    require(all(right - left >= 3 for left, right in zip(heavy, heavy[1:])),
            (n, heavy, "H-cores in one loss run"))
    row_set = set(rows)
    forbidden = {row for heavy_row in heavy for row in (heavy_row, heavy_row + 1)}
    require(not row_set & forbidden, (n, heavy, rows, "core-adjacent even row"))
    for left, right in zip(heavy, heavy[1:]):
        require(any(row not in row_set for row in range(left + 2, right)),
                (n, heavy, rows, "missing zero-loss run separator"))
    return heavy, rows


def multi_h_losses(n: int, heavy_starts, even_rows) -> dict[int, int]:
    heavy, rows = multi_h_parameters(n, heavy_starts, even_rows)
    losses = {row: 1 for row in rows}
    for heavy_row in heavy:
        losses.update({heavy_row: 2, heavy_row + 1: 1})
    return losses


def multi_h_record(n: int, heavy_starts, even_rows) -> dict:
    heavy, rows = multi_h_parameters(n, heavy_starts, even_rows)
    closure = ordinary_closure(n, rows)
    tokens = [h_token(n, heavy_row) for heavy_row in heavy]
    zero = closure | set().union(*tokens)
    signature = signature_from_zero_even(n, zero, rows)
    return {"order": n, "core_count": len(heavy), "heavy_starts": list(heavy),
            "even_rows": list(rows), "ordinary_closure": sorted(closure),
            "core_tokens": [sorted(token) for token in tokens],
            "zero_rows": sorted(zero), "area": len(rows) + 3 * len(heavy),
            "even_descent_count": len(rows), "gap": 3 * len(heavy),
            "signature": list(signature)}


def multi_h_word(n: int, heavy_starts, even_rows) -> str:
    heavy, rows = multi_h_parameters(n, heavy_starts, even_rows)
    losses = multi_h_losses(n, heavy, rows)
    partition_from_losses(n, losses)
    word = base.corner_word(n, tuple(sorted(losses)))
    for heavy_row in heavy:
        word = base.replace_en_with_ne(word, heavy_row)
    return word


def multi_h_member(n: int, heavy_starts, even_rows,
                   check_inverse: bool = False) -> dict:
    heavy, rows = multi_h_parameters(n, heavy_starts, even_rows)
    expected = multi_h_record(n, heavy, rows)
    losses = multi_h_losses(n, heavy, rows)
    partition = partition_from_losses(n, losses)
    word = multi_h_word(n, heavy, rows)
    actual = path_record(word)
    decomposition = base.component_decomposition(word, True)
    require(actual["area"] == expected["area"] and
            tuple(actual["descent_positions"]) == tuple(expected["signature"]) and
            actual["area"] - decomposition["even_descent_count"] == 3 * len(heavy),
            (n, heavy, rows, word, actual, expected, decomposition))
    if check_inverse:
        require(tuple(decomposition["loss_vector"]) ==
                tuple(losses.get(row, 0) for row in range(n)) and
                root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word,
                (n, heavy, rows, word, "local edits versus generic inverse"))
    return {"order": n, "core_count": len(heavy), "heavy_starts": list(heavy),
            "even_rows": list(rows), "word": word, "area": actual["area"],
            "zero_rows": expected["zero_rows"], "signature": list(actual["descent_positions"]),
            "loss_vector": [losses.get(row, 0) for row in range(n)],
            "strict_partition": list(partition), "strict_inverse_checked": check_inverse}


def multi_h_readings(n: int, core_count: int):
    validate_order(n, 2)
    require(type(core_count) is int and core_count >= 1, core_count)
    if n < 3 * core_count - 1:
        return
    for heavy in itertools.combinations(range(n - 1), core_count):
        if any(right - left < 3 for left, right in zip(heavy, heavy[1:])):
            continue
        forbidden = {row for heavy_row in heavy for row in (heavy_row, heavy_row + 1)}
        allowed = [row for row in range(n - 1) if row not in forbidden]
        for size in range(len(allowed) + 1):
            for rows in itertools.combinations(allowed, size):
                row_set = set(rows)
                if all(any(row not in row_set for row in range(left + 2, right))
                       for left, right in zip(heavy, heavy[1:])):
                    yield heavy, rows


def multi_h_reading_from_losses(n: int, losses, core_count: int):
    beta = tuple(losses)
    require(len(beta) == n and all(type(value) is int and value >= 0 for value in beta),
            (n, beta))
    heavy = tuple(row for row, value in enumerate(beta) if value >= 2)
    require(len(heavy) == core_count and set(beta) <= {0, 1, 2} and
            all(beta[row] == 2 for row in heavy), (n, beta, core_count))
    require(all(row + 1 < n and beta[row + 1] == 1 for row in heavy), (n, beta))
    mandatory = {row + 1 for row in heavy}
    rows = tuple(row for row, value in enumerate(beta)
                 if value == 1 and row not in mandatory)
    require(n - 1 not in rows, (n, beta, "ordinary terminal run"))
    multi_h_parameters(n, heavy, rows)
    expected = multi_h_losses(n, heavy, rows)
    require(all(beta[row] == expected.get(row, 0) for row in range(n)), (n, beta, expected))
    return heavy, rows


def multi_h_reading_from_skeleton(n: int, skeleton: dict, core_count: int):
    records = skeleton["nonordinary_cores"]
    require(skeleton["actual_gap"] == 3 * core_count and
            skeleton["ordinary_terminal_tau"] == 0 and len(records) == core_count and
            all(row["losses"] == [2, 1] for row in records) and
            all(not row["terminal"] for row in records[:-1]),
            (n, core_count, skeleton))
    return multi_h_reading_from_losses(n, skeleton["loss_vector"], core_count)


def decode_multi_h(word: str, core_count: int, check_inverse: bool = False):
    n = len(word) // 2
    skeleton = cores.gap_skeleton(word)
    heavy, rows = multi_h_reading_from_skeleton(n, skeleton, core_count)
    require(multi_h_word(n, heavy, rows) == word, (word, heavy, rows))
    if check_inverse:
        partition = root_filter_partition(n, word)
        require(path_from_partition(n, partition) == word, (word, partition))
    return heavy, rows


def decode_double_h(word: str, check_inverse: bool = False):
    return decode_multi_h(word, 2, check_inverse)


def zero_rows_from_signature(n: int, signature) -> set[int]:
    signature = tuple(signature)
    require(list(signature) == sorted(set(signature)) and
            all(type(position) is int and 1 <= position <= 2 * n - 1
                for position in signature), (n, signature))
    return {row for row in range(n) if 2 * row + 1 not in signature}


def even_rows_from_signature(n: int, signature) -> tuple[int, ...]:
    signature = tuple(signature)
    rows = tuple(position // 2 - 1 for position in signature if position % 2 == 0)
    return validate_even_rows(n, rows)


def double_h_candidate_starts(n: int, even_rows, zero: set[int]) -> tuple[int, ...]:
    rows = validate_even_rows(n, even_rows)
    closure = ordinary_closure(n, rows)
    require(closure <= zero, (n, rows, sorted(closure - zero), "closure not in zero rows"))
    row_set = set(rows)
    result = []
    for heavy in range(n - 1):
        if {heavy, heavy + 1} & row_set:
            continue
        if h_token(n, heavy) <= zero:
            result.append(heavy)
    return tuple(result)


def internal_rank_bound(rank: int) -> int:
    require(type(rank) is int and rank >= 0, rank)
    return max(1, (rank - 1) * (rank - 2) // 2)


def external_rank_bound(rank: int, external_size: int) -> int:
    require(type(rank) is int and rank >= 0 and
            type(external_size) is int and 1 <= external_size <= 4,
            (rank, external_size))
    return {1: 2 * rank + 1, 2: rank + 6, 3: 9, 4: 3}[external_size]


def eventual_sharp_maximum(rank: int) -> int:
    require(type(rank) is int and rank >= 7, rank)
    return (rank - 1) * (rank - 2) // 2


def double_h_fiber_from_key(n: int, area: int, signature,
                            check_inverse: bool = False,
                            include_words: bool = True) -> dict:
    """Invert K^{-1}(area,signature) intersected with the actual double-H subfamily."""
    validate_order(n, 5)
    require(type(area) is int and area >= 6, (n, area))
    signature = tuple(signature)
    rows = even_rows_from_signature(n, signature)
    rank = len(rows)
    require(area == rank + 6, (n, area, signature, rows))
    zero = zero_rows_from_signature(n, signature)
    closure = ordinary_closure(n, rows)
    candidates = double_h_candidate_starts(n, rows, zero)
    internal = tuple(row for row in candidates if h_token(n, row) <= closure)
    external = tuple(row for row in candidates if row not in internal)
    external_rows = sorted(zero - closure)
    external_size = len(external_rows)
    require(external_size <= 4, (n, area, signature, external_rows))
    row_set = set(rows)
    internal_charges = [row - 1 for row in internal]
    require(len(internal) <= rank and all(charge in row_set for charge in internal_charges)
            and len(internal_charges) == len(set(internal_charges)),
            (n, rows, internal, internal_charges))
    require(len(external) <= 2 * external_size,
            (n, rows, external, external_rows))

    members = []
    for first, second in itertools.combinations(candidates, 2):
        try:
            multi_h_parameters(n, (first, second), rows)
        except VerificationError:
            continue
        expected = multi_h_record(n, (first, second), rows)
        if set(expected["zero_rows"]) != zero:
            continue
        if include_words:
            member = multi_h_member(n, (first, second), rows, check_inverse)
            require(member["area"] == area and tuple(member["signature"]) == signature,
                    (n, area, signature, member))
        else:
            member = expected
        members.append(member)

    class_kind = "internal" if external_size == 0 else f"external_d{external_size}"
    if external_size == 0:
        size_bound = internal_rank_bound(rank)
        if members:
            require(rank >= 3, (n, rows, candidates, members))
        if len(candidates) == rank and rank >= 3:
            require(all(h_token(n, row) <= closure for row in candidates) and
                    all(right - left == 3 for left, right in zip(candidates, candidates[1:]))
                    and candidates[-1] == n - 2,
                    (n, rows, candidates, "saturated internal charging must be a period-three chain"))
            expected_pairs = [(left, right) for left, right in
                              itertools.combinations(candidates, 2) if right - left > 3]
            actual_pairs = [tuple(row["heavy_starts"]) for row in members]
            require(actual_pairs == expected_pairs,
                    (n, rows, candidates, actual_pairs, expected_pairs))
    else:
        size_bound = external_rank_bound(rank, external_size)
    require(len(members) <= size_bound, (n, area, signature, len(members), size_bound))
    if rank >= 7:
        require(len(members) <= eventual_sharp_maximum(rank),
                (n, area, signature, len(members), rank))
    return {"order": n, "area": area, "signature": list(signature),
            "even_rows": list(rows), "rank": rank, "ordinary_closure": sorted(closure),
            "zero_rows": sorted(zero), "external_zero_rows": external_rows,
            "external_size": external_size, "class_kind": class_kind,
            "candidate_starts": list(candidates), "internal_candidates": list(internal),
            "external_candidates": list(external), "internal_charge_rows": internal_charges,
            "complete_double_h_subfamily_fiber_size": len(members),
            "proved_size_bound": size_bound,
            "eventual_sharp_bound": eventual_sharp_maximum(rank) if rank >= 7 else None,
            "heavy_start_pairs": [row["heavy_starts"] for row in members],
            "members": members}


def complete_double_h_fiber(n: int, heavy_starts, even_rows,
                            check_inverse: bool = False,
                            include_words: bool = True) -> dict:
    heavy, rows = multi_h_parameters(n, heavy_starts, even_rows)
    require(len(heavy) == 2, (n, heavy))
    record = multi_h_record(n, heavy, rows)
    fiber = double_h_fiber_from_key(n, record["area"], record["signature"],
                                    check_inverse, include_words)
    require(any(row["heavy_starts"] == list(heavy) for row in fiber["members"]),
            (n, heavy, rows, fiber))
    return fiber


def periodic_internal_parameters(rank: int):
    require(type(rank) is int and rank >= 3, rank)
    n = 3 * rank
    rows = tuple(3 * index for index in range(rank))
    candidates = tuple(3 * index + 1 for index in range(rank))
    return n, rows, candidates


def periodic_internal_fiber(rank: int, check_inverse: bool = False,
                            include_words: bool = True) -> dict:
    n, rows, candidates = periodic_internal_parameters(rank)
    fiber = complete_double_h_fiber(n, (1, 7), rows, check_inverse, include_words)
    expected = (rank - 1) * (rank - 2) // 2
    require(tuple(fiber["candidate_starts"]) == candidates and
            fiber["external_size"] == 0 and
            fiber["complete_double_h_subfamily_fiber_size"] == expected,
            (rank, fiber, expected))
    return fiber


def periodic_formula_replay(rank: int) -> dict:
    """Replay the proved period-three formula without enumerating huge fibers."""
    n, rows, candidates = periodic_internal_parameters(rank)
    closure = ordinary_closure(n, rows)
    for index, heavy in enumerate(candidates):
        require(not {heavy, heavy + 1} & set(rows) and h_token(n, heavy) <= closure,
                (rank, index, heavy))
    expected = (rank - 1) * (rank - 2) // 2
    adjacent = rank - 1
    require(math.comb(rank, 2) - adjacent == expected, rank)
    if rank <= 25:
        member = multi_h_member(n, (1, 7), rows, False)
        word = member["word"]
        signature = member["signature"]
        high_order_check = "component_and_loss_checked"
    else:
        # Linear high-order replay: do not build the quadratic root-filter triangle.
        expected_record = multi_h_record(n, (1, 7), rows)
        losses = multi_h_losses(n, (1, 7), rows)
        partition_from_losses(n, losses)
        word = multi_h_word(n, (1, 7), rows)
        actual = path_record(word)
        even = sum(position % 2 == 0 for position in actual["descent_positions"])
        require(actual["area"] == expected_record["area"] and
                tuple(actual["descent_positions"]) == tuple(expected_record["signature"]) and
                actual["area"] - even == 6, (rank, actual, expected_record))
        signature = actual["descent_positions"]
        high_order_check = "linear_area_signature_loss_checked"
    enumerated = rank <= 10
    if enumerated:
        fiber = periodic_internal_fiber(rank, False, False)
        require(fiber["complete_double_h_subfamily_fiber_size"] == expected, rank)
    return {"rank": rank, "order": n, "area": rank + 6,
            "candidate_start_count": len(candidates), "adjacent_pair_count": adjacent,
            "complete_double_h_subfamily_fiber_size": expected,
            "closed_form": "binomial(rank-1,2)",
            "enumerated_complete_fiber": enumerated,
            "representative_check_level": high_order_check,
            "representative_word_sha256": hashlib.sha256(word.encode()).hexdigest(),
            "representative_signature_sha256": hashlib.sha256(
                json.dumps(signature, separators=(",", ":")).encode()).hexdigest(),
            "eventual_sharp_law_applies": rank >= 7,
            "equals_eventual_sharp_maximum": rank >= 7}


def histogram_rows(counter) -> list[list[int]]:
    return [[int(key), int(counter[key])] for key in sorted(counter)]


def double_h_reading_census(n: int, full_inverse: bool = True) -> dict:
    validate_order(n, 5)
    groups = {}
    reading_count = 0
    for heavy, rows in multi_h_readings(n, 2):
        record = multi_h_record(n, heavy, rows)
        key = (record["area"], tuple(record["signature"]))
        if key not in groups:
            groups[key] = [rows, []]
        groups[key][1].append(tuple(heavy))
        reading_count += 1
    multiplicity = collections.Counter()
    class_counter = collections.Counter()
    rank_data = {}
    maximum = 0
    all_inverse = True
    all_bounds = True
    for (area, signature), (rows, heavy_pairs) in groups.items():
        rank = len(rows)
        size = len(heavy_pairs)
        multiplicity[size] += 1
        maximum = max(maximum, size)
        if full_inverse:
            fiber = double_h_fiber_from_key(n, area, signature, False, False)
            all_inverse &= [tuple(row) for row in fiber["heavy_start_pairs"]] == heavy_pairs
            class_kind = fiber["class_kind"]
            external_size = fiber["external_size"]
            all_bounds &= size <= fiber["proved_size_bound"]
            if rank >= 7:
                all_bounds &= size <= eventual_sharp_maximum(rank)
        else:
            zero = zero_rows_from_signature(n, signature)
            closure = ordinary_closure(n, rows)
            external_size = len(zero - closure)
            class_kind = "internal" if external_size == 0 else f"external_d{external_size}"
            bound = internal_rank_bound(rank) if external_size == 0 else external_rank_bound(rank, external_size)
            all_bounds &= size <= bound
            if rank >= 7:
                all_bounds &= size <= eventual_sharp_maximum(rank)
        class_counter[class_kind] += 1
        if rank not in rank_data:
            rank_data[rank] = {"multiplicity": collections.Counter(),
                               "classes": collections.Counter(), "maximum": 0}
        rank_data[rank]["multiplicity"][size] += 1
        rank_data[rank]["classes"][class_kind] += 1
        rank_data[rank]["maximum"] = max(rank_data[rank]["maximum"], size)
    rank_rows = []
    for rank in sorted(rank_data):
        row = rank_data[rank]
        rank_rows.append({"rank": rank, "distinct_key_count": sum(row["multiplicity"].values()),
                          "maximum_fiber_size": row["maximum"],
                          "multiplicity_histogram": histogram_rows(row["multiplicity"]),
                          "class_histogram": [[key, row["classes"][key]] for key in sorted(row["classes"])]})
    require(all_inverse and all_bounds, (n, all_inverse, all_bounds))
    return {"order": n, "reading_count": reading_count, "distinct_double_h_key_count": len(groups),
            "maximum_double_h_subfamily_fiber_size": maximum,
            "multiplicity_histogram": histogram_rows(multiplicity),
            "class_histogram": [[key, class_counter[key]] for key in sorted(class_counter)],
            "rank_rows": rank_rows, "full_inverse_checked": full_inverse,
            "all_complete_double_h_subfamily_fibers_matched": all_inverse,
            "all_internal_external_and_eventual_bounds_checked": all_bounds}


def skeleton_label(signature) -> str:
    cores_part, tau = signature
    pieces = []
    for core, terminal in cores_part:
        pieces.append(("T" if terminal else "N") + "(" + ",".join(map(str, core)) + ")")
    return "+".join(pieces) + ("+tau" if tau else "")


def actual_gap6_census(n: int) -> dict:
    """Census all actual gap-six words and isolate double-H/cross-skeleton keys."""
    validate_order(n)
    actual_path_count = 0
    skeleton_counts = collections.Counter()
    all_groups = {}
    double_groups = {}
    double_words = set()
    for word in ballot_words(n):
        actual_path_count += 1
        actual = path_record(word)
        even = sum(position % 2 == 0 for position in actual["descent_positions"])
        if actual["area"] - even != 6:
            continue
        skeleton = cores.gap_skeleton(word)
        require(skeleton["actual_gap"] == 6, (n, word, skeleton))
        signature = cores.skeleton_signature(skeleton)
        label = skeleton_label(signature)
        skeleton_counts[label] += 1
        key = (actual["area"], tuple(actual["descent_positions"]))
        all_groups.setdefault(key, []).append((word, label))
        is_double = (len(skeleton["nonordinary_cores"]) == 2 and
                     all(row["losses"] == [2, 1] for row in skeleton["nonordinary_cores"]) and
                     skeleton["ordinary_terminal_tau"] == 0)
        if is_double:
            heavy, rows = multi_h_reading_from_skeleton(n, skeleton, 2)
            require(multi_h_word(n, heavy, rows) == word, (n, word, heavy, rows))
            if n <= 5:
                partition = root_filter_partition(n, word)
                require(path_from_partition(n, partition) == word, (n, word))
            require(word not in double_words, (n, word, "duplicate double-H reading"))
            double_words.add(word)
            double_groups.setdefault(key, {})[(heavy, rows)] = word
    model_readings = set(multi_h_readings(n, 2)) if n >= 5 else set()
    decoded_readings = set().union(*(set(group) for group in double_groups.values())) \
        if double_groups else set()
    require(decoded_readings == model_readings,
            (n, len(decoded_readings), len(model_readings), "double-H reading coverage"))

    cross_rows = []
    missing = 0
    maximum_double = 0
    for (area, signature), readings in double_groups.items():
        fiber = double_h_fiber_from_key(n, area, signature, n <= 5, True)
        expected_words = set(readings.values())
        actual_words = {member["word"] for member in fiber["members"]}
        missing += len(expected_words ^ actual_words)
        maximum_double = max(maximum_double, len(actual_words))
        rows = all_groups[(area, signature)]
        other = [(word, label) for word, label in rows if label not in
                 {"N(2,1)+N(2,1)", "N(2,1)+T(2,1)"}]
        if other:
            cross_rows.append({"area": area, "signature": list(signature),
                               "double_h_word_count": len(actual_words),
                               "other_skeleton_word_count": len(other),
                               "unrestricted_actual_fiber_size": len(rows),
                               "other_skeleton_labels": sorted({label for _, label in other}),
                               "other_words": [word for word, _ in other] if n <= 6 else []})
    cross_rows.sort(key=lambda row: (row["area"], row["signature"]))
    cross_other_labels = collections.Counter()
    for row in cross_rows:
        for label in row["other_skeleton_labels"]:
            cross_other_labels[label] += 1
    maximum_actual = max((len(rows) for rows in all_groups.values()), default=0)
    require(missing == 0, (n, missing))
    return {"order": n, "actual_path_count": actual_path_count,
            "gap_six_path_count": sum(skeleton_counts.values()),
            "gap_six_skeleton_histogram": [[key, skeleton_counts[key]] for key in sorted(skeleton_counts)],
            "double_h_path_count": len(double_words),
            "double_h_key_count": len(double_groups),
            "maximum_double_h_subfamily_fiber_size": maximum_double,
            "maximum_unrestricted_actual_gap_six_fiber_size": maximum_actual,
            "unexpected_or_missing_double_h_words": missing,
            "all_double_h_readings_decoded_and_inverted": True,
            "cross_skeleton_key_count": len(cross_rows),
            "cross_skeleton_other_label_key_histogram": [
                [key, cross_other_labels[key]] for key in sorted(cross_other_labels)],
            "cross_skeleton_keys": cross_rows}


def multi_h_strict_replay(max_order: int = 10, max_cores: int = 3) -> list[dict]:
    rows = []
    for core_count in range(1, max_cores + 1):
        for n in range(2, max_order + 1):
            count = 0
            for heavy, even_rows in multi_h_readings(n, core_count):
                member = multi_h_member(n, heavy, even_rows, True)
                heavy_back, rows_back = decode_multi_h(member["word"], core_count, True)
                require((heavy_back, rows_back) == (heavy, even_rows),
                        (n, core_count, heavy, even_rows, heavy_back, rows_back))
                count += 1
            if count:
                rows.append({"order": n, "core_count": core_count,
                             "strict_inverse_checked_reading_count": count})
    return rows


def unrestricted_actual_gap6_fiber(n: int, area: int, signature) -> set[str]:
    signature = tuple(signature)
    result = set()
    for word in ballot_words(n):
        actual = path_record(word)
        even = sum(position % 2 == 0 for position in actual["descent_positions"])
        if actual["area"] - even == 6 and actual["area"] == area and \
                tuple(actual["descent_positions"]) == signature:
            result.add(word)
    return result


def summarize_fiber(fiber: dict, words: bool = True) -> dict:
    result = {"order": fiber["order"], "area": fiber["area"],
              "rank": fiber["rank"], "class_kind": fiber["class_kind"],
              "external_zero_rows": fiber["external_zero_rows"],
              "even_rows": fiber["even_rows"],
              "candidate_starts": fiber["candidate_starts"],
              "complete_double_h_subfamily_fiber_size":
                  fiber["complete_double_h_subfamily_fiber_size"],
              "proved_size_bound": fiber["proved_size_bound"],
              "heavy_start_pairs": fiber["heavy_start_pairs"]}
    if words:
        result["signature"] = fiber["signature"]
        result["words"] = [member["word"] for member in fiber["members"]]
    return result


def selected_examples(actual_rows) -> dict:
    triple = complete_double_h_fiber(10, (1, 6), (0, 5), True, True)
    require(triple["complete_double_h_subfamily_fiber_size"] == 3 and
            triple["rank"] == 2, triple)
    triple_actual = unrestricted_actual_gap6_fiber(10, triple["area"], triple["signature"])
    require(len(triple_actual) == 4 and
            {member["word"] for member in triple["members"]} < triple_actual,
            (triple, triple_actual))
    quadruple = complete_double_h_fiber(12, (1, 8), (0, 5, 7), True, True)
    require(quadruple["complete_double_h_subfamily_fiber_size"] == 4 and
            quadruple["rank"] == 3, quadruple)
    periodic_six = periodic_internal_fiber(6, True, True)
    triple_core = multi_h_member(8, (0, 3, 6), (), True)
    require(decode_multi_h(triple_core["word"], 3, True) == ((0, 3, 6), ()), triple_core)
    first_cross = actual_rows[5]["cross_skeleton_keys"][0]
    require(actual_rows[5]["order"] == 6 and
            first_cross["unrestricted_actual_fiber_size"] == 2, first_cross)
    return {
        "smallest_cross_skeleton_actual_key": first_cross,
        "rank_two_double_h_triple_and_unrestricted_four": {
            **summarize_fiber(triple),
            "single_core_previous_bound": 2,
            "unrestricted_actual_fiber_size": len(triple_actual),
            "unrestricted_actual_words": sorted(triple_actual),
            "other_skeleton_word_count": len(triple_actual) - 3,
        },
        "rank_three_double_h_quadruple": summarize_fiber(quadruple),
        "rank_six_periodic_double_h_ten": summarize_fiber(periodic_six),
        "three_h_core_example": {
            "order": 8, "core_count": 3, "heavy_starts": [0, 3, 6],
            "even_rows": [], "area": triple_core["area"],
            "signature": triple_core["signature"], "word": triple_core["word"],
            "strict_inverse_checked": True,
        },
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T022", "name": "multi-H unified signature calculus",
         "statement": "For m separated H-cores, area=|R|+3m, e=|R|, gap=3m and Z=B(R) union the m tokens C_2(h_j); loss-vector decoding is unique."},
        {"id": "B01-T023", "name": "complete double-H subfamily inverse",
         "statement": "From an actual key recover R and Z, then list exactly the legal pairs with B(R) union C_2(h_1) union C_2(h_2)=Z; this is K-inverse intersected with double-H, not unrestricted K-inverse."},
        {"id": "B01-T024", "name": "internal charging and period-three saturation",
         "statement": "Internal candidates inject by h to h-1 into R; if there are |R| candidates, right charges force a period-three chain ending at n-2 and the fiber is precisely its nonadjacent pairs."},
        {"id": "B01-T025", "name": "external missing-row bounds",
         "statement": "For d=|Z minus B(R)| in {1,2,3,4}, double-H subfamily fibers have at most 2r+1, r+6, 9 and 3 members respectively."},
        {"id": "B01-T026", "name": "eventual sharp quadratic rank law",
         "statement": "For every r at least 7, the maximum double-H subfamily fiber size across all orders is exactly binomial(r-1,2), attained at n=3r by the period-three internal chain."},
        {"id": "B01-T027", "name": "single-core bound failure and cross-skeleton warning",
         "statement": "At n=10, rank 2, three double-H words violate the single-core bound max(2,r)=2; their unrestricted actual key has a fourth word from another skeleton, so double-H completeness must be qualified."},
    ]


def build_analysis() -> dict:
    actual_rows = [actual_gap6_census(n) for n in FULL_CENSUS_ORDERS]
    reading_rows = [double_h_reading_census(n, n in FULL_INVERSE_READING_ORDERS)
                    for n in READING_CENSUS_ORDERS]
    strict_rows = multi_h_strict_replay()
    sharp_rows = [periodic_formula_replay(rank) for rank in SHARP_RANKS]
    examples = selected_examples(actual_rows)
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "multi-H signatures and quadratic double-H fibers",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "multi_h_signature_calculus_classified": True,
            "double_h_subfamily_full_descent_fibers_classified": True,
            "all_gap_six_unrestricted_actual_fibers_classified": False,
            "cross_skeleton_collisions_explicitly_retained": True,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "finite_complete_actual_gap_six_census": actual_rows,
        "finite_all_double_h_readings": reading_rows,
        "finite_multi_h_strict_inverse_replays": strict_rows,
        "periodic_internal_formula_replays": sharp_rows,
        "selected_examples": examples,
        "evidence_summary": {
            "full_ballot_orders": list(FULL_CENSUS_ORDERS),
            "full_ballot_path_count": sum(row["actual_path_count"] for row in actual_rows),
            "gap_six_path_count": sum(row["gap_six_path_count"] for row in actual_rows),
            "double_h_actual_path_count": sum(row["double_h_path_count"] for row in actual_rows),
            "double_h_actual_key_count": sum(row["double_h_key_count"] for row in actual_rows),
            "cross_skeleton_key_count": sum(row["cross_skeleton_key_count"] for row in actual_rows),
            "unexpected_or_missing_double_h_words": sum(
                row["unexpected_or_missing_double_h_words"] for row in actual_rows),
            "double_h_reading_orders": list(READING_CENSUS_ORDERS),
            "double_h_reading_count": sum(row["reading_count"] for row in reading_rows),
            "double_h_model_key_count": sum(row["distinct_double_h_key_count"] for row in reading_rows),
            "full_inverse_reading_orders": list(FULL_INVERSE_READING_ORDERS),
            "strict_multi_h_reading_count": sum(
                row["strict_inverse_checked_reading_count"] for row in strict_rows),
            "periodic_formula_ranks": list(SHARP_RANKS),
            "rank_six_order_eighteen_fiber_size": 10,
            "rank_seven_and_above_sharp_formula": "binomial(rank-1,2)",
            "finite_census_is_not_used_as_the_arbitrary_order_proof": True,
        },
        "scope_boundary": "all separated multi-H readings and complete double-H subfamily fibers are inverted, with an eventual sharp quadratic rank law; unrestricted actual gap-six fibers can also contain other skeletons and are not claimed to be classified, nor are arbitrary-gap fibers, a natural area partner, or the original problem",
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), (str(path), "refuse to overwrite"))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), (str(path), "noncanonical bytes"))
    require(raw == canonical_bytes(build_analysis()), (str(path), "content mismatch"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness()
        print(f"verified {DEFAULT_WITNESS}", file=sys.stderr)
        return
    result = build_analysis()
    if args.write:
        write_new(result)
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
