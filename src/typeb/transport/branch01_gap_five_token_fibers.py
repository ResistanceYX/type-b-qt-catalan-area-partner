#!/usr/bin/env python3
"""Branch 01, Round 003: heavy splitting and complete gap-five token fibers.

The arbitrary-order proofs are in the branch document.  This module constructs
the two heavy-split lifts from gap three to gap five, a unified even-row token
model, complete actual gap-five fibers, and sharp distance-d token bounds.
No saved coefficient target or solver is used; finite censuses are evidence.
"""
from __future__ import annotations

import argparse
import collections
import functools
import itertools
import json
import math
from pathlib import Path
import sys

from . import branch01_fixed_gap_cores as cores
from . import branch01_gap_three_h_fibers as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-gap-five-token-fibers.json"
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
ROUND = 3
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = "eee958eed7ef3f7eaac50a209b41e2283861bed5"
PREVIOUS_ROUND_COMMIT = "698c9d303adafa5ec8af0d4bed28ded83f028d24"
FULL_CENSUS_ORDERS = tuple(range(1, 11))
READING_CENSUS_ORDERS = tuple(range(3, 14))
TOKEN_DISTANCES = tuple(range(2, 7))
TOKEN_MODEL_MAX_ORDER = 9
FORMULA_REPLAY_ORDERS = tuple(range(3, 26)) + (50, 100, 1000)
SHARP_AREAS = tuple(range(5, 15)) + (33, 103)
TOKEN_SHARP_RANKS = (0, 1, 2, 5)


def token_parameters(n: int, d: int, heavy: int, even_rows) -> tuple[int, ...]:
    """The distance-d two-token model; R is the set of even-descent rows."""
    require(type(n) is int and type(d) is int and n >= d >= 2, (n, d))
    require(type(heavy) is int and 0 <= heavy <= n - d, (n, d, heavy))
    rows = tuple(even_rows)
    require(list(rows) == sorted(set(rows)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in rows), rows)
    require(heavy not in rows and heavy + d - 1 not in rows,
            (n, d, heavy, rows, "forbidden token-adjacent rows"))
    return rows


@functools.lru_cache(None)
def token_record(n: int, d: int, gap: int, heavy: int,
                 even_rows) -> dict:
    rows = token_parameters(n, d, heavy, even_rows)
    require(type(gap) is int and gap >= 0, gap)
    closure = set(rows) | {row + 1 for row in rows}
    token = {heavy} | ({heavy + d} if heavy + d < n else set())
    zero = closure | token
    even = {2 * row + 2 for row in rows}
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    signature = tuple(sorted(odd | even))
    return {"order": n, "distance": d, "gap": gap, "heavy_start": heavy,
            "even_rows": list(rows), "ordinary_closure": sorted(closure),
            "distance_token": sorted(token), "zero_rows": sorted(zero),
            "area": len(rows) + gap, "even_descent_count": len(rows),
            "signature": list(signature)}


def token_readings(n: int, d: int, gap: int):
    validate_order(n, d)
    for heavy in range(n - d + 1):
        allowed = [row for row in range(n - 1)
                   if row not in (heavy, heavy + d - 1)]
        for size in range(len(allowed) + 1):
            for rows in itertools.combinations(allowed, size):
                yield heavy, rows


def token_area_count(n: int, d: int, gap: int, area: int) -> int:
    require(type(n) is int and type(d) is int and d >= 2 and
            type(gap) is int and gap >= 0 and type(area) is int and area >= 0,
            (n, d, gap, area))
    if n < d:
        return 0
    return ((n - d) * safe_binomial(n - 3, area - gap) +
            safe_binomial(n - 2, area - gap))


def token_total_count(n: int, d: int, gap: int) -> int:
    if n < d:
        return 0
    return sum(token_area_count(n, d, gap, area)
               for area in range(gap, n + gap + 1))


def token_maximum_multiplicity(rank: int) -> int:
    require(type(rank) is int and rank >= 0, rank)
    return 1 if rank == 0 else 2 if rank == 1 else rank


def token_fiber(n: int, d: int, gap: int, heavy: int, even_rows) -> dict:
    """Solve B(R) union {h,h+d}=B(R) union {k,k+d} for one actual key."""
    first = token_record(n, d, gap, heavy, tuple(even_rows))
    rows = tuple(first["even_rows"])
    row_set = set(rows)
    closure = set(first["ordinary_closure"])
    zero = set(first["zero_rows"])
    members = []
    for candidate in range(n - d + 1):
        try:
            record = token_record(n, d, gap, candidate, rows)
        except VerificationError:
            continue
        if set(record["zero_rows"]) == zero:
            members.append(record)
    require(any(row["heavy_start"] == heavy for row in members),
            (n, d, gap, heavy, rows))
    internal = zero == closure
    charges = [row["heavy_start"] - 1 for row in members]
    if internal:
        require(all(charge in row_set for charge in charges) and
                len(charges) == len(set(charges)), (n, d, gap, rows, members))
    else:
        require(len(members) <= 2, (n, d, gap, rows, zero, members))
    bound = max(2, len(rows))
    require(len(members) <= bound, (n, d, gap, rows, members))
    return {"order": n, "distance": d, "gap": gap, "even_rows": list(rows),
            "ordinary_closure": sorted(closure), "zero_rows": sorted(zero),
            "area": first["area"], "signature": first["signature"],
            "class_kind": "internal" if internal else "external",
            "complete_model_fiber_size": len(members),
            "sharp_size_bound": bound, "heavy_starts": [row["heavy_start"]
                                                        for row in members],
            "internal_charge_rows": charges if internal else [],
            "members": members}


def sharp_token_fiber(d: int, rank: int) -> dict:
    require(type(d) is int and d >= 2, d)
    require(type(rank) is int and rank >= 0, rank)
    if rank == 0:
        n, rows, heavy = d, (), 0
    elif rank == 1:
        n, rows, heavy = 2 * d + 1, (0,), 1
    else:
        n = (d + 1) * rank
        rows = tuple(index * (d + 1) for index in range(rank))
        heavy = 1
    fiber = token_fiber(n, d, 2 * d - 1, heavy, rows)
    expected = token_maximum_multiplicity(rank)
    require(fiber["complete_model_fiber_size"] == expected,
            (d, rank, fiber, expected))
    if rank >= 2:
        require(fiber["class_kind"] == "internal" and
                fiber["heavy_starts"] == [index * (d + 1) + 1
                                          for index in range(rank)], fiber)
    elif rank == 1:
        require(fiber["class_kind"] == "external" and
                fiber["heavy_starts"] == [1, d + 1], fiber)
    return fiber


def gap5_parameters(n: int, heavy: int, even_rows) -> tuple[int, tuple[int, ...]]:
    rows = token_parameters(n, 3, heavy, even_rows)
    split_c = 3 if heavy + 1 in rows else 2
    ordinary = set(rows)
    if split_c == 3:
        ordinary.remove(heavy + 1)
    return split_c, tuple(sorted(ordinary))


def gap5_losses(n: int, heavy: int, even_rows) -> dict[int, int]:
    split_c, ordinary = gap5_parameters(n, heavy, even_rows)
    losses = {row: 1 for row in ordinary}
    losses.update({heavy: split_c, heavy + 1: 2, heavy + 2: 1})
    return losses


def gap5_word(n: int, heavy: int, even_rows) -> str:
    """Construct the path by local loss-word edits, without root-poset inversion."""
    losses = gap5_losses(n, heavy, even_rows)
    partition_from_losses(n, losses)
    word = base.corner_word(n, tuple(sorted(losses)))
    word = base.replace_en_with_ne(word, heavy)
    word = base.replace_en_with_ne(word, heavy + 1)
    if heavy + 1 in even_rows:
        position = 2 * heavy + 3
        require(word[position:position + 2] == "EN",
                (n, heavy, even_rows, word, position))
        word = word[:position] + "NE" + word[position + 2:]
    return word


def gap5_member(n: int, heavy: int, even_rows,
                check_inverse: bool = False) -> dict:
    expected = token_record(n, 3, 5, heavy, tuple(even_rows))
    losses = gap5_losses(n, heavy, even_rows)
    partition = partition_from_losses(n, losses)
    word = gap5_word(n, heavy, even_rows)
    actual = path_record(word)
    decomposition = base.component_decomposition(word, check_inverse)
    split_c, ordinary = gap5_parameters(n, heavy, even_rows)
    require(actual["area"] == expected["area"] and
            tuple(actual["descent_positions"]) == tuple(expected["signature"]) and
            actual["area"] - decomposition["even_descent_count"] == 5,
            (n, heavy, even_rows, word, actual, expected, decomposition))
    if check_inverse:
        require(tuple(decomposition["loss_vector"]) ==
                tuple(losses.get(row, 0) for row in range(n)) and
                root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word,
                (n, heavy, even_rows, word, "local edits versus generic inverse"))
    return {"order": n, "heavy_start": heavy, "even_rows": list(even_rows),
            "split_c": split_c, "ordinary_rows": list(ordinary), "word": word,
            "area": actual["area"], "zero_rows": expected["zero_rows"],
            "signature": list(actual["descent_positions"]),
            "loss_vector": [losses.get(row, 0) for row in range(n)],
            "strict_partition": list(partition),
            "strict_inverse_checked": check_inverse}


def gap5_readings(n: int):
    validate_order(n, 3)
    yield from token_readings(n, 3, 5)


def gap5_area_count(n: int, area: int) -> int:
    return token_area_count(n, 3, 5, area)


def gap5_total_count(n: int) -> int:
    return token_total_count(n, 3, 5)


def gap5_fiber_from_key(n: int, area: int, signature,
                        check_inverse: bool = False) -> dict:
    """Invert the complete signature using only R and the n-2 candidate starts."""
    validate_order(n, 3)
    require(type(area) is int and area >= 5, (n, area))
    signature = tuple(signature)
    require(list(signature) == sorted(set(signature)) and
            all(type(position) is int and 1 <= position <= 2 * n - 1
                for position in signature), (n, signature))
    rows = tuple(position // 2 - 1 for position in signature if position % 2 == 0)
    require(all(0 <= row <= n - 2 for row in rows) and area == len(rows) + 5,
            (n, area, signature, rows))
    row_set = set(rows)
    closure = row_set | {row + 1 for row in row_set}
    zero = {row for row in range(n) if 2 * row + 1 not in signature}
    members = []
    for heavy in range(n - 2):
        if heavy in row_set or heavy + 2 in row_set:
            continue
        expected = token_record(n, 3, 5, heavy, rows)
        if tuple(expected["signature"]) != signature:
            continue
        member = gap5_member(n, heavy, rows, check_inverse)
        require(member["area"] == area and
                tuple(member["signature"]) == signature and
                set(member["zero_rows"]) == zero, (n, area, signature, member))
        members.append(member)
    internal = zero == closure
    charges = [member["heavy_start"] - 1 for member in members]
    if members and internal:
        require(all(charge in row_set for charge in charges) and
                len(charges) == len(set(charges)), (n, area, signature, members))
    if members:
        require(internal or len(members) <= 2, (n, area, signature, members))
        require(len(members) <= max(2, len(rows)), (n, area, signature, members))
    return {"order": n, "area": area, "signature": list(signature),
            "even_rows": list(rows), "ordinary_closure": sorted(closure),
            "zero_rows": sorted(zero),
            "class_kind": ("internal" if internal else "external") if members else "unrealized",
            "complete_actual_fiber_size": len(members),
            "sharp_size_bound": max(2, len(rows)),
            "heavy_starts": [member["heavy_start"] for member in members],
            "split_c_values": [member["split_c"] for member in members],
            "internal_charge_rows": charges if members and internal else [],
            "members": members}


def complete_gap5_fiber(n: int, heavy: int, even_rows,
                        check_inverse: bool = False) -> dict:
    member = gap5_member(n, heavy, even_rows, check_inverse)
    fiber = gap5_fiber_from_key(n, member["area"], member["signature"], check_inverse)
    require(fiber["complete_actual_fiber_size"] >= 1 and
            any(row["word"] == member["word"] for row in fiber["members"]),
            (n, heavy, even_rows, member, fiber))
    return fiber


def decode_gap_five(word: str, check_inverse: bool = False) -> tuple[int, tuple[int, ...]]:
    n = len(word) // 2
    actual = path_record(word)
    decomposition = base.component_decomposition(word, True)
    require(actual["area"] - decomposition["even_descent_count"] == 5,
            (word, actual, decomposition))
    beta = tuple(decomposition["loss_vector"])
    heavy_rows = [row for row, value in enumerate(beta) if value >= 2]
    require(len(heavy_rows) == 2 and heavy_rows[1] == heavy_rows[0] + 1,
            (word, beta))
    heavy = heavy_rows[0]
    require(0 <= heavy <= n - 3 and beta[heavy] in (2, 3) and
            beta[heavy + 1] == 2 and beta[heavy + 2] == 1 and
            all(value <= 1 for row, value in enumerate(beta)
                if row not in (heavy, heavy + 1)), (word, beta))
    rows = tuple(position // 2 - 1 for position in actual["descent_positions"]
                 if position % 2 == 0)
    require(gap5_member(n, heavy, rows, check_inverse)["word"] == word,
            (word, heavy, rows))
    return heavy, rows


def split_losses(n: int, heavy: int, ordinary, split_c: int) -> dict[int, int]:
    validate_order(n, 2)
    require(split_c in (2, 3), split_c)
    old = previous.h_losses(n, heavy, ordinary)
    new = {}
    for row, value in old.items():
        new[row if row <= heavy else row + 1] = value
    new[heavy] = split_c
    new[heavy + 1] = 2
    return {row: value for row, value in new.items() if value}


def split_signature(n: int, heavy: int, signature, split_c: int) -> tuple[int, ...]:
    validate_order(n, 2)
    require(split_c in (2, 3), split_c)
    marker = 2 * heavy + 3
    require(marker in signature, (n, heavy, signature))
    before = [position for position in signature if position < marker]
    after = [position + 2 for position in signature if position > marker]
    middle = [marker, marker + 2] if split_c == 2 else [marker + 1]
    return tuple(sorted(before + middle + after))


def gap_three_to_gap_five(word: str, split_c: int) -> str:
    """Replace the marked H loss 2 by (c,2), preserving the entire suffix."""
    n = len(word) // 2
    heavy, ordinary = previous.decode_gap_three_h(word)
    old = path_record(word)
    losses = split_losses(n, heavy, ordinary, split_c)
    partition = partition_from_losses(n + 1, losses)
    lifted = path_from_partition(n + 1, partition)
    mapped_ordinary = tuple(row if row < heavy else row + 1 for row in ordinary)
    rows = tuple(sorted(set(mapped_ordinary) |
                        ({heavy + 1} if split_c == 3 else set())))
    member = gap5_member(n + 1, heavy, rows)
    new = path_record(lifted)
    require(member["word"] == lifted and new["area"] == old["area"] + split_c and
            tuple(new["descent_positions"]) ==
            split_signature(n, heavy, old["descent_positions"], split_c),
            (n, heavy, ordinary, split_c, word, lifted, old, new))
    return lifted


def gap_five_to_gap_three(word: str) -> str:
    n = len(word) // 2
    heavy, rows = decode_gap_five(word)
    split_c, ordinary = gap5_parameters(n, heavy, rows)
    old_ordinary = tuple(sorted(row if row < heavy else row - 1 for row in ordinary))
    restored = previous.h_word(n - 1, heavy, old_ordinary)
    require(gap_three_to_gap_five(restored, split_c) == word,
            (n, heavy, rows, restored, word))
    return restored


def maximum_gap5_fiber_size(area: int) -> int:
    require(type(area) is int and area >= 0, area)
    if area < 5:
        return 0
    return token_maximum_multiplicity(area - 5)


def sharp_area_fiber(area: int, check_inverse: bool = False) -> dict:
    require(type(area) is int and area >= 5, area)
    if area == 5:
        n, heavy, rows = 3, 0, ()
    elif area == 6:
        n, heavy, rows = 7, 1, (0,)
    else:
        rank = area - 5
        n = 4 * rank
        rows = tuple(4 * index for index in range(rank))
        heavy = 1
    fiber = complete_gap5_fiber(n, heavy, rows, check_inverse)
    expected = maximum_gap5_fiber_size(area)
    require(fiber["complete_actual_fiber_size"] == expected,
            (area, fiber, expected))
    if area >= 7:
        require(fiber["class_kind"] == "internal" and
                fiber["heavy_starts"] == [4 * index + 1
                                          for index in range(area - 5)], fiber)
    elif area == 6:
        require(fiber["class_kind"] == "external" and
                fiber["heavy_starts"] == [1, 4], fiber)
    return fiber


def gap5_reading_census(n: int) -> dict:
    validate_order(n, 3)
    words = set()
    groups = collections.defaultdict(list)
    area_counts = collections.Counter()
    split_counts = collections.Counter()
    for heavy, rows in gap5_readings(n):
        member = gap5_member(n, heavy, rows, n <= 5)
        require(member["word"] not in words, (n, heavy, rows, member))
        words.add(member["word"])
        area_counts[member["area"]] += 1
        split_counts[member["split_c"]] += 1
        groups[(member["area"], tuple(member["signature"]))].append((heavy, rows))
        if n <= 5:
            restored = gap_five_to_gap_three(member["word"])
            require(gap_three_to_gap_five(restored, member["split_c"]) == member["word"],
                    (n, heavy, rows, restored))
    require(len(words) == gap5_total_count(n), (n, len(words), gap5_total_count(n)))
    for area, count in area_counts.items():
        require(count == gap5_area_count(n, area), (n, area, count))
    multiplicities = collections.Counter()
    class_counts = collections.Counter()
    c_sets = collections.Counter()
    for (area, signature), readings in groups.items():
        even_rows = {position // 2 - 1 for position in signature if position % 2 == 0}
        closure = even_rows | {row + 1 for row in even_rows}
        zero = {row for row in range(n) if 2 * row + 1 not in signature}
        internal = zero == closure
        heavy_starts = [heavy for heavy, rows in readings]
        require(len(heavy_starts) == len(set(heavy_starts)) and
                len(readings) <= max(2, len(even_rows)),
                (n, area, signature, readings))
        if internal:
            charges = [heavy - 1 for heavy, rows in readings]
            require(all(charge in even_rows for charge in charges) and
                    len(charges) == len(set(charges)), (n, area, signature, readings))
        else:
            require(len(readings) <= 2, (n, area, signature, readings))
        multiplicities[len(readings)] += 1
        class_counts["internal" if internal else "external"] += 1
        split_values = {gap5_parameters(n, heavy, rows)[0] for heavy, rows in readings}
        c_sets[",".join(map(str, sorted(split_values)))] += 1
    return {"order": n, "reading_count": len(words), "distinct_word_count": len(words),
            "distinct_full_key_count": len(groups),
            "split_c_counts": dict(sorted(split_counts.items())),
            "area_counts": [[area, area_counts[area]] for area in sorted(area_counts)],
            "fiber_multiplicity_histogram": [[size, multiplicities[size]]
                                              for size in sorted(multiplicities)],
            "fiber_class_histogram": [[kind, class_counts[kind]]
                                       for kind in sorted(class_counts)],
            "full_key_split_c_set_histogram": [[key, c_sets[key]] for key in sorted(c_sets)],
            "all_complete_signature_bounds_checked": True,
            "all_strict_inverses_checked": n <= 5,
            "all_split_inverses_checked": n <= 5}


def actual_gap5_census(n: int) -> dict:
    validate_order(n, 1)
    path_count = 0
    actual_words = set()
    groups = collections.defaultdict(list)
    for word in ballot_words(n):
        path_count += 1
        actual = path_record(word)
        decomposition = base.component_decomposition(word, False)
        gap = actual["area"] - decomposition["even_descent_count"]
        if gap == 5:
            actual_words.add(word)
            groups[(actual["area"], tuple(actual["descent_positions"]))].append(word)
    require(path_count == math.comb(2 * n, n), (n, path_count))
    expected = set()
    if n >= 3:
        for heavy, rows in gap5_readings(n):
            losses = gap5_losses(n, heavy, rows)
            expected.add(path_from_partition(n, partition_from_losses(n, losses)))
    require(actual_words == expected, (n, actual_words - expected, expected - actual_words))
    multiplicities = collections.Counter()
    class_counts = collections.Counter()
    c_sets = collections.Counter()
    examples = {}
    for key, words in sorted(groups.items()):
        fiber = gap5_fiber_from_key(n, *key, check_inverse=True)
        require({member["word"] for member in fiber["members"]} == set(words),
                (n, key, words, fiber))
        multiplicities[len(words)] += 1
        class_counts[fiber["class_kind"]] += 1
        c_label = ",".join(map(str, sorted(set(fiber["split_c_values"]))))
        c_sets[c_label] += 1
        if len(words) > 1:
            label = (fiber["class_kind"], c_label, len(words))
            examples.setdefault(label, {
                "order": n, "area": key[0], "signature": list(key[1]),
                "class_kind": fiber["class_kind"], "words": words,
                "heavy_starts": fiber["heavy_starts"],
                "split_c_values": fiber["split_c_values"],
                "even_rows": fiber["even_rows"],
                "complete_actual_fiber_matched": True})
    split_groups = collections.defaultdict(list)
    split_sources = collections.defaultdict(set)
    if n >= 3:
        for heavy, ordinary in previous.h_readings(n - 1):
            old_word = previous.h_word(n - 1, heavy, ordinary)
            old = path_record(old_word)
            source_key = (old["area"], tuple(old["descent_positions"]))
            for split_c in (2, 3):
                lifted = gap_three_to_gap_five(old_word, split_c)
                new = path_record(lifted)
                target = (new["area"], tuple(new["descent_positions"]))
                split_groups[target].append(lifted)
                split_sources[target].add(source_key)
    require(set(split_groups) == set(groups), (n, set(groups) - set(split_groups),
                                              set(split_groups) - set(groups)))
    source_histogram = collections.Counter()
    for key, words in groups.items():
        require(set(split_groups[key]) == set(words), (n, key, words, split_groups[key]))
        source_histogram[len(split_sources[key])] += 1
    return {"order": n, "actual_path_count": path_count,
            "gap_five_path_count": len(actual_words), "gap_five_key_count": len(groups),
            "fiber_multiplicity_histogram": [[size, multiplicities[size]]
                                              for size in sorted(multiplicities)],
            "fiber_class_histogram": [[kind, class_counts[kind]]
                                       for kind in sorted(class_counts)],
            "full_key_split_c_set_histogram": [[key, c_sets[key]] for key in sorted(c_sets)],
            "gap_three_source_key_count_histogram": [
                [count, source_histogram[count]] for count in sorted(source_histogram)],
            "unexpected_or_missing_gap_five_words": 0,
            "all_complete_gap_five_fibers_matched_by_token_inverse": True,
            "all_complete_gap_five_fibers_matched_by_heavy_splitting": bool(groups) or n < 3,
            "nonsingleton_examples": [examples[key] for key in sorted(examples)]}


def token_model_census(n: int, d: int) -> dict:
    validate_order(n, d)
    gap = 2 * d - 1
    groups = collections.defaultdict(list)
    area_counts = collections.Counter()
    reading_count = 0
    for heavy, rows in token_readings(n, d, gap):
        record = token_record(n, d, gap, heavy, rows)
        groups[(record["area"], tuple(record["signature"]))].append((heavy, rows))
        area_counts[record["area"]] += 1
        reading_count += 1
    require(reading_count == token_total_count(n, d, gap),
            (n, d, reading_count, token_total_count(n, d, gap)))
    for area, count in area_counts.items():
        require(count == token_area_count(n, d, gap, area), (n, d, area, count))
    multiplicities = collections.Counter()
    classes = collections.Counter()
    for (area, signature), readings in groups.items():
        heavy, rows = readings[0]
        fiber = token_fiber(n, d, gap, heavy, rows)
        require(fiber["heavy_starts"] == sorted(heavy for heavy, rows in readings) and
                fiber["signature"] == list(signature), (n, d, area, signature, fiber))
        multiplicities[len(readings)] += 1
        classes[fiber["class_kind"]] += 1
    return {"order": n, "distance": d, "gap": gap, "reading_count": reading_count,
            "distinct_full_key_count": len(groups),
            "area_counts": [[area, area_counts[area]] for area in sorted(area_counts)],
            "fiber_multiplicity_histogram": [[size, multiplicities[size]]
                                              for size in sorted(multiplicities)],
            "fiber_class_histogram": [[kind, classes[kind]] for kind in sorted(classes)],
            "all_internal_charge_injections_checked": True,
            "all_external_fibers_have_size_at_most_two": True,
            "all_sharp_size_bounds_checked": True}


def formula_replay(n: int) -> dict:
    validate_order(n, 3)
    max_area = n + 3
    areas = [gap5_area_count(n, area) for area in range(max_area + 1)]
    from_gap_three = [(cores.gap3_area_count(n - 1, area - 2) if area >= 2 else 0) +
                      (cores.gap3_area_count(n - 1, area - 3) if area >= 3 else 0)
                      for area in range(max_area + 1)]
    from_gap_four = [(cores.gap4_area_count(n - 1, area - 1) if area >= 1 else 0) +
                     (cores.gap4_area_count(n - 1, area - 2) if area >= 2 else 0)
                     for area in range(max_area + 1)]
    require(areas == from_gap_three == from_gap_four and
            sum(areas) == gap5_total_count(n) == (n - 1) * 2 ** (n - 3),
            (n, areas, from_gap_three, from_gap_four))
    return {"order": n, "gap_five_total": sum(areas),
            "area_counts_checked_through": max_area,
            "equals_q_squared_plus_q_cubed_times_previous_gap_three": True,
            "equals_q_plus_q_squared_times_previous_gap_four": True,
            "gap_five_area_generating_coefficients": areas}


def arbitrary_order_theorems() -> dict:
    return {
        "heavy_split_bijection": {
            "loss_action": "for a gap-three H reading with marked loss 2 at row h, replace it by (c,2), c=2 or 3, and shift the suffix one row",
            "order_and_area": "order increases by one and area increases by c; the map is a bijection onto all gap-five paths",
            "signature_action": "the old peak 2h+3 is kept and 2h+5 is added for c=2; it is replaced by 2h+4 for c=3; later descents shift by two",
            "area_polynomial": "P_(n,5)(q)=(q^2+q^3)P_(n-1,3)(q)=(q+q^2)P_(n-1,4)(q)",
        },
        "unified_gap_five_token_reading": {
            "parameters": "R is the set of even-descent rows, 0<=h<=n-3, and R excludes {h,h+2} intersected with the row universe 0..n-2; h+1 is free, and the terminal start has only one in-range forbidden row",
            "losses": "c=2+[h+1 in R]; ordinary rows are R without h+1 when c=3; fixed losses are (c,2,1) at h,h+1,h+2",
            "signature": "Z=B(R) union {h,h+3}, with the second token omitted at n; even descents are 2r+2 for r in R",
            "area_and_gap": "area=|R|+5 and even descent count=|R|, hence gap five",
            "counts": "(n-3)binomial(n-3,a-5)+binomial(n-2,a-5), totaling (n-1)2^(n-3)",
        },
        "distance_d_token_theorem": {
            "model": "Z=B(R) union ({h,h+d} intersected with 0..n-1), R excludes {h,h+d-1} intersected with the row universe 0..n-2, even descents are indexed by R, and area=|R|+gap",
            "reading_counts": "nonterminal starts give (n-d)binomial(n-3,r); the unique terminal start gives binomial(n-2,r), where r=|R|",
            "internal": "if Z=B(R), every member has h-1 in R; distinct members have distinct charge rows, so size<=|R|",
            "external": "two new tokens force a singleton; one new token has at most one left and one right candidate, so size<=2",
            "sharp_bound": "every fiber has size at most max(2,|R|)",
            "sharpness": "rank zero is realized by one terminal, rank one by an external pair at n=2d+1, and rank r>=2 by an internal r-fiber at n=(d+1)r",
            "specializations": "d=2 recovers the gap-three H token model and its maximum a-3; d=3 gives complete gap-five fibers and maximum a-5",
        },
        "gap_five_sharp_area_maximum": "1 at area five, 2 at area six, and a-5 for every area a>=7; the periodic family has n=4(a-5)",
        "scope_boundary": "arbitrary fixed-gap full signature fibers, gap six, a natural area partner, and the original problem remain open",
    }


def summarize_fiber(fiber: dict) -> dict:
    return {"order": fiber["order"], "area": fiber["area"],
            "signature": fiber["signature"], "class_kind": fiber["class_kind"],
            "complete_actual_fiber_size": fiber["complete_actual_fiber_size"],
            "heavy_starts": fiber["heavy_starts"], "split_c_values": fiber["split_c_values"],
            "even_rows": fiber["even_rows"],
            "strict_inverse_checked_for_every_member": all(
                member["strict_inverse_checked"] for member in fiber["members"]),
            "words": [member["word"] for member in fiber["members"]]}


def selected_examples(actual_rows) -> dict:
    examples = {}
    for row in actual_rows:
        for record in row["nonsingleton_examples"]:
            c_values = set(record["split_c_values"])
            if record["class_kind"] == "external":
                examples.setdefault("smallest_external_pair", record)
                if len(c_values) == 2:
                    examples.setdefault("smallest_external_mixed_pair", record)
            elif len(c_values) == 2:
                examples.setdefault("smallest_internal_mixed_fiber", record)
            if len(record["words"]) >= 3:
                examples.setdefault("smallest_internal_triple", record)
    c_three = complete_gap5_fiber(8, 1, (0, 2, 4, 6), True)
    require(c_three["complete_actual_fiber_size"] == 3 and
            c_three["split_c_values"] == [3, 3, 3], c_three)
    examples["periodic_c_three_internal_triple"] = {
        "order": 8, "area": 9, "signature": c_three["signature"],
        "class_kind": "internal", "heavy_starts": c_three["heavy_starts"],
        "split_c_values": c_three["split_c_values"],
        "even_rows": c_three["even_rows"],
        "words": [member["word"] for member in c_three["members"]],
        "complete_actual_fiber_matched": True}
    return examples


def summarize_token_fiber(fiber: dict) -> dict:
    return {"order": fiber["order"], "distance": fiber["distance"],
            "gap": fiber["gap"], "area": fiber["area"],
            "even_rows": fiber["even_rows"], "zero_rows": fiber["zero_rows"],
            "class_kind": fiber["class_kind"],
            "complete_model_fiber_size": fiber["complete_model_fiber_size"],
            "sharp_size_bound": fiber["sharp_size_bound"],
            "heavy_starts": fiber["heavy_starts"],
            "internal_charge_rows": fiber["internal_charge_rows"],
            "signature": fiber["signature"]}


def build_analysis() -> dict:
    actual_rows = [actual_gap5_census(n) for n in FULL_CENSUS_ORDERS]
    reading_rows = [gap5_reading_census(n) for n in READING_CENSUS_ORDERS]
    token_rows = [token_model_census(n, d) for d in TOKEN_DISTANCES
                  for n in range(d, TOKEN_MODEL_MAX_ORDER + 1)]
    formula_rows = [formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    sharp_area_rows = []
    for area in SHARP_AREAS:
        fiber = sharp_area_fiber(area, area <= 14)
        sharp_area_rows.append(summarize_fiber(fiber))
    token_sharp_rows = [summarize_token_fiber(sharp_token_fiber(d, rank))
                        for d in TOKEN_DISTANCES for rank in TOKEN_SHARP_RANKS]
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "heavy splitting and sharp complete gap-five token fibers",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "arbitrary_distance_model_is_abstract_not_a_path_classification": True,
            "gap_five_full_descent_fibers_classified": True,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "finite_complete_actual_census": actual_rows,
        "finite_all_gap_five_readings": reading_rows,
        "finite_distance_d_token_census": token_rows,
        "exact_formula_replays": formula_rows,
        "sharp_gap_five_area_fibers": sharp_area_rows,
        "sharp_distance_d_token_fibers": token_sharp_rows,
        "selected_examples": selected_examples(actual_rows),
        "evidence_summary": {
            "full_ballot_orders": list(FULL_CENSUS_ORDERS),
            "full_ballot_path_count": sum(row["actual_path_count"] for row in actual_rows),
            "complete_gap_five_path_count": sum(row["gap_five_path_count"]
                                                for row in actual_rows),
            "complete_gap_five_key_count": sum(row["gap_five_key_count"]
                                               for row in actual_rows),
            "unexpected_or_missing_gap_five_words": sum(
                row["unexpected_or_missing_gap_five_words"] for row in actual_rows),
            "all_gap_five_reading_orders": list(READING_CENSUS_ORDERS),
            "all_gap_five_reading_count": sum(row["reading_count"]
                                              for row in reading_rows),
            "all_gap_five_reading_key_count": sum(row["distinct_full_key_count"]
                                                  for row in reading_rows),
            "distance_d_values": list(TOKEN_DISTANCES),
            "distance_d_max_order": TOKEN_MODEL_MAX_ORDER,
            "distance_d_census_count": len(token_rows),
            "distance_d_reading_count": sum(row["reading_count"] for row in token_rows),
            "formula_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "sharp_gap_five_areas": list(SHARP_AREAS),
            "sharp_distance_d_ranks": list(TOKEN_SHARP_RANKS),
            "all_gap_five_actual_fibers_matched_by_token_inverse": True,
            "all_gap_five_actual_fibers_matched_by_heavy_splitting": True,
            "all_finite_token_charge_and_external_bounds_checked": True,
            "finite_census_is_not_used_as_the_arbitrary_order_proof": True,
        },
        "scope_boundary": "an explicit gap-three to gap-five bijection, all gap-five actual paths and complete full-descent fibers, and a sharp abstract distance-d token theorem; the arbitrary-distance model is not asserted to classify actual paths, and gap six, a natural area partner and the original problem remain open",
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
