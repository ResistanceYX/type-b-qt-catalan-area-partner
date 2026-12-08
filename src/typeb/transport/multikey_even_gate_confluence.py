#!/usr/bin/env python3
"""Round 201: even-descent gate and a 3+3-to-6 multikey confluence.

A common ordinary-row augmentation can merge distinct keys only when their
old even-descent sets agree.  The five previously or presently constructed
output families have pairwise different even data, so their output keys cannot
be composed again by one such row.  A new two-heavy four-choice core instead
gives two ternary seed keys merging into one six-member key.  Nonconsecutive
padding, five-family even separation and cardinality weighting strengthen the
arbitrary-area lower bound.  A separate complete order-thirteen targeted census
proves exact finite saturation only there.  No saved target or solver is read.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from typeb.core import research
from . import inert_corner_collision_propagation as base
from . import nonbinary_inert_fiber_propagation as nonbinary
from . import noninert_core_confluence as quadruple
from . import mixed_cardinality_core_confluence as quintuple

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "multikey-even-gate-confluence.json"

CONFLUENCE_REPLAY_ORDERS = tuple(range(13, 21))
CONFLUENCE_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(10, 21))
HIGH_ORDER_CASES = (
    (50, (10, 11, 12, 13, 25)),
    (1000, (10, 11, 12, 13, 25, 100)),
)
EXPECTED_CONFLUENCE_REPLAY_COUNT = 54
EXPECTED_MIXED_CELL_COUNT = 20
EXPECTED_ORDER_THIRTEEN_PATH_COUNT = 10400600
HEAVY_OFFSET_PAIRS = tuple(itertools.combinations((2, 5, 8, 11), 2))
FAMILY_NAMES = ("binary", "ternary", "quadruple", "quintuple", "sextuple")
FAMILY_WEIGHTS = (1, 2, 3, 4, 5)

VerificationError = base.VerificationError
require = base.require
canonical_bytes = base.canonical_bytes


def confluence_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    """Nonconsecutive subsets of {0,...,n-15} of the requested size."""
    base.validate_order(n, 13)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    candidates = range(max(0, n - 14))
    return [choice for choice in itertools.combinations(candidates, added_count)
            if all(right - left >= 2
                   for left, right in zip(choice, choice[1:]))]


def sextuple_bound(n: int, area: int) -> int:
    """Number of distinct 3+3 confluence keys in the stated range."""
    base.validate_order(n, 1)
    require(type(area) is int and area >= 10, (n, area))
    if n < 2 * area - 7:
        return 0
    return math.comb(n - area - 3, area - 10)


def canonical_sextuple_padding_rows(area: int) -> tuple[int, ...]:
    """The unique saturated padding at minimum order n=2a-7."""
    require(type(area) is int and area >= 10, area)
    return tuple(range(0, 2 * (area - 10), 2))


def validate_padding(n: int, padding_rows: tuple[int, ...]) -> None:
    base.validate_order(n, 13)
    require(type(padding_rows) is tuple and
            list(padding_rows) == sorted(set(padding_rows)) and
            all(type(row) is int and 0 <= row <= n - 15 for row in padding_rows) and
            all(right - left >= 2
                for left, right in zip(padding_rows, padding_rows[1:])),
            (n, padding_rows))


def decoration_spec(
        n: int, padding_rows: tuple[int, ...], x_offset: int, y_offset: int,
        merged: bool) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """The explicit two-heavy seed or merged decoration relative to k=n-13."""
    validate_padding(n, padding_rows)
    require((x_offset, y_offset) in HEAVY_OFFSET_PAIRS,
            (n, x_offset, y_offset))
    k = n - 13
    x, y = k + x_offset, k + y_offset
    rows = [k + 4, k + 7, k + 10, x, x + 1, y, y + 1]
    if merged:
        rows.append(k + 1)
    support = tuple(sorted(padding_rows + tuple(rows)))
    return support, (x, y)


def seed_components(
        n: int, padding_rows: tuple[int, ...], x_offset: int
) -> tuple[set[int], set[int]]:
    """The two ternary area-(9+m) seed signatures before adding row k+1."""
    validate_padding(n, padding_rows)
    require(any(pair[0] == x_offset for pair in HEAVY_OFFSET_PAIRS), x_offset)
    k = n - 13
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k + 4, k + 5, k + 7, k + 8, k + 10, k + 11})
    if x_offset == 2:
        zero.add(k + 2)
    even = ({2 * row + 2 for row in padding_rows} |
            {2 * k + 10, 2 * k + 16, 2 * k + 22})
    return zero, even


def confluence_components(
        n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    """The common area-(10+m) signature after the 3+3 merger."""
    validate_padding(n, padding_rows)
    k = n - 13
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k + 1, k + 2, k + 4, k + 5, k + 7, k + 8, k + 10, k + 11})
    even = ({2 * row + 2 for row in padding_rows} |
            {2 * k + 4, 2 * k + 10, 2 * k + 16, 2 * k + 22})
    return zero, even


def ordinary_row_even_increment(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...], row: int
) -> tuple[set[int], set[int]]:
    """Check the even-descent gate on one legal ordinary-row augmentation."""
    require(row not in support, (n, support, row))
    new_support = tuple(sorted(support + (row,)))
    base.decorated_partition(n, new_support, heavy_rows)
    old_zero, old_even = base.decorated_components(n, support, heavy_rows)
    new_zero, new_even = base.decorated_components(n, new_support, heavy_rows)
    increment = {2 * row + 2} if row < n - 1 else set()
    require(not increment & old_even and new_even == old_even | increment,
            (n, support, heavy_rows, row, old_even, new_even))
    return old_even, new_even


def confluence_record(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True) -> dict:
    """Replay two constructed triples merging into one six-member key."""
    validate_padding(n, padding_rows)
    k = n - 13
    seed_members = []
    merged_members = []
    for x_offset, y_offset in HEAVY_OFFSET_PAIRS:
        seed = base.decorated_record(
            n, *decoration_spec(n, padding_rows, x_offset, y_offset, False),
            check_strict_inverse, include_partition)
        merged = base.decorated_record(
            n, *decoration_spec(n, padding_rows, x_offset, y_offset, True),
            check_strict_inverse, include_partition)
        seed_zero, seed_even = seed_components(n, padding_rows, x_offset)
        merged_zero, merged_even = confluence_components(n, padding_rows)
        for record, zero, even, area in (
                (seed, seed_zero, seed_even, 9 + len(padding_rows)),
                (merged, merged_zero, merged_even, 10 + len(padding_rows))):
            require(record["area"] == area and
                    set(record["odd_zero_rows"]) == zero and
                    set(record["even_descent_positions"]) == even and
                    record["descent_positions"] ==
                    base.signature_from_components(n, zero, even),
                    (n, padding_rows, x_offset, y_offset, record, zero, even))
        require(merged["area"] == seed["area"] + 1 and
                set(merged["even_descent_positions"]) -
                set(seed["even_descent_positions"]) == {2 * k + 4},
                (n, padding_rows, x_offset, y_offset))
        expected_zero_increment = {k + 1} if x_offset == 2 else {k + 1, k + 2}
        require(set(merged["odd_zero_rows"]) -
                set(seed["odd_zero_rows"]) == expected_zero_increment,
                (n, padding_rows, x_offset, y_offset))
        old_even, new_even = ordinary_row_even_increment(
            n, tuple(seed["support_rows"]), tuple(seed["heavy_rows"]), k + 1)
        require(old_even == seed_even and new_even == merged_even,
                (n, padding_rows, x_offset, y_offset))
        for record in (seed, merged):
            record["heavy_offsets_from_k"] = [x_offset, y_offset]
            record["seed_key_code"] = "near_triple" if x_offset == 2 else "far_triple"
            record["member_code"] = f"x{x_offset}_y{y_offset}"
        merged["odd_zero_rows_added_by_merge"] = sorted(expected_zero_increment)
        merged["even_descents_added_by_merge"] = [2 * k + 4]
        seed_members.append(seed)
        merged_members.append(merged)

    seed_groups = []
    for code, expected_size, pairs in (
            ("near_triple", 3, HEAVY_OFFSET_PAIRS[:3]),
            ("far_triple", 3, HEAVY_OFFSET_PAIRS[3:])):
        members = [row for row in seed_members
                   if tuple(row["heavy_offsets_from_k"]) in pairs]
        x_offset = 2 if code == "near_triple" else 5
        zero, even = seed_components(n, padding_rows, x_offset)
        signature = base.signature_from_components(n, zero, even)
        require(len(members) == expected_size and
                len({row["word"] for row in members}) == expected_size and
                all(row["descent_positions"] == signature for row in members),
                (n, padding_rows, code, members))
        seed_groups.append({
            "seed_key_code": code, "descent_positions": signature,
            "words": sorted(row["word"] for row in members),
            "common_odd_zero_rows": sorted(zero),
            "common_even_descent_positions": sorted(even),
            "constructed_family_size": expected_size,
            "actual_global_fiber_size_claimed": False,
        })
    merged_zero, merged_even = confluence_components(n, padding_rows)
    merged_signature = base.signature_from_components(n, merged_zero, merged_even)
    require(len({row["word"] for row in seed_members + merged_members}) == 12 and
            len({tuple(row["descent_positions"]) for row in seed_members}) == 2 and
            len({tuple(row["descent_positions"]) for row in merged_members}) == 1 and
            all(row["descent_positions"] == merged_signature for row in merged_members),
            (n, padding_rows))
    require(seed_groups[0]["descent_positions"] != seed_groups[1]["descent_positions"] and
            seed_groups[0]["common_even_descent_positions"] ==
            seed_groups[1]["common_even_descent_positions"] and
            k + 2 in seed_groups[0]["common_odd_zero_rows"] and
            k + 2 not in seed_groups[1]["common_odd_zero_rows"],
            (n, padding_rows, seed_groups))
    return {
        "order": n, "seed_area": 9 + len(padding_rows),
        "merged_area": 10 + len(padding_rows),
        "added_corner_count": len(padding_rows),
        "padding_rows": list(padding_rows), "shift_k": k,
        "shared_noninert_row": k + 1,
        "near_seed_distance_from_shared_row_to_support": 1,
        "far_seed_distance_from_shared_row_to_support": 3,
        "is_round197_common_inert_propagation": False,
        "seed_members": seed_members, "merged_members": merged_members,
        "seed_constructed_keys": seed_groups,
        "merged_constructed_key": {
            "descent_positions": merged_signature,
            "words": sorted(row["word"] for row in merged_members),
            "common_odd_zero_rows": sorted(merged_zero),
            "common_even_descent_positions": sorted(merged_even),
            "constructed_family_size": 6,
            "proved_actual_global_fiber_size_at_least": 6,
            "actual_global_fiber_size_claimed": False,
        },
        "constructed_seed_path_count": 6, "constructed_seed_key_count": 2,
        "constructed_merged_path_count": 6, "constructed_merged_key_count": 1,
        "constructed_seed_deficit": 4, "constructed_merged_deficit": 5,
        "confluence_deficit_gain": 1,
        "seed_keys_pass_common_row_even_gate": True,
        "general_fiber_claimed_exactly_sextuple": False,
    }


def confluence_replays() -> list[dict]:
    """All stated small-order paddings, with strict inverse checks on all twelve paths."""
    records = []
    for n in CONFLUENCE_REPLAY_ORDERS:
        for added in range(CONFLUENCE_REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in confluence_padding_choices(n, added):
                records.append(confluence_record(n, choice, True, True))
    require(len(records) == EXPECTED_CONFLUENCE_REPLAY_COUNT, len(records))
    cells: dict[tuple[int, int], list[dict]] = {}
    for record in records:
        cells.setdefault((record["order"], record["merged_area"]), []).append(record)
    require(len(cells) == EXPECTED_MIXED_CELL_COUNT, len(cells))
    for (n, area), cell in cells.items():
        signatures = {tuple(row["merged_constructed_key"]["descent_positions"])
                      for row in cell}
        even_sets = {tuple(row["merged_constructed_key"]
                           ["common_even_descent_positions"]) for row in cell}
        require(len(signatures) == len(even_sets) == len(cell) ==
                sextuple_bound(n, area),
                (n, area, len(signatures), len(even_sets), len(cell),
                 sextuple_bound(n, area)))
        for record in cell:
            rows = record["padding_rows"]
            even = set(record["merged_constructed_key"]["common_even_descent_positions"])
            require(even - {2 * row + 2 for row in rows} ==
                    {2 * n - 22, 2 * n - 16, 2 * n - 10, 2 * n - 4} and
                    all(2 * row + 2 <= 2 * n - 28 for row in rows),
                    (n, area, rows, even))
    return records


def minimal_area_replays() -> list[dict]:
    """One minimum-order replay for every merged area from ten through twenty."""
    result = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 7
        record = confluence_record(n, canonical_sextuple_padding_rows(area), True, True)
        require(record["padding_rows"] == list(canonical_sextuple_padding_rows(area)) and
                len(confluence_padding_choices(n, area - 10)) == 1 and
                sextuple_bound(n, area) == 1, (n, area))
        record["minimal_order_for_this_general_construction"] = True
        result.append(record)
    return result


def high_order_replays() -> list[dict]:
    """High-order arithmetic and word checks without full inverse enumeration."""
    result = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            record = confluence_record(
                n, canonical_sextuple_padding_rows(area), False, False)
            record["arithmetic_sextuple_bound"] = sextuple_bound(n, area)
            record["full_area_fiber_enumerated"] = False
            record["strict_partition_inverse_replayed"] = False
            result.append(record)
    return result


def mixed_cell_separation(records: list[dict]) -> list[dict]:
    """Replay all five constructed even sets in every saved confluence cell."""
    cells: dict[tuple[int, int], list[dict]] = {}
    for record in records:
        cells.setdefault((record["order"], record["merged_area"]), []).append(record)
    rows = []
    totals = [0] * 5
    for (n, area), cell in sorted(cells.items()):
        component_sets: dict[str, list[tuple[set[int], set[int]]]] = {
            "binary": [], "ternary": [], "quadruple": [], "quintuple": [],
            "sextuple": [],
        }
        for choice in base.padding_choices(n, area - 4):
            component_sets["binary"].append(quadruple.binary_components(n, choice))
        for choice in nonbinary.triple_padding_choices(n, area - 6):
            component_sets["ternary"].append(nonbinary.hhh_components(n, choice))
        for choice in quadruple.confluence_padding_choices(n, area - 8):
            component_sets["quadruple"].append(quadruple.confluence_components(n, choice))
        for choice in quintuple.confluence_padding_choices(n, area - 9):
            component_sets["quintuple"].append(quintuple.confluence_components(n, choice))
        component_sets["sextuple"] = [confluence_components(
            n, tuple(record["padding_rows"])) for record in cell]

        expected_counts = (
            base.padding_bound(n, area), nonbinary.triple_bound(n, area),
            quadruple.quadruple_bound(n, area), quintuple.quintuple_bound(n, area),
            sextuple_bound(n, area),
        )
        even_key_sets = []
        full_key_sets = []
        for index, name in enumerate(FAMILY_NAMES):
            components = component_sets[name]
            even_keys = {tuple(sorted(even)) for _zero, even in components}
            full_keys = {tuple(base.signature_from_components(n, zero, even))
                         for zero, even in components}
            require(len(components) == len(even_keys) == len(full_keys) ==
                    expected_counts[index],
                    (n, area, name, len(components), len(even_keys), len(full_keys),
                     expected_counts[index]))
            even_key_sets.append(even_keys)
            full_key_sets.append(full_keys)
            totals[index] += len(full_keys)
        for left, right in itertools.combinations(range(5), 2):
            require(even_key_sets[left].isdisjoint(even_key_sets[right]) and
                    full_key_sets[left].isdisjoint(full_key_sets[right]),
                    (n, area, FAMILY_NAMES[left], FAMILY_NAMES[right],
                     "constructed even or full key overlap"))

        for name in ("binary", "ternary"):
            require(all(len(even) == area - 3
                        for even in even_key_sets[FAMILY_NAMES.index(name)]),
                    (n, area, name))
        for name in ("quadruple", "quintuple", "sextuple"):
            require(all(len(even) == area - 6
                        for even in even_key_sets[FAMILY_NAMES.index(name)]),
                    (n, area, name))
        require(all(max(even) == 2 * n - 8 for even in even_key_sets[0]) and
                all(max(even) == 2 * n - 4 for even in even_key_sets[1]) and
                all(max(even) == 2 * n - 8 for even in even_key_sets[2]) and
                all(max(even) == 2 * n - 4 for even in even_key_sets[3]) and
                all(max(even) == 2 * n - 4 for even in even_key_sets[4]),
                (n, area, "maximum even descent"))
        require(all(2 * n - 20 in even for even in even_key_sets[3]) and
                all(2 * n - 20 not in even for even in even_key_sets[4]),
                (n, area, "quintuple/sextuple marker"))
        counts = {name: len(full_key_sets[index])
                  for index, name in enumerate(FAMILY_NAMES)}
        row = {
            "order": n, "area": area,
            **{f"{name}_constructed_key_count": counts[name]
               for name in FAMILY_NAMES},
            "binary_even_descent_count": area - 3,
            "ternary_even_descent_count": area - 3,
            "quadruple_even_descent_count": area - 6,
            "quintuple_even_descent_count": area - 6,
            "sextuple_even_descent_count": area - 6,
            "binary_maximum_even_descent": 2 * n - 8,
            "ternary_maximum_even_descent": 2 * n - 4,
            "quadruple_maximum_even_descent": 2 * n - 8,
            "quintuple_maximum_even_descent": 2 * n - 4,
            "sextuple_maximum_even_descent": 2 * n - 4,
            "quintuple_marker_even_descent": 2 * n - 20,
            "marker_present_in_every_quintuple_key": True,
            "marker_absent_from_every_sextuple_key": True,
            "all_five_constructed_even_sets_pairwise_disjoint": True,
            "all_five_constructed_key_sets_pairwise_disjoint": True,
            "distinct_output_keys_can_pass_common_row_even_gate": False,
            "one_common_row_can_compose_distinct_output_keys": False,
            "collision_key_lower_bound_in_cell": sum(counts.values()),
            "cardinality_weighted_deficit_lower_bound_in_cell": sum(
                weight * counts[name]
                for weight, name in zip(FAMILY_WEIGHTS, FAMILY_NAMES)),
            "actual_full_fibers_enumerated": False,
        }
        rows.append(row)
    return rows


def exact_order_thirteen_targeted_census() -> dict:
    """Enumerate every order-thirteen path but save only the three target fibers."""
    record = confluence_record(13, (), False, False)
    targets: dict[tuple[int, tuple[int, ...]], dict] = {}
    for group in record["seed_constructed_keys"]:
        signature = tuple(group["descent_positions"])
        targets[record["seed_area"], signature] = {
            "fiber_code": group["seed_key_code"], "area": record["seed_area"],
            "descent_positions": list(signature),
            "constructed_family_size": 3,
            "constructed_words": list(group["words"]),
        }
    merged = record["merged_constructed_key"]
    merged_signature = tuple(merged["descent_positions"])
    targets[record["merged_area"], merged_signature] = {
        "fiber_code": "merged_sextuple", "area": record["merged_area"],
        "descent_positions": list(merged_signature),
        "constructed_family_size": 6, "constructed_words": list(merged["words"]),
    }
    actual_words = {key: [] for key in targets}
    words = research.enumerate_paths(13)
    require(len(words) == EXPECTED_ORDER_THIRTEEN_PATH_COUNT, len(words))
    for word in words:
        area = research.area(word)
        if area not in (9, 10):
            continue
        signature = tuple(base.path_record(word)["descent_positions"])
        key = (area, signature)
        if key in targets:
            actual_words[key].append(word)
    fibers = []
    for key in sorted(targets, key=lambda item: (item[0], item[1])):
        target = targets[key]
        actual = sorted(actual_words[key])
        constructed = sorted(target["constructed_words"])
        require(actual == constructed and
                len(actual) == target["constructed_family_size"],
                (key, target, actual, constructed))
        fibers.append({
            **target, "actual_global_fiber_size": len(actual),
            "actual_words": actual, "extra_actual_words": [],
            "missing_constructed_words": [],
            "constructed_family_saturated_here": True,
            "exact_for_order_thirteen_and_this_area_only": True,
        })
    require([row["actual_global_fiber_size"] for row in fibers] == [3, 3, 6], fibers)
    return {
        "order": 13, "all_shifted_ballot_paths_at_order": len(words),
        "complete_path_enumeration_performed": True,
        "areas_scanned_for_target_signatures": [9, 10],
        "only_three_target_fibers_saved": True,
        "target_fibers": fibers,
        "both_seed_fibers_proved_exactly_ternary": True,
        "merged_fiber_proved_exactly_sextuple": True,
        "other_fibers_classified": False,
        "general_arbitrary_order_saturation_claimed": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "common_row_even_gate": (
            "Adding an ordinary row r changes E only by adding 2r+2 when r<n-1, "
            "and by nothing when r=n-1. Since r was absent from both supports, the "
            "added value was not in either old E. If two augmented keys agree, their "
            "old even-descent sets must therefore already agree"
        ),
        "multikey_deficit_gain": (
            "If s distinct constructed seed keys contain M paths altogether and one "
            "fixed common augmentation sends all of them to a single key, fixed-row "
            "augmentation is injective, so deficit rises from M-s to M-1, a gain of "
            "s-1. This compares constructed inputs, not unrelated actual global fibers"
        ),
        "parameters": (
            "n>=13, k=n-13, (x,y) ranges over the six two-subsets of "
            "{k+2,k+5,k+8,k+11}, and F is a nonconsecutive subset of "
            "{0,...,k-2}={0,...,n-15}"
        ),
        "two_heavy_seed_decorations": (
            "For each pair x<y, the seed has R=F union {k+4,k+7,k+10,x,x+1,y,y+1} "
            "and A={x,y}. Its area is 9+|F|. The three pairs containing k+2 form "
            "the near triple; the other three pairs form the far triple"
        ),
        "two_different_ternary_seed_keys": (
            "Both seed keys have E={2r+2:r in F} union {2k+10,2k+16,2k+22}. "
            "The near Z contains k+2 and the far Z omits it, so they are distinct "
            "but pass the common-row even gate"
        ),
        "noninert_common_corner": (
            "row k+1 is at distance 1 from every near-seed support and distance 3 "
            "from every far-seed support, so it is not a common inert row"
        ),
        "six_member_confluence": (
            "After adding row k+1, all six paths have Z=C(F) union "
            "{k+1,k+2,k+4,k+5,k+7,k+8,k+10,k+11} and E={2r+2:r in F} "
            "union {2k+4,2k+10,2k+16,2k+22}"
        ),
        "deficit_gain": (
            "the six seed paths occupy two constructed keys, deficit 6-2=4; the six "
            "merged paths occupy one key, deficit 6-1=5, so the gain is one"
        ),
        "legality_and_suspension": (
            "the order-thirteen strict loss vectors give six legal seed and six legal "
            "merged paths; k NE-suspensions shift every core row by k and preserve "
            "area, while pairwise nonconsecutive F rows are inserted as isolated "
            "positive-prefix ordinary corners. Strict partitions, not terminal word "
            "substitution alone, certify all terminal-heavy cases"
        ),
        "sextuple_key_count": (
            "v_a(n)=binomial(n-a-3,a-10) for a>=10 and n>=2a-7; otherwise v_a(n)=0"
        ),
        "fixed_order_area_band": (
            "at order n>=13, the construction hits every integer merged area "
            "10<=a<=floor((n+7)/2)"
        ),
        "minimum_order_unique_padding": (
            "at n=2a-7 the unique padding is F={0,2,4,...,2(a-10)-2}"
        ),
        "different_sextuple_paddings_give_different_even_sets": (
            "padding even descents are at most 2n-28, while core even descents are "
            "2n-22, 2n-16, 2n-10 and 2n-4, so E recovers F"
        ),
        "five_family_even_separation": (
            "at fixed area a, binary and ternary keys have a-3 even descents, while "
            "quadruple, quintuple and sextuple keys have a-6. Their maxima separate "
            "binary from ternary and quadruple from the latter two. Quintuple and "
            "sextuple keys share cardinality and maximum, but 2n-20 belongs to every "
            "quintuple E and to no sextuple E. Different paddings in each family "
            "also have different E"
        ),
        "old_output_composition_obstruction": (
            "because every distinct output key in the five constructed families has "
            "a different even set, no two of them can merge under one fixed common "
            "ordinary-row augmentation. This is not a claim about arbitrary actual "
            "keys, other seed families, multi-row operations or differently labeled edges"
        ),
        "at_least_sextuple_key_lower_bound": "c_a^{(6+)}(n)>=v_a(n)",
        "collision_key_lower_bound": "c_a(n)>=b_a(n)+t_a(n)+q_a(n)+u_a(n)+v_a(n)",
        "cardinality_weighted_key_deficit": (
            "P_a(n)-K_a(n)>=b_a(n)+2t_a(n)+3q_a(n)+4u_a(n)+5v_a(n), because "
            "the five constructed key sets are pairwise disjoint and each sextuple "
            "key contributes at least five to sum_kappa(f_kappa-1)"
        ),
        "finite_exact_census": (
            "complete enumeration of all 10400600 order-thirteen shifted ballot paths "
            "proves both selected seed fibers exactly ternary and the selected merged "
            "fiber exactly sextuple. Only these three target fibers are classified"
        ),
        "general_fibers_claimed_exactly_sextuple": False,
        "seven_or_larger_actual_fibers_excluded": False,
        "other_order_thirteen_six_member_fibers_classified": False,
        "area_nine_or_ten_arbitrary_order_classification_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 201, "section": 207, "date": "2026-12-08",
        "title": "Even-descent gate and 3+3 multikey confluence",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "an even-descent common-row gate, a two-heavy four-choice simplex, a "
            "3+3-to-6 noninert merger, NE-suspension, nonconsecutive-subset padding, "
            "five-family even separation, and a targeted complete order-thirteen census"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
        "packaging_deferred_until_after_round_205": True,
    }


def build_analysis() -> dict:
    replays = confluence_replays()
    minimal = minimal_area_replays()
    high = high_order_replays()
    mixed = mixed_cell_separation(replays)
    census = exact_order_thirteen_targeted_census()
    theorem = arbitrary_order_theorem()
    saved = len(replays) + len(minimal) + len(high)
    family_totals = {
        name: sum(row[f"{name}_constructed_key_count"] for row in mixed)
        for name in FAMILY_NAMES
    }
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": theorem,
        "multikey_confluence_replays": replays,
        "minimal_order_area_replays": minimal,
        "high_order_selected_replays": high,
        "five_family_even_cell_separation": mixed,
        "order_thirteen_targeted_exact_census": census,
        "summary": {
            "multikey_confluence_records": len(replays),
            "multikey_confluence_cells": len({
                (row["order"], row["merged_area"]) for row in replays}),
            "minimal_order_area_records": len(minimal),
            "high_order_selected_records": len(high),
            "saved_confluence_records_including_separate_replay_sections": saved,
            "saved_seed_member_path_records_including_separate_replay_sections": 6 * saved,
            "saved_merged_member_path_records_including_separate_replay_sections": 6 * saved,
            "saved_all_member_path_records_including_separate_replay_sections": 12 * saved,
            "strict_inverse_checks_in_replay_and_minimal_sections":
                12 * (len(replays) + len(minimal)),
            "mixed_cells_checked": len(mixed),
            **{f"mixed_{name}_constructed_keys_checked": family_totals[name]
               for name in FAMILY_NAMES},
            "mixed_all_constructed_keys_checked": sum(family_totals.values()),
            "complete_census_order": 13,
            "complete_census_path_count": EXPECTED_ORDER_THIRTEEN_PATH_COUNT,
            "target_seed_keys_proved_exactly_ternary": 2,
            "target_merged_keys_proved_exactly_sextuple": 1,
            "high_order_full_fibers_enumerated": False,
            "general_actual_fibers_claimed_exactly_sextuple": False,
            "arbitrary_area_at_least_sextuple_existence_proved": True,
            "arbitrary_area_weighted_deficit_lower_bound_proved": True,
            "five_output_families_one_common_row_composition_possible": False,
            "area_nine_classified_for_arbitrary_order": False,
            "area_ten_classified_for_arbitrary_order": False,
            "higher_area_complete_classification_claimed": False,
            "saved_target_coefficients_used": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "natural_area_partner_excluded": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }


def write_new(result: dict, path: Path = DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), f"refuse to overwrite {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    path = Path(path)
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), "witness is not canonical bytes")
    rebuilt = build_analysis()
    require(rebuilt == result, "witness differs from complete reconstruction")
    require(raw == canonical_bytes(rebuilt), "canonical replay differs")
    return {
        "status": "ok", "round": result["metadata"]["round"],
        "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": result["summary"],
    }


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        print("optimized mode is refused; use ordinary Python", file=sys.stderr)
        return 2
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    if args.verify:
        report = verify_witness(args.output or DEFAULT_WITNESS)
    else:
        result = build_analysis()
        output = args.output or DEFAULT_WITNESS
        write_new(result, output)
        report = {"status": "written", "bytes": output.stat().st_size,
                  "sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
                  "summary": result["summary"]}
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
