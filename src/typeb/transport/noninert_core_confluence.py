#!/usr/bin/env python3
"""Round 199: noninert common-corner confluence and quadruple key deficit.

Two different constructed binary keys become one explicit four-member key after
one common ordinary corner is added.  The row is adjacent to one seed support,
so this is not inert propagation.  Nonconsecutive padding, key separation and
cardinality weighting give a new arbitrary-area lower bound.  General constructed
fibers are not claimed to be exactly quadruple; only the separate order-ten full
census claims exact finite fibers.  No saved target or solver is read.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from typeb.core import research
from . import inert_corner_collision_propagation as base
from . import nonbinary_inert_fiber_propagation as nonbinary

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "noninert-core-confluence.json"

CONFLUENCE_REPLAY_ORDERS = tuple(range(10, 18))
CONFLUENCE_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(8, 21))
HIGH_ORDER_CASES = (
    (50, (8, 9, 10, 12, 25)),
    (1000, (8, 9, 10, 12, 25, 100)),
)
EXPECTED_CONFLUENCE_REPLAY_COUNT = 54
EXPECTED_MIXED_CELL_COUNT = 20
EXPECTED_MIXED_BINARY_KEY_COUNT = 155
EXPECTED_MIXED_TERNARY_KEY_COUNT = 51
EXPECTED_ORDER_TEN_PATH_COUNT = 184756

VerificationError = base.VerificationError
require = base.require
canonical_bytes = base.canonical_bytes


def confluence_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    """Nonconsecutive subsets of {0,...,n-12} of the requested size."""
    base.validate_order(n, 10)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    candidates = range(max(0, n - 11))
    return [choice for choice in itertools.combinations(candidates, added_count)
            if all(right - left >= 2
                   for left, right in zip(choice, choice[1:]))]


def quadruple_bound(n: int, area: int) -> int:
    """Number of distinct noninert-confluence keys in the stated range."""
    base.validate_order(n, 1)
    require(type(area) is int and area >= 8, (n, area))
    if n < 2 * area - 6:
        return 0
    return math.comb(n - area - 2, area - 8)


def canonical_quadruple_padding_rows(area: int) -> tuple[int, ...]:
    """The unique saturated padding at minimum order n=2a-6."""
    require(type(area) is int and area >= 8, area)
    return tuple(range(0, 2 * (area - 8), 2))


def validate_padding(n: int, padding_rows: tuple[int, ...]) -> None:
    base.validate_order(n, 10)
    require(type(padding_rows) is tuple and
            list(padding_rows) == sorted(set(padding_rows)) and
            all(type(row) is int and 0 <= row <= n - 12 for row in padding_rows) and
            all(right - left >= 2
                for left, right in zip(padding_rows, padding_rows[1:])),
            (n, padding_rows))


def decoration_spec(
        n: int, padding_rows: tuple[int, ...], x_offset: int, y_offset: int,
        merged: bool) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """The explicit seed or merged decoration; offsets are relative to k=n-10."""
    validate_padding(n, padding_rows)
    require(x_offset in (1, 3) and y_offset in (6, 8),
            (n, x_offset, y_offset))
    k = n - 10
    rows = [k + 5, k + x_offset, k + x_offset + 1,
            k + y_offset, k + y_offset + 1]
    if merged:
        rows.append(k)
    support = tuple(sorted(padding_rows + tuple(rows)))
    heavy = (k + x_offset, k + y_offset)
    return support, heavy


def seed_components(
        n: int, padding_rows: tuple[int, ...], x_offset: int
) -> tuple[set[int], set[int]]:
    """The two different area-(7+m) seed signatures, before adding row k."""
    validate_padding(n, padding_rows)
    require(x_offset in (1, 3), x_offset)
    k = n - 10
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k + 3, k + 5, k + 6, k + 8})
    if x_offset == 1:
        zero.add(k + 1)
    even = {2 * row + 2 for row in padding_rows} | {2 * k + 12}
    return zero, even


def confluence_components(
        n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    """The common area-(8+m) signature after the noninert merger."""
    validate_padding(n, padding_rows)
    k = n - 10
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8})
    even = {2 * row + 2 for row in padding_rows} | {2 * k + 2, 2 * k + 12}
    return zero, even


def confluence_record(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True) -> dict:
    """Replay two binary constructed keys merging into one quadruple key."""
    validate_padding(n, padding_rows)
    k = n - 10
    seed_members = []
    merged_members = []
    for x_offset in (1, 3):
        for y_offset in (6, 8):
            seed = base.decorated_record(
                n, *decoration_spec(n, padding_rows, x_offset, y_offset, False),
                check_strict_inverse, include_partition)
            merged = base.decorated_record(
                n, *decoration_spec(n, padding_rows, x_offset, y_offset, True),
                check_strict_inverse, include_partition)
            seed_zero, seed_even = seed_components(n, padding_rows, x_offset)
            merged_zero, merged_even = confluence_components(n, padding_rows)
            for record, zero, even, area in (
                    (seed, seed_zero, seed_even, 7 + len(padding_rows)),
                    (merged, merged_zero, merged_even, 8 + len(padding_rows))):
                require(record["area"] == area and
                        set(record["odd_zero_rows"]) == zero and
                        set(record["even_descent_positions"]) == even and
                        record["descent_positions"] ==
                        base.signature_from_components(n, zero, even),
                        (n, padding_rows, x_offset, y_offset, record, zero, even))
            require(merged["area"] == seed["area"] + 1 and
                    set(merged["even_descent_positions"]) -
                    set(seed["even_descent_positions"]) == {2 * k + 2},
                    (n, padding_rows, x_offset, y_offset))
            expected_zero_increment = {k} if x_offset == 1 else {k, k + 1}
            require(set(merged["odd_zero_rows"]) -
                    set(seed["odd_zero_rows"]) == expected_zero_increment,
                    (n, padding_rows, x_offset, y_offset))
            for record in (seed, merged):
                record["x_offset_from_k"] = x_offset
                record["y_offset_from_k"] = y_offset
                record["seed_pair_code"] = "near" if x_offset == 1 else "far"
            merged["odd_zero_rows_added_by_merge"] = sorted(expected_zero_increment)
            merged["even_descents_added_by_merge"] = [2 * k + 2]
            seed_members.append(seed)
            merged_members.append(merged)

    seed_groups = []
    for x_offset in (1, 3):
        members = [row for row in seed_members if row["x_offset_from_k"] == x_offset]
        zero, even = seed_components(n, padding_rows, x_offset)
        signature = base.signature_from_components(n, zero, even)
        require(len(members) == 2 and len({row["word"] for row in members}) == 2 and
                all(row["descent_positions"] == signature for row in members),
                (n, padding_rows, x_offset, members))
        seed_groups.append({
            "x_offset_from_k": x_offset,
            "seed_pair_code": "near" if x_offset == 1 else "far",
            "descent_positions": signature,
            "words": sorted(row["word"] for row in members),
            "common_odd_zero_rows": sorted(zero),
            "common_even_descent_positions": sorted(even),
            "constructed_pair_size": 2,
            "actual_global_fiber_size_claimed": False,
        })
    merged_zero, merged_even = confluence_components(n, padding_rows)
    merged_signature = base.signature_from_components(n, merged_zero, merged_even)
    require(len({row["word"] for row in seed_members + merged_members}) == 8 and
            len({tuple(row["descent_positions"]) for row in seed_members}) == 2 and
            len({tuple(row["descent_positions"]) for row in merged_members}) == 1 and
            all(row["descent_positions"] == merged_signature for row in merged_members),
            (n, padding_rows))
    require(seed_groups[0]["descent_positions"] != seed_groups[1]["descent_positions"] and
            k + 1 in seed_groups[0]["common_odd_zero_rows"] and
            k + 1 not in seed_groups[1]["common_odd_zero_rows"],
            (n, padding_rows, seed_groups))
    return {
        "order": n, "seed_area": 7 + len(padding_rows),
        "merged_area": 8 + len(padding_rows),
        "added_corner_count": len(padding_rows),
        "padding_rows": list(padding_rows), "shift_k": k,
        "shared_noninert_row": k,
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
            "constructed_family_size": 4,
            "proved_actual_global_fiber_size_at_least": 4,
            "actual_global_fiber_size_claimed": False,
        },
        "constructed_seed_path_count": 4, "constructed_seed_key_count": 2,
        "constructed_merged_path_count": 4, "constructed_merged_key_count": 1,
        "constructed_seed_deficit": 2, "constructed_merged_deficit": 3,
        "confluence_deficit_gain": 1,
        "general_fiber_claimed_exactly_quadruple": False,
    }


def confluence_replays() -> list[dict]:
    """All stated small-order paddings, with strict inverse checks on all eight paths."""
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
        require(len(signatures) == len(cell) == quadruple_bound(n, area),
                (n, area, len(signatures), len(cell), quadruple_bound(n, area)))
        for record in cell:
            rows = record["padding_rows"]
            even = set(record["merged_constructed_key"]["common_even_descent_positions"])
            require(even - {2 * row + 2 for row in rows} == {2 * n - 18, 2 * n - 8} and
                    all(2 * row + 2 <= 2 * n - 22 for row in rows),
                    (n, area, rows, even))
    return records


def minimal_area_replays() -> list[dict]:
    """One minimum-order replay for every merged area from eight through twenty."""
    result = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 6
        record = confluence_record(n, canonical_quadruple_padding_rows(area), True, True)
        require(record["padding_rows"] == list(canonical_quadruple_padding_rows(area)) and
                len(confluence_padding_choices(n, area - 8)) == 1 and
                quadruple_bound(n, area) == 1, (n, area))
        record["minimal_order_for_this_general_construction"] = True
        result.append(record)
    return result


def high_order_replays() -> list[dict]:
    """High-order arithmetic and word checks without full inverse enumeration."""
    result = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            record = confluence_record(
                n, canonical_quadruple_padding_rows(area), False, False)
            record["arithmetic_quadruple_bound"] = quadruple_bound(n, area)
            record["full_area_fiber_enumerated"] = False
            record["strict_partition_inverse_replayed"] = False
            result.append(record)
    return result


def binary_components(n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {n - 5, n - 4, n - 2})
    even = {2 * row + 2 for row in padding_rows} | {2 * n - 8}
    return zero, even


def mixed_cell_separation(records: list[dict]) -> list[dict]:
    """Replay all three constructed key sets in every saved confluence cell."""
    cells: dict[tuple[int, int], list[dict]] = {}
    for record in records:
        cells.setdefault((record["order"], record["merged_area"]), []).append(record)
    rows = []
    totals = [0, 0, 0]
    for (n, area), cell in sorted(cells.items()):
        binary_keys = set()
        for choice in base.padding_choices(n, area - 4):
            zero, even = binary_components(n, choice)
            require(len(even) == area - 3, (n, area, choice, even))
            binary_keys.add(tuple(base.signature_from_components(n, zero, even)))
        ternary_keys = set()
        for choice in nonbinary.triple_padding_choices(n, area - 6):
            zero, even = nonbinary.hhh_components(n, choice)
            require(len(even) == area - 3 and max(even) == 2 * n - 4,
                    (n, area, choice, even))
            ternary_keys.add(tuple(base.signature_from_components(n, zero, even)))
        quadruple_keys = {
            tuple(record["merged_constructed_key"]["descent_positions"]) for record in cell}
        require(len(binary_keys) == base.padding_bound(n, area) and
                len(ternary_keys) == nonbinary.triple_bound(n, area) and
                len(quadruple_keys) == len(cell) == quadruple_bound(n, area),
                (n, area, len(binary_keys), len(ternary_keys), len(quadruple_keys)))
        require(binary_keys.isdisjoint(ternary_keys) and
                binary_keys.isdisjoint(quadruple_keys) and
                ternary_keys.isdisjoint(quadruple_keys),
                (n, area, "constructed key overlap"))
        # At fixed area a=8+m, binary and quadruple keys have m+5 and m+2 even
        # descents respectively; their common maximum 2n-8 is not enough to separate them.
        m = area - 8
        for record in cell:
            even = record["merged_constructed_key"]["common_even_descent_positions"]
            require(len(even) == m + 2 and max(even) == 2 * n - 8,
                    (n, area, record["padding_rows"], even))
        totals[0] += len(binary_keys)
        totals[1] += len(ternary_keys)
        totals[2] += len(quadruple_keys)
        rows.append({
            "order": n, "area": area,
            "binary_constructed_key_count": len(binary_keys),
            "ternary_constructed_key_count": len(ternary_keys),
            "quadruple_constructed_key_count": len(quadruple_keys),
            "binary_even_descent_count": m + 5,
            "quadruple_even_descent_count": m + 2,
            "binary_and_quadruple_maximum_even_descent": 2 * n - 8,
            "ternary_maximum_even_descent": 2 * n - 4,
            "all_three_constructed_key_sets_pairwise_disjoint": True,
            "collision_key_lower_bound_in_cell":
                len(binary_keys) + len(ternary_keys) + len(quadruple_keys),
            "cardinality_weighted_deficit_lower_bound_in_cell":
                len(binary_keys) + 2 * len(ternary_keys) + 3 * len(quadruple_keys),
            "actual_full_fibers_enumerated": False,
        })
    require(totals == [EXPECTED_MIXED_BINARY_KEY_COUNT,
                       EXPECTED_MIXED_TERNARY_KEY_COUNT,
                       EXPECTED_CONFLUENCE_REPLAY_COUNT], totals)
    return rows


def order_ten_exact_census() -> dict:
    """Complete finite path census for the two seed cells and the merged cell."""
    target = confluence_record(10, (), False, False)
    target_seed_signatures = {
        tuple(group["descent_positions"]) for group in target["seed_constructed_keys"]}
    target_merged_signature = tuple(target["merged_constructed_key"]["descent_positions"])
    words = research.enumerate_paths(10)
    require(len(words) == EXPECTED_ORDER_TEN_PATH_COUNT, len(words))
    groups = {7: defaultdict(list), 8: defaultdict(list)}
    for word in words:
        area = research.area(word)
        if area in groups:
            signature = tuple(base.path_record(word)["descent_positions"])
            groups[area][signature].append(word)
    area_rows = []
    for area in (7, 8):
        histogram = Counter(len(fiber) for fiber in groups[area].values())
        area_rows.append({
            "area": area, "path_count": sum(map(len, groups[area].values())),
            "key_count": len(groups[area]),
            "key_deficit": sum(map(len, groups[area].values())) - len(groups[area]),
            "fiber_size_histogram": [
                {"fiber_size": size, "key_count": histogram[size]}
                for size in sorted(histogram)],
            "complete_for_this_order_and_area": True,
        })
    exact_seeds = []
    for group in target["seed_constructed_keys"]:
        signature = tuple(group["descent_positions"])
        fiber = sorted(groups[7][signature])
        require(signature in target_seed_signatures and len(fiber) == 2 and
                fiber == group["words"], (signature, fiber, group["words"]))
        exact_seeds.append({
            "descent_positions": list(signature), "actual_global_fiber_size": 2,
            "words": fiber, "exact_for_order_ten_area_seven_only": True,
        })
    merged_fiber = sorted(groups[8][target_merged_signature])
    require(len(merged_fiber) == 4 and
            merged_fiber == target["merged_constructed_key"]["words"], merged_fiber)
    return {
        "order": 10, "areas_fully_censused": [7, 8],
        "all_shifted_ballot_paths_at_order": len(words),
        "area_census": area_rows,
        "seed_exact_global_fibers": exact_seeds,
        "merged_exact_global_fiber": {
            "descent_positions": list(target_merged_signature),
            "actual_global_fiber_size": 4, "words": merged_fiber,
            "exact_for_order_ten_area_eight_only": True,
        },
        "other_orders_or_areas_classified": False,
        "general_arbitrary_order_saturation_claimed": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "parameters": (
            "n>=10, k=n-10, x=k+1 or k+3, y=k+6 or k+8, and F is a "
            "nonconsecutive subset of {0,...,k-2}={0,...,n-12}"
        ),
        "seed_support_and_heavy_rows": (
            "R^-_{x,y}(F)=F union {k+5,x,x+1,y,y+1}, A_{x,y}={x,y}; "
            "area=7+|F|"
        ),
        "merged_support_and_heavy_rows": (
            "R_{x,y}(F)={k} union R^-_{x,y}(F), same heavy rows; area=8+|F|"
        ),
        "two_different_seed_keys": (
            "For fixed x, the two y choices have one key. The x=k+1 seed has "
            "Z^-_near=F union (F+1) union {k+1,k+3,k+5,k+6,k+8}; "
            "the x=k+3 seed omits k+1. Both have E^-={2r+2:r in F} union {2k+12}"
        ),
        "noninert_common_corner": (
            "row k is at distance 1 from every near-seed support and distance 3 "
            "from every far-seed support, so it is not a common inert row"
        ),
        "four_member_confluence": (
            "After adding row k, all four paths have Z=F union (F+1) union "
            "{k,k+1,k+3,k+5,k+6,k+8} and E={2r+2:r in F} union {2k+2,2k+12}"
        ),
        "deficit_gain": (
            "the four seed paths occupy two constructed keys, deficit 4-2=2; "
            "the four merged paths occupy one key, deficit 4-1=3, so confluence adds one"
        ),
        "legality_and_suspension": (
            "the order-ten decorations are checked against strict partitions; k "
            "NE-suspensions shift every core row by k, preserve area and shift "
            "signatures, while the pairwise nonconsecutive F rows are legally "
            "inserted as isolated positive-prefix corners"
        ),
        "quadruple_key_count": (
            "q_a(n)=binomial(n-a-2,a-8) for a>=8 and n>=2a-6; otherwise q_a(n)=0"
        ),
        "fixed_order_area_band": (
            "at order n>=10, the construction hits every integer merged area "
            "8<=a<=floor((n+6)/2)"
        ),
        "minimum_order_unique_padding": (
            "at n=2a-6 the unique padding is F={0,2,4,...,2(a-8)-2}"
        ),
        "different_quadruple_paddings_give_different_keys": (
            "padding even descents are at most 2n-22, while core even descents "
            "are 2n-18 and 2n-8, so E recovers F"
        ),
        "binary_quadruple_separation": (
            "at fixed area a=8+m, Round 197 binary keys have m+5 even descents "
            "and the new quadruple keys have m+2; equality is impossible even "
            "though both have maximum even descent 2n-8"
        ),
        "ternary_quadruple_separation": (
            "HHH ternary keys have maximum even descent 2n-4, whereas quadruple "
            "keys have maximum 2n-8"
        ),
        "at_least_quadruple_key_lower_bound": "c_a^{(4+)}(n)>=q_a(n)",
        "collision_key_lower_bound": "c_a(n)>=b_a(n)+t_a(n)+q_a(n)",
        "cardinality_weighted_key_deficit": (
            "P_a(n)-K_a(n)>=b_a(n)+2t_a(n)+3q_a(n), because the three "
            "constructed key sets are pairwise disjoint and each quadruple key "
            "contributes at least three to sum_kappa(f_kappa-1)"
        ),
        "order_ten_exact_saturation": (
            "a separate complete census of all 184756 order-ten shifted ballot "
            "words proves that the two seed keys have exactly two global paths "
            "and the merged key has exactly four; this is only order ten, areas 7 and 8"
        ),
        "general_fibers_claimed_exactly_quadruple": False,
        "five_or_larger_actual_fibers_excluded": False,
        "area_seven_or_higher_arbitrary_order_classification_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 199, "section": 205, "date": "2026-12-08",
        "title": "Noninert core confluence and quadruple cardinality weighting",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "a noninert common-corner merger of two distinct binary signatures, "
            "NE-suspension, nonconsecutive-subset padding, even-descent cardinality "
            "separation, and a complete order-ten finite path census"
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
    census = order_ten_exact_census()
    theorem = arbitrary_order_theorem()
    saved = len(replays) + len(minimal) + len(high)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": theorem,
        "noninert_confluence_replays": replays,
        "minimal_order_area_replays": minimal,
        "high_order_selected_replays": high,
        "mixed_binary_ternary_quadruple_cell_separation": mixed,
        "order_ten_exact_path_census": census,
        "summary": {
            "noninert_confluence_records": len(replays),
            "noninert_confluence_cells": len({(row["order"], row["merged_area"])
                                               for row in replays}),
            "minimal_order_area_records": len(minimal),
            "high_order_selected_records": len(high),
            "saved_confluence_records_including_separate_replay_sections": saved,
            "saved_seed_member_path_records_including_separate_replay_sections": 4 * saved,
            "saved_merged_member_path_records_including_separate_replay_sections": 4 * saved,
            "saved_all_member_path_records_including_separate_replay_sections": 8 * saved,
            "strict_inverse_checks_in_replay_and_minimal_sections":
                8 * (len(replays) + len(minimal)),
            "mixed_cells_checked": len(mixed),
            "mixed_binary_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] for row in mixed),
            "mixed_ternary_constructed_keys_checked":
                sum(row["ternary_constructed_key_count"] for row in mixed),
            "mixed_quadruple_constructed_keys_checked":
                sum(row["quadruple_constructed_key_count"] for row in mixed),
            "mixed_all_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] +
                    row["ternary_constructed_key_count"] +
                    row["quadruple_constructed_key_count"] for row in mixed),
            "order_ten_complete_path_count": census["all_shifted_ballot_paths_at_order"],
            "order_ten_seed_keys_proved_exactly_binary": 2,
            "order_ten_merged_key_proved_exactly_quadruple": 1,
            "high_order_full_fibers_enumerated": False,
            "general_actual_fibers_claimed_exactly_quadruple": False,
            "arbitrary_area_at_least_quadruple_existence_proved": True,
            "arbitrary_area_weighted_deficit_lower_bound_proved": True,
            "area_seven_classified_for_arbitrary_order": False,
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
