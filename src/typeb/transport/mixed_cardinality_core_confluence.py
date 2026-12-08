#!/usr/bin/env python3
"""Round 200: mixed-cardinality core confluence and quintuple key deficit.

A constructed ternary key and a different constructed binary key become one
explicit five-member key after one common ordinary corner is added.  The row is
adjacent to the near-seed support, so this is not inert propagation.  Padding,
four-family separation and cardinality weighting strengthen the arbitrary-area
lower bound.  Separate complete censuses at orders eleven through thirteen
record exact finite fibers and a seed-saturation counterexample; no general
saturation is claimed.  No saved target or solver is read.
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
from . import noninert_core_confluence as quadruple

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "mixed-cardinality-core-confluence.json"

CONFLUENCE_REPLAY_ORDERS = tuple(range(11, 19))
CONFLUENCE_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(9, 21))
HIGH_ORDER_CASES = (
    (50, (9, 10, 11, 12, 25)),
    (1000, (9, 10, 11, 12, 25, 100)),
)
EXPECTED_CONFLUENCE_REPLAY_COUNT = 54
EXPECTED_MIXED_CELL_COUNT = 20
EXPECTED_MIXED_BINARY_KEY_COUNT = 92
EXPECTED_MIXED_TERNARY_KEY_COUNT = 41
EXPECTED_MIXED_QUADRUPLE_KEY_COUNT = 79
EXPECTED_ORDER_PATH_COUNTS = {11: 705432, 12: 2704156, 13: 10400600}
EXACT_CENSUS_AREAS = {11: (8, 9), 12: (8, 9), 13: (8, 9, 10)}
BRANCHES = (("spine", 0), ("near", 6), ("near", 9),
            ("far", 6), ("far", 9))

VerificationError = base.VerificationError
require = base.require
canonical_bytes = base.canonical_bytes


def confluence_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    """Nonconsecutive subsets of {0,...,n-13} of the requested size."""
    base.validate_order(n, 11)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    candidates = range(max(0, n - 12))
    return [choice for choice in itertools.combinations(candidates, added_count)
            if all(right - left >= 2
                   for left, right in zip(choice, choice[1:]))]


def quintuple_bound(n: int, area: int) -> int:
    """Number of distinct mixed-cardinality confluence keys in the stated range."""
    base.validate_order(n, 1)
    require(type(area) is int and area >= 9, (n, area))
    if n < 2 * area - 7:
        return 0
    return math.comb(n - area - 2, area - 9)


def canonical_quintuple_padding_rows(area: int) -> tuple[int, ...]:
    """The unique saturated padding at minimum order n=2a-7."""
    require(type(area) is int and area >= 9, area)
    return tuple(range(0, 2 * (area - 9), 2))


def validate_padding(n: int, padding_rows: tuple[int, ...]) -> None:
    base.validate_order(n, 11)
    require(type(padding_rows) is tuple and
            list(padding_rows) == sorted(set(padding_rows)) and
            all(type(row) is int and 0 <= row <= n - 13 for row in padding_rows) and
            all(right - left >= 2
                for left, right in zip(padding_rows, padding_rows[1:])),
            (n, padding_rows))


def decoration_spec(
        n: int, padding_rows: tuple[int, ...], branch: str, y_offset: int,
        merged: bool) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """The explicit seed or merged decoration; offsets are relative to k=n-11."""
    validate_padding(n, padding_rows)
    require(branch in ("spine", "near", "far"), (n, branch))
    k = n - 11
    if branch == "spine":
        require(y_offset == 0, (n, branch, y_offset))
        rows = [k + 1, k + 2, k + 3, k + 4, k + 5, k + 8]
        heavy = (k + 1, k + 3)
    else:
        require(y_offset in (6, 9), (n, branch, y_offset))
        y = k + y_offset
        if branch == "near":
            rows = [k + 1, k + 2, k + 5, k + 8, y, y + 1]
            heavy = (k + 1, y)
        else:
            rows = [k + 3, k + 4, k + 5, k + 8, y, y + 1]
            heavy = (k + 3, y)
    if merged:
        rows.append(k)
    support = tuple(sorted(padding_rows + tuple(rows)))
    return support, heavy


def seed_components(
        n: int, padding_rows: tuple[int, ...], branch: str
) -> tuple[set[int], set[int]]:
    """The ternary near and binary far area-(8+m) seed signatures."""
    validate_padding(n, padding_rows)
    require(branch in ("spine", "near", "far"), branch)
    k = n - 11
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k + 3, k + 5, k + 6, k + 8, k + 9})
    if branch != "far":
        zero.add(k + 1)
    even = {2 * row + 2 for row in padding_rows} | {2 * k + 12, 2 * k + 18}
    return zero, even


def confluence_components(
        n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    """The common area-(9+m) signature after mixed-cardinality merger."""
    validate_padding(n, padding_rows)
    k = n - 11
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8, k + 9})
    even = ({2 * row + 2 for row in padding_rows} |
            {2 * k + 2, 2 * k + 12, 2 * k + 18})
    return zero, even


def confluence_record(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True) -> dict:
    """Replay constructed 3+2 seeds merging into one five-member key."""
    validate_padding(n, padding_rows)
    k = n - 11
    seed_members = []
    merged_members = []
    for branch, y_offset in BRANCHES:
        seed = base.decorated_record(
            n, *decoration_spec(n, padding_rows, branch, y_offset, False),
            check_strict_inverse, include_partition)
        merged = base.decorated_record(
            n, *decoration_spec(n, padding_rows, branch, y_offset, True),
            check_strict_inverse, include_partition)
        seed_zero, seed_even = seed_components(n, padding_rows, branch)
        merged_zero, merged_even = confluence_components(n, padding_rows)
        for record, zero, even, area in (
                (seed, seed_zero, seed_even, 8 + len(padding_rows)),
                (merged, merged_zero, merged_even, 9 + len(padding_rows))):
            require(record["area"] == area and
                    set(record["odd_zero_rows"]) == zero and
                    set(record["even_descent_positions"]) == even and
                    record["descent_positions"] ==
                    base.signature_from_components(n, zero, even),
                    (n, padding_rows, branch, y_offset, record, zero, even))
        require(merged["area"] == seed["area"] + 1 and
                set(merged["even_descent_positions"]) -
                set(seed["even_descent_positions"]) == {2 * k + 2},
                (n, padding_rows, branch, y_offset))
        expected_zero_increment = {k} if branch != "far" else {k, k + 1}
        require(set(merged["odd_zero_rows"]) -
                set(seed["odd_zero_rows"]) == expected_zero_increment,
                (n, padding_rows, branch, y_offset))
        for record in (seed, merged):
            record["seed_branch"] = branch
            record["y_offset_from_k"] = y_offset
            record["seed_key_code"] = "far_pair" if branch == "far" else "near_triple"
            record["member_code"] = branch if branch == "spine" else f"{branch}_y{y_offset}"
        merged["odd_zero_rows_added_by_merge"] = sorted(expected_zero_increment)
        merged["even_descents_added_by_merge"] = [2 * k + 2]
        seed_members.append(seed)
        merged_members.append(merged)

    seed_groups = []
    for code, branches, expected_size in (
            ("near_triple", ("spine", "near"), 3),
            ("far_pair", ("far",), 2)):
        members = [row for row in seed_members if row["seed_branch"] in branches]
        branch = "far" if code == "far_pair" else "near"
        zero, even = seed_components(n, padding_rows, branch)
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
    require(len({row["word"] for row in seed_members + merged_members}) == 10 and
            len({tuple(row["descent_positions"]) for row in seed_members}) == 2 and
            len({tuple(row["descent_positions"]) for row in merged_members}) == 1 and
            all(row["descent_positions"] == merged_signature for row in merged_members),
            (n, padding_rows))
    require(seed_groups[0]["descent_positions"] != seed_groups[1]["descent_positions"] and
            k + 1 in seed_groups[0]["common_odd_zero_rows"] and
            k + 1 not in seed_groups[1]["common_odd_zero_rows"],
            (n, padding_rows, seed_groups))
    return {
        "order": n, "seed_area": 8 + len(padding_rows),
        "merged_area": 9 + len(padding_rows),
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
            "constructed_family_size": 5,
            "proved_actual_global_fiber_size_at_least": 5,
            "actual_global_fiber_size_claimed": False,
        },
        "constructed_seed_path_count": 5, "constructed_seed_key_count": 2,
        "constructed_merged_path_count": 5, "constructed_merged_key_count": 1,
        "constructed_seed_deficit": 3, "constructed_merged_deficit": 4,
        "confluence_deficit_gain": 1,
        "general_fiber_claimed_exactly_quintuple": False,
    }


def confluence_replays() -> list[dict]:
    """All stated small-order paddings, with strict inverse checks on all ten paths."""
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
        require(len(signatures) == len(cell) == quintuple_bound(n, area),
                (n, area, len(signatures), len(cell), quintuple_bound(n, area)))
        for record in cell:
            rows = record["padding_rows"]
            even = set(record["merged_constructed_key"]["common_even_descent_positions"])
            require(even - {2 * row + 2 for row in rows} ==
                    {2 * n - 20, 2 * n - 10, 2 * n - 4} and
                    all(2 * row + 2 <= 2 * n - 24 for row in rows),
                    (n, area, rows, even))
    return records


def minimal_area_replays() -> list[dict]:
    """One minimum-order replay for every merged area from nine through twenty."""
    result = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 7
        record = confluence_record(n, canonical_quintuple_padding_rows(area), True, True)
        require(record["padding_rows"] == list(canonical_quintuple_padding_rows(area)) and
                len(confluence_padding_choices(n, area - 9)) == 1 and
                quintuple_bound(n, area) == 1, (n, area))
        record["minimal_order_for_this_general_construction"] = True
        result.append(record)
    return result


def high_order_replays() -> list[dict]:
    """High-order arithmetic and word checks without full inverse enumeration."""
    result = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            record = confluence_record(
                n, canonical_quintuple_padding_rows(area), False, False)
            record["arithmetic_quintuple_bound"] = quintuple_bound(n, area)
            record["full_area_fiber_enumerated"] = False
            record["strict_partition_inverse_replayed"] = False
            result.append(record)
    return result


def mixed_cell_separation(records: list[dict]) -> list[dict]:
    """Replay all four constructed key sets in every saved confluence cell."""
    cells: dict[tuple[int, int], list[dict]] = {}
    for record in records:
        cells.setdefault((record["order"], record["merged_area"]), []).append(record)
    rows = []
    totals = [0, 0, 0, 0]
    for (n, area), cell in sorted(cells.items()):
        binary_keys = set()
        for choice in base.padding_choices(n, area - 4):
            zero, even = quadruple.binary_components(n, choice)
            require(len(even) == area - 3 and max(even) == 2 * n - 8,
                    (n, area, choice, even))
            binary_keys.add(tuple(base.signature_from_components(n, zero, even)))
        ternary_keys = set()
        for choice in nonbinary.triple_padding_choices(n, area - 6):
            zero, even = nonbinary.hhh_components(n, choice)
            require(len(even) == area - 3 and max(even) == 2 * n - 4,
                    (n, area, choice, even))
            ternary_keys.add(tuple(base.signature_from_components(n, zero, even)))
        quadruple_keys = set()
        for choice in quadruple.confluence_padding_choices(n, area - 8):
            zero, even = quadruple.confluence_components(n, choice)
            require(len(even) == area - 6 and max(even) == 2 * n - 8,
                    (n, area, choice, even))
            quadruple_keys.add(tuple(base.signature_from_components(n, zero, even)))
        quintuple_keys = {
            tuple(record["merged_constructed_key"]["descent_positions"]) for record in cell}
        require(len(binary_keys) == base.padding_bound(n, area) and
                len(ternary_keys) == nonbinary.triple_bound(n, area) and
                len(quadruple_keys) == quadruple.quadruple_bound(n, area) and
                len(quintuple_keys) == len(cell) == quintuple_bound(n, area),
                (n, area, len(binary_keys), len(ternary_keys),
                 len(quadruple_keys), len(quintuple_keys)))
        key_sets = (binary_keys, ternary_keys, quadruple_keys, quintuple_keys)
        for left, right in itertools.combinations(key_sets, 2):
            require(left.isdisjoint(right), (n, area, "constructed key overlap"))
        # At fixed area a=9+m, binary and ternary keys have m+6 even descents;
        # quadruple and quintuple keys have m+3.  Their maxima separate the latter pair.
        m = area - 9
        for record in cell:
            even = record["merged_constructed_key"]["common_even_descent_positions"]
            require(len(even) == m + 3 and max(even) == 2 * n - 4,
                    (n, area, record["padding_rows"], even))
        for index, key_set in enumerate(key_sets):
            totals[index] += len(key_set)
        rows.append({
            "order": n, "area": area,
            "binary_constructed_key_count": len(binary_keys),
            "ternary_constructed_key_count": len(ternary_keys),
            "quadruple_constructed_key_count": len(quadruple_keys),
            "quintuple_constructed_key_count": len(quintuple_keys),
            "binary_even_descent_count": m + 6,
            "ternary_even_descent_count": m + 6,
            "quadruple_even_descent_count": m + 3,
            "quintuple_even_descent_count": m + 3,
            "binary_maximum_even_descent": 2 * n - 8,
            "ternary_maximum_even_descent": 2 * n - 4,
            "quadruple_maximum_even_descent": 2 * n - 8,
            "quintuple_maximum_even_descent": 2 * n - 4,
            "all_four_constructed_key_sets_pairwise_disjoint": True,
            "collision_key_lower_bound_in_cell": sum(map(len, key_sets)),
            "cardinality_weighted_deficit_lower_bound_in_cell":
                len(binary_keys) + 2 * len(ternary_keys) +
                3 * len(quadruple_keys) + 4 * len(quintuple_keys),
            "actual_full_fibers_enumerated": False,
        })
    require(totals == [EXPECTED_MIXED_BINARY_KEY_COUNT,
                       EXPECTED_MIXED_TERNARY_KEY_COUNT,
                       EXPECTED_MIXED_QUADRUPLE_KEY_COUNT,
                       EXPECTED_CONFLUENCE_REPLAY_COUNT], totals)
    return rows


def _area_census_row(area: int, groups: dict) -> dict:
    histogram = Counter(len(fiber) for fiber in groups[area].values())
    return {
        "area": area, "path_count": sum(map(len, groups[area].values())),
        "key_count": len(groups[area]),
        "key_deficit": sum(map(len, groups[area].values())) - len(groups[area]),
        "fiber_size_histogram": [
            {"fiber_size": size, "key_count": histogram[size]}
            for size in sorted(histogram)],
        "complete_for_this_order_and_area": True,
    }


def _exact_case(n: int, padding_rows: tuple[int, ...], groups: dict) -> dict:
    record = confluence_record(n, padding_rows, False, False)
    seed_area = record["seed_area"]
    merged_area = record["merged_area"]
    seed_rows = []
    for group in record["seed_constructed_keys"]:
        signature = tuple(group["descent_positions"])
        fiber = sorted(groups[seed_area][signature])
        constructed = sorted(group["words"])
        require(set(constructed) <= set(fiber), (n, padding_rows, group["seed_key_code"]))
        seed_rows.append({
            "seed_key_code": group["seed_key_code"],
            "descent_positions": list(signature),
            "constructed_family_size": group["constructed_family_size"],
            "actual_global_fiber_size": len(fiber),
            "constructed_words": constructed,
            "extra_actual_words": sorted(set(fiber) - set(constructed)),
            "missing_constructed_words": sorted(set(constructed) - set(fiber)),
            "constructed_family_saturated_here": len(fiber) == len(constructed),
            "exact_for_this_order_and_area_only": True,
        })
    merged_signature = tuple(record["merged_constructed_key"]["descent_positions"])
    merged_fiber = sorted(groups[merged_area][merged_signature])
    merged_words = sorted(record["merged_constructed_key"]["words"])
    require(merged_fiber == merged_words and len(merged_fiber) == 5,
            (n, padding_rows, merged_fiber, merged_words))
    expected_sizes = sorted(row["constructed_family_size"] for row in seed_rows)
    if n == 13 and padding_rows == (0,):
        require(sorted(row["actual_global_fiber_size"] for row in seed_rows) == [2, 5] and
                next(row for row in seed_rows if row["seed_key_code"] == "near_triple")
                ["actual_global_fiber_size"] == 5 and
                len(next(row for row in seed_rows if row["seed_key_code"] == "near_triple")
                    ["extra_actual_words"]) == 2, seed_rows)
    else:
        require(sorted(row["actual_global_fiber_size"] for row in seed_rows) == expected_sizes,
                (n, padding_rows, seed_rows))
    return {
        "order": n, "padding_rows": list(padding_rows),
        "seed_area": seed_area, "merged_area": merged_area,
        "seed_exact_global_fibers": seed_rows,
        "merged_exact_global_fiber": {
            "descent_positions": list(merged_signature),
            "constructed_family_size": 5, "actual_global_fiber_size": 5,
            "words": merged_fiber, "extra_actual_words": [],
            "constructed_family_saturated_here": True,
            "exact_for_this_order_and_area_only": True,
        },
        "all_seed_constructed_families_saturated_here":
            all(row["constructed_family_saturated_here"] for row in seed_rows),
        "general_arbitrary_order_saturation_claimed": False,
    }


def exact_path_censuses() -> dict:
    """Complete finite censuses, including the order-thirteen seed counterexample."""
    order_rows = []
    all_cases = []
    for n in (11, 12, 13):
        words = research.enumerate_paths(n)
        require(len(words) == EXPECTED_ORDER_PATH_COUNTS[n], (n, len(words)))
        groups = {area: defaultdict(list) for area in EXACT_CENSUS_AREAS[n]}
        for word in words:
            area = research.area(word)
            if area in groups:
                signature = tuple(base.path_record(word)["descent_positions"])
                groups[area][signature].append(word)
        area_rows = [_area_census_row(area, groups) for area in EXACT_CENSUS_AREAS[n]]
        paddings = [()] if n < 13 else [(), (0,)]
        cases = [_exact_case(n, padding, groups) for padding in paddings]
        order_rows.append({
            "order": n, "all_shifted_ballot_paths_at_order": len(words),
            "areas_fully_censused": list(EXACT_CENSUS_AREAS[n]),
            "area_census": area_rows, "selected_exact_cases": cases,
            "other_orders_or_areas_classified": False,
        })
        all_cases.extend(cases)
    require(len(all_cases) == 4 and
            sum(not case["all_seed_constructed_families_saturated_here"]
                for case in all_cases) == 1 and
            all(case["merged_exact_global_fiber"]["actual_global_fiber_size"] == 5
                for case in all_cases), all_cases)
    return {
        "orders_fully_enumerated": [11, 12, 13], "order_censuses": order_rows,
        "selected_case_count": len(all_cases),
        "selected_cases_with_all_constructed_seeds_saturated": 3,
        "selected_cases_with_a_larger_actual_seed_fiber": 1,
        "selected_merged_keys_proved_exactly_quintuple": 4,
        "general_arbitrary_order_saturation_claimed": False,
        "seed_saturation_implied_by_merged_saturation": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "two_key_confluence_deficit_lemma": (
            "If p constructed paths occupy one key and q constructed paths occupy a "
            "different key, and a common augmentation sends all p+q paths to one key, "
            "then constructed deficit rises from (p-1)+(q-1) to p+q-1, a gain of one; "
            "this is not a monotonicity assertion about unrelated global fibers"
        ),
        "parameters": (
            "n>=11, k=n-11, y=k+6 or k+9, and F is a nonconsecutive subset of "
            "{0,...,k-2}={0,...,n-13}"
        ),
        "near_seed": (
            "The spine has R=F union {k+1,k+2,k+3,k+4,k+5,k+8}, A={k+1,k+3}. "
            "The two near members have R=F union {k+1,k+2,k+5,k+8,y,y+1}, "
            "A={k+1,y}. These three paths form one constructed key"
        ),
        "far_seed": (
            "The two far members have R=F union {k+3,k+4,k+5,k+8,y,y+1}, "
            "A={k+3,y}, and form a second constructed key"
        ),
        "two_different_seed_keys": (
            "Both seed keys have E={2r+2:r in F} union {2k+12,2k+18}. The near Z "
            "contains k+1 and also {k+3,k+5,k+6,k+8,k+9}; the far Z omits k+1"
        ),
        "noninert_common_corner": (
            "row k is at distance 1 from every near-seed support and distance 3 "
            "from every far-seed support, so it is not a common inert row"
        ),
        "five_member_confluence": (
            "After adding row k, all five paths have Z=F union (F+1) union "
            "{k,k+1,k+3,k+5,k+6,k+8,k+9} and E={2r+2:r in F} union "
            "{2k+2,2k+12,2k+18}"
        ),
        "deficit_gain": (
            "the five seed paths occupy two constructed keys, deficit 5-2=3; "
            "the five merged paths occupy one key, deficit 5-1=4, so the gain is one"
        ),
        "legality_and_suspension": (
            "the order-eleven decorations are checked against strict partitions; k "
            "NE-suspensions shift every core row by k, preserve area and shift "
            "signatures, while the pairwise nonconsecutive F rows are legally "
            "inserted as isolated positive-prefix corners"
        ),
        "quintuple_key_count": (
            "u_a(n)=binomial(n-a-2,a-9) for a>=9 and n>=2a-7; otherwise u_a(n)=0"
        ),
        "fixed_order_area_band": (
            "at order n>=11, the construction hits every integer merged area "
            "9<=a<=floor((n+7)/2)"
        ),
        "minimum_order_unique_padding": (
            "at n=2a-7 the unique padding is F={0,2,4,...,2(a-9)-2}"
        ),
        "different_quintuple_paddings_give_different_keys": (
            "padding even descents are at most 2n-24, while core even descents "
            "are 2n-20, 2n-10 and 2n-4, so E recovers F"
        ),
        "four_family_separation": (
            "at fixed area a=9+m, binary and ternary keys have m+6 even descents, "
            "whereas the new quintuple keys have m+3; quadruple keys also have "
            "m+3 but their maximum is 2n-8 rather than the quintuple maximum 2n-4"
        ),
        "at_least_quintuple_key_lower_bound": "c_a^{(5+)}(n)>=u_a(n)",
        "collision_key_lower_bound": "c_a(n)>=b_a(n)+t_a(n)+q_a(n)+u_a(n)",
        "cardinality_weighted_key_deficit": (
            "P_a(n)-K_a(n)>=b_a(n)+2t_a(n)+3q_a(n)+4u_a(n), because the four "
            "constructed key sets are pairwise disjoint and each quintuple key "
            "contributes at least four to sum_kappa(f_kappa-1)"
        ),
        "finite_exact_censuses": (
            "complete enumeration at orders eleven, twelve and thirteen proves the "
            "selected merged fibers exactly quintuple in all four saved cases. The "
            "constructed seeds are saturated in three cases; at order thirteen with "
            "F={0}, the near constructed triple has two extra actual seed paths while "
            "the far pair and merged quintuple remain exact"
        ),
        "partial_augmentation_boundary": (
            "the two extra order-thirteen seed paths already contain row k and are not "
            "inputs to the common augmentation; therefore constructed deficit gain "
            "does not imply a global deficit comparison between separate area cells"
        ),
        "general_fibers_claimed_exactly_quintuple": False,
        "six_or_larger_actual_fibers_excluded": False,
        "area_eight_or_higher_arbitrary_order_classification_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 200, "section": 206, "date": "2026-12-08",
        "title": "Mixed-cardinality core confluence and quintuple cardinality weighting",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "a mixed 3+2 noninert common-corner merger, a general two-key constructed "
            "deficit lemma, NE-suspension, nonconsecutive-subset padding, four-family "
            "even-descent separation, and complete order-eleven-to-thirteen path censuses"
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
    census = exact_path_censuses()
    theorem = arbitrary_order_theorem()
    saved = len(replays) + len(minimal) + len(high)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": theorem,
        "mixed_cardinality_confluence_replays": replays,
        "minimal_order_area_replays": minimal,
        "high_order_selected_replays": high,
        "mixed_binary_ternary_quadruple_quintuple_cell_separation": mixed,
        "order_eleven_to_thirteen_exact_path_censuses": census,
        "summary": {
            "mixed_cardinality_confluence_records": len(replays),
            "mixed_cardinality_confluence_cells": len({
                (row["order"], row["merged_area"]) for row in replays}),
            "minimal_order_area_records": len(minimal),
            "high_order_selected_records": len(high),
            "saved_confluence_records_including_separate_replay_sections": saved,
            "saved_seed_member_path_records_including_separate_replay_sections": 5 * saved,
            "saved_merged_member_path_records_including_separate_replay_sections": 5 * saved,
            "saved_all_member_path_records_including_separate_replay_sections": 10 * saved,
            "strict_inverse_checks_in_replay_and_minimal_sections":
                10 * (len(replays) + len(minimal)),
            "mixed_cells_checked": len(mixed),
            "mixed_binary_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] for row in mixed),
            "mixed_ternary_constructed_keys_checked":
                sum(row["ternary_constructed_key_count"] for row in mixed),
            "mixed_quadruple_constructed_keys_checked":
                sum(row["quadruple_constructed_key_count"] for row in mixed),
            "mixed_quintuple_constructed_keys_checked":
                sum(row["quintuple_constructed_key_count"] for row in mixed),
            "mixed_all_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] +
                    row["ternary_constructed_key_count"] +
                    row["quadruple_constructed_key_count"] +
                    row["quintuple_constructed_key_count"] for row in mixed),
            "complete_census_orders": [11, 12, 13],
            "complete_census_path_count": sum(EXPECTED_ORDER_PATH_COUNTS.values()),
            "selected_exact_cases": census["selected_case_count"],
            "selected_cases_with_a_larger_actual_seed_fiber":
                census["selected_cases_with_a_larger_actual_seed_fiber"],
            "selected_merged_keys_proved_exactly_quintuple":
                census["selected_merged_keys_proved_exactly_quintuple"],
            "high_order_full_fibers_enumerated": False,
            "general_actual_fibers_claimed_exactly_quintuple": False,
            "arbitrary_area_at_least_quintuple_existence_proved": True,
            "arbitrary_area_weighted_deficit_lower_bound_proved": True,
            "area_eight_classified_for_arbitrary_order": False,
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
