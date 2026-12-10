#!/usr/bin/env python3
"""Round 219: arbitrary-order nonbinary area-seven full-descent fibers.

The ten Round-218 readings have uniform odd-zero/even-descent formulas.  Token,
run-gap, and terminal comparisons classify every fiber of size at least three,
prove the exact maximum fiber size four, and isolate the low-family mixed pairs.
Binary fibers are not completely classified and no total key-count formula is
claimed.  No saved target or solver is used.
"""
from __future__ import annotations

import argparse
import collections
import functools
import hashlib
import json
import math
from pathlib import Path
import sys

from . import area_seven_loss_family_completeness as base
from . import inert_corner_collision_propagation as decoration

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "area-seven-descent-set-nonbinary.json"
VerificationError = base.VerificationError
require = base.require
canonical_bytes = base.canonical_bytes
validate_order = base.validate_order
path_record = base.path_record
root_filter_partition = base.root_filter_partition
path_from_partition = base.path_from_partition
losses_from_reading = base.losses_from_reading
loss_vector = base.loss_vector
partition_from_losses = base.partition_from_losses
word_from_reading = base.word_from_reading
reading_from_losses = base.reading_from_losses
area_seven_loss_partitions = base.area_seven_loss_partitions
record_from_reading = base.record_from_reading
staircase = base.staircase
run_successors = decoration.run_successors
maximal_runs = decoration.maximal_runs

# ROUND219_SHARED_BODY_START
Q = "seven_corners"
H = "two_one_four_singles"
S = "separated_two_one_blocks_with_single"
D = "two_two_one_two_singles"
U = "two_two_two_one"
A = "three_two_one_with_single"
V = "terminal_two_three_with_single"
W = "terminal_two_one_three"
T = "terminal_three_three_singles"
X = "terminal_three_three"
FAMILIES = (Q, H, S, D, U, A, V, W, T, X)
COMPLETE_CENSUS_ORDERS = tuple(range(1, 17))
FORMULA_REPLAY_ORDERS = tuple(range(1, 26)) + (50, 100, 1000)
REPRESENTATIVE_REPLAY_ORDERS = tuple(range(17, 23)) + (50, 1000)
EXPECTED_PATH_COUNTS = {
    1: 0, 2: 0, 3: 1, 4: 6, 5: 20, 6: 55, 7: 134, 8: 299,
    9: 622, 10: 1220, 11: 2275, 12: 4060, 13: 6972, 14: 11573,
    15: 18640, 16: 29225,
}
EXPECTED_NONBINARY_COUNTS = {
    1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 0, 7: 1, 8: 1,
    9: 3, 10: 7, 11: 11, 12: 12, 13: 16, 14: 20, 15: 24, 16: 28,
}
EXPECTED_MAXIMUM_FIBERS = (0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4)
EXPECTED_FINITE_COLLISION_KEYS = (0, 0, 0, 0, 0, 2, 12, 33, 66, 112, 181, 280,
                                  407, 569, 770, 1014)


def ordinary_base(n: int, rows) -> set[int]:
    """Ordinary support rows and all their nonterminal immediate successors."""
    rows = set(rows)
    require(all(type(row) is int and 0 <= row < n for row in rows), (n, rows))
    return rows | {row + 1 for row in rows if row < n - 1}


def ordinary_even(n: int, rows) -> set[int]:
    return {2 * row + 2 for row in rows if row < n - 1}


def block_token(n: int, start: int, length: int) -> set[int]:
    """The zero rows forced by one decorated block; the second may be terminal."""
    require(type(start) is int and type(length) is int and
            0 <= start and start + length <= n and length >= 2,
            (n, start, length))
    return {start} | ({start + length} if start + length < n else set())


def components_from_reading(n: int, reading) -> tuple[set[int], set[int]]:
    """Uniform odd-zero rows Z and even descents E for all ten families."""
    family, parameters = reading
    losses_from_reading(n, reading)  # validates the exact Round-218 geometry
    if family == Q:
        return ordinary_base(n, parameters), ordinary_even(n, parameters)
    if family == H:
        h = parameters[0]
        ordinary = parameters[1:]
        return (ordinary_base(n, ordinary) | block_token(n, h, 2),
                ordinary_even(n, ordinary))
    if family == S:
        h, k, extra = parameters
        return (ordinary_base(n, (extra,)) | block_token(n, h, 2) |
                block_token(n, k, 2), ordinary_even(n, (extra,)))
    if family == D:
        h = parameters[0]
        ordinary = parameters[1:]
        return (ordinary_base(n, ordinary) | block_token(n, h, 3),
                ordinary_even(n, ordinary))
    if family == U:
        return block_token(n, parameters[0], 4), set()
    if family == A:
        i, extra = parameters
        zero = set(range(i, min(i + 3, n - 1) + 1)) | {extra}
        if extra < n - 1:
            zero.add(extra + 1)
        even = {2 * i + 4}
        if extra < n - 1:
            even.add(2 * extra + 2)
        return zero, even
    if family == V:
        extra = parameters[0]
        return {n - 3, n - 1, extra, extra + 1}, {2 * extra + 2}
    if family == W:
        h = parameters[0]
        return {h, h + 2, n - 2, n - 1}, set()
    if family == T:
        singles = set(parameters)
        support = singles | {n - 2, n - 1}
        return (support | run_successors(n, tuple(sorted(support))),
                {2 * row + 2 for row in singles})
    require(family == X, reading)
    return {n - 3, n - 2, n - 1}, {2 * n - 2}


def signature_from_components(n: int, zero: set[int], even: set[int]) -> tuple[int, ...]:
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    require(all(type(position) is int and 1 <= position < 2 * n and
                position % 2 == 0 for position in even), even)
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(odd | even))


def signature_from_reading(n: int, reading) -> tuple[int, ...]:
    return signature_from_components(n, *components_from_reading(n, reading))


def odd_zero_rows(n: int, signature) -> list[int]:
    odd = {position for position in signature if position % 2 == 1}
    return sorted((position - 1) // 2
                  for position in set(range(1, 2 * n, 2)) - odd)


def reading_json(reading) -> dict:
    return {"family": reading[0], "parameters": list(reading[1])}


def heavy_reading(h: int, ordinary) -> tuple:
    return H, (h, *ordinary)


def separated_reading(h: int, k: int, extra: int) -> tuple:
    return S, (h, k, extra)


def _nonbinary_spec(n: int, kind: str, members) -> dict:
    members = tuple(sorted(members))
    require(len(members) >= 3 and len(set(members)) == len(members), (n, kind, members))
    signatures = {signature_from_reading(n, reading) for reading in members}
    require(len(signatures) == 1, (n, kind, members, signatures))
    signature = next(iter(signatures))
    words = {word_from_reading(n, reading) for reading in members}
    require(len(words) == len(members), (n, kind, members))
    return {"kind": kind, "signature": signature, "members": members}


@functools.lru_cache(maxsize=None)
def expected_nonbinary_specs(n: int) -> list[dict]:
    """The proved exhaustive list of fibers of size at least three."""
    validate_order(n)
    result = []

    def add(kind, members):
        result.append(_nonbinary_spec(n, kind, members))

    if n >= 7:  # S1: e=n-7, a=n-6
        a = n - 6
        extra = a - 1
        add("S1_two_separated_blocks_terminal_triangle", [
            separated_reading(a, a + 2, extra),
            separated_reading(a, a + 4, extra),
            separated_reading(a + 2, a + 4, extra),
        ])
    if n >= 9:  # S2: e=n-9, a=n-8
        a = n - 8
        extra = a - 1
        add("S2_two_separated_blocks_terminal_chain", [
            separated_reading(a, a + 4, extra),
            separated_reading(a + 2, a + 4, extra),
            separated_reading(a + 2, a + 6, extra),
        ])
        a = n - 9
        ordinary = (a, a + 3, a + 6, n - 1)
        add("HHT_unique_two_length_three_gaps", [
            (T, (a, a + 3, a + 6)),
            heavy_reading(a + 1, ordinary),
            heavy_reading(a + 4, ordinary),
        ])

    # Three internal exact gaps, without the terminal common-class candidate.
    for a in range(max(0, n - 9)):
        if n < a + 10 or n == a + 12:
            continue
        ordinary = (a, a + 3, a + 6, a + 9)
        add(f"H3_chain_at_{a}", [heavy_reading(h, ordinary)
                                  for h in (a + 1, a + 4, a + 7)])

    if n >= 10:
        a = n - 10
        geometries = (
            ((a, a + 1, a + 4, a + 7), (a + 2, a + 5, a + 8)),
            ((a, a + 3, a + 4, a + 7), (a + 1, a + 5, a + 8)),
            ((a, a + 3, a + 6, a + 7), (a + 1, a + 4, a + 8)),
        )
        for number, (ordinary, starts) in enumerate(geometries, 1):
            add(f"H3_terminal_three_runs_{number}",
                [heavy_reading(h, ordinary) for h in starts])

    # Four singleton runs: exactly two of the three internal gaps equal three.
    if n >= 11:
        for position in range(3):
            for nonexact in [2] + list(range(4, n - 8)):
                a = n - 9 - nonexact
                if a < 0:
                    continue
                gaps = [3, 3, 3]
                gaps[position] = nonexact
                ordinary = [a]
                for gap in gaps:
                    ordinary.append(ordinary[-1] + gap)
                ordinary = tuple(ordinary)
                require(ordinary[-1] == n - 3, (n, position, nonexact, ordinary))
                starts = [ordinary[j] + 1 for j in range(3) if gaps[j] == 3]
                starts.append(n - 2)
                add(f"H3_terminal_four_runs_position_{position}_gap_{nonexact}",
                    [heavy_reading(h, ordinary) for h in starts])

    if n >= 12:
        a = n - 12
        ordinary = (a, a + 3, a + 6, a + 9)
        add("H4_three_exact_gaps_and_terminal", [
            heavy_reading(h, ordinary)
            for h in (a + 1, a + 4, a + 7, a + 10)
        ])

    result.sort(key=lambda row: row["signature"])
    require(len({row["signature"] for row in result}) == len(result), n)
    return result


def hhh_count(n: int) -> int:
    validate_order(n)
    if n < 10:
        return 0
    if n == 10:
        return 4
    if n == 11:
        return 8
    return 4 * n - 40


def sss_count(n: int) -> int:
    validate_order(n)
    return 0 if n < 7 else (1 if n <= 8 else 2)


def nonbinary_count(n: int) -> int:
    validate_order(n)
    if n < 7:
        return 0
    if n <= 8:
        return 1
    if n == 9:
        return 3
    if n == 10:
        return 7
    if n == 11:
        return 11
    return 4 * n - 36


def maximum_fiber_size(n: int) -> int:
    """Exact maximum, including existence at low orders and the arbitrary-order bound."""
    validate_order(n)
    if n <= 2:
        return 0
    if n <= 5:
        return 1
    if n == 6:
        return 2
    if n <= 11:
        return 3
    return 4


@functools.lru_cache(maxsize=None)
def expected_low_mixed_specs(n: int) -> list[dict]:
    """All mixed collisions below the H/T even-descent range; all are binary."""
    validate_order(n)
    result = []

    def add(kind, members):
        members = tuple(sorted(members))
        require(len(members) == 2 and members[0][0] != members[1][0], (n, kind, members))
        signatures = {signature_from_reading(n, reading) for reading in members}
        require(len(signatures) == 1, (n, kind, members, signatures))
        result.append({"kind": kind, "signature": next(iter(signatures)),
                       "members": members})

    if n >= 6:
        extra = n - 6
        add("SV", [separated_reading(n - 5, n - 3, extra), (V, (extra,))])
        h = n - 6
        add("SW", [separated_reading(h, n - 4, n - 1), (W, (h,))])
    if n >= 7:
        extra = n - 7
        add("AD_terminal_core", [
            (A, (n - 3, extra)),
            (D, (n - 6, extra, n - 2)),
        ])
        add("AD_terminal_221", [
            (A, (n - 6, extra)),
            (D, (n - 3, extra, n - 5)),
        ])
        add("DV", [(D, (n - 6, extra, n - 1)), (V, (extra,))])
    if n >= 9:
        extra = n - 9
        add("DS", [(D, (n - 6, extra, n - 1)),
                    separated_reading(n - 8, n - 3, extra)])
    result.sort(key=lambda row: row["signature"])
    require(len({row["signature"] for row in result}) == len(result), n)
    return result


def _candidate(candidates: list, n: int, reading, signature) -> None:
    try:
        actual = signature_from_reading(n, reading)
    except VerificationError:
        return
    if actual == signature:
        candidates.append(reading)


def decode_area_seven_signature(n: int, signature: list[int]) -> list[tuple]:
    """Recover every reading of an actual area-seven signature, without path enumeration.

    This finite candidate decoder replays the arbitrary-order proof.  It deliberately
    does not turn the retained binary output into a separate closed-form theorem.
    """
    validate_order(n)
    require(type(signature) is list and signature == sorted(set(signature)) and
            all(type(position) is int and 1 <= position < 2 * n
                for position in signature), (n, signature))
    signature_tuple = tuple(signature)
    even = [position for position in signature if position % 2 == 0]
    rows = [(position - 2) // 2 for position in even]
    candidates = []

    if len(even) in (6, 7) and n >= 7:
        support = list(rows)
        if len(support) == 6:
            support.append(n - 1)
        if len(support) == 7 and support == sorted(set(support)):
            _candidate(candidates, n, (Q, tuple(support)), signature_tuple)

    if len(even) in (3, 4) and n >= 6:
        ordinary = list(rows)
        if len(ordinary) == 3:
            ordinary.append(n - 1)
        if len(ordinary) == 4 and ordinary == sorted(set(ordinary)):
            for h in range(n - 1):
                if not {h, h + 1} & set(ordinary):
                    _candidate(candidates, n, heavy_reading(h, ordinary), signature_tuple)

    if len(even) == 3 and n >= 5:
        if len(rows) == 3 and rows == sorted(set(rows)) and rows[-1] <= n - 3:
            _candidate(candidates, n, (T, tuple(rows)), signature_tuple)

    if len(even) <= 1 and n >= 5:
        extra = n - 1 if not even else rows[0]
        if 0 <= extra < n:
            for h in range(n - 1):
                for k in range(h + 2, n - 1):
                    if extra not in (h, h + 1, k, k + 1):
                        _candidate(candidates, n, separated_reading(h, k, extra),
                                   signature_tuple)

    if len(even) in (1, 2) and n >= 5:
        ordinary = list(rows)
        if len(ordinary) == 1:
            ordinary.append(n - 1)
        if len(ordinary) == 2 and ordinary == sorted(set(ordinary)):
            for h in range(n - 2):
                if not {h, h + 1, h + 2} & set(ordinary):
                    _candidate(candidates, n, (D, (h, *ordinary)), signature_tuple)

    if len(even) == 1 and n >= 4:
        i = (even[0] - 4) // 2
        _candidate(candidates, n, (A, (i, n - 1)), signature_tuple)
    elif len(even) == 2 and n >= 4:
        for first, second in (rows, rows[::-1]):
            i, extra = first - 1, second
            if (0 <= i <= n - 3 and 0 <= extra < n and
                    extra not in (i, i + 1, i + 2)):
                _candidate(candidates, n, (A, (i, extra)), signature_tuple)

    if len(even) == 1 and n >= 4:
        extra = rows[0]
        if 0 <= extra <= n - 4:
            _candidate(candidates, n, (V, (extra,)), signature_tuple)
        _candidate(candidates, n, (X, ()), signature_tuple)

    if not even:
        for i in range(max(0, n - 3)):
            _candidate(candidates, n, (U, (i,)), signature_tuple)
        for h in range(max(0, n - 3)):
            _candidate(candidates, n, (W, (h,)), signature_tuple)

    result = sorted(set(candidates))
    require(result, (n, signature, "not an area-seven signature"))
    require(len(result) <= 4, (n, signature, result))
    if len(result) >= 3:
        expected = [spec for spec in expected_nonbinary_specs(n)
                    if spec["signature"] == signature_tuple]
        require(len(expected) == 1 and list(expected[0]["members"]) == result,
                (n, signature, result, expected))
    return result


def fiber_record(n: int, spec: dict, check_strict_inverse: bool = False) -> dict:
    records = [record_from_reading(n, reading, check_strict_inverse)
               for reading in spec["members"]]
    signature = spec["signature"]
    require(all(tuple(record["descent_positions"]) == signature and
                signature_from_reading(n, spec["members"][j]) == signature
                for j, record in enumerate(records)), (n, spec))
    require(len({record["word"] for record in records}) == len(records), (n, spec))
    zero, even = components_from_reading(n, spec["members"][0])
    return {
        "kind": spec["kind"], "descent_positions": list(signature),
        "odd_zero_rows": sorted(zero), "even_descent_positions": sorted(even),
        "fiber_size": len(records), "readings": [reading_json(r) for r in spec["members"]],
        "words": [record["word"] for record in records],
        "strict_inverse_checked_for_every_member": check_strict_inverse,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def expected_nonbinary_fibers(n: int, check_strict_inverse: bool = False) -> list[dict]:
    return [fiber_record(n, spec, check_strict_inverse)
            for spec in expected_nonbinary_specs(n)]


def expected_low_mixed_fibers(n: int, check_strict_inverse: bool = False) -> list[dict]:
    return [fiber_record(n, spec, check_strict_inverse)
            for spec in expected_low_mixed_specs(n)]


def fiber_projection(spec: dict) -> dict:
    return {"kind": spec["kind"], "descent_positions": list(spec["signature"]),
            "fiber_size": len(spec["members"]),
            "readings": [reading_json(reading) for reading in spec["members"]]}


@functools.lru_cache(maxsize=None)
def complete_census(n: int) -> dict:
    """Complete finite area-seven census, separated from the arbitrary-order proof."""
    require(n in COMPLETE_CENSUS_ORDERS, n)
    staircase_rows = staircase(n)
    fibers = {}
    for partition in area_seven_loss_partitions(n):
        losses = tuple(staircase_rows[i] - (partition[i] if i < len(partition) else 0)
                       for i in range(n))
        reading = reading_from_losses(n, losses)
        record = record_from_reading(n, reading, False)
        require(tuple(record["strict_partition"]) == partition, (n, reading))
        signature = tuple(record["descent_positions"])
        require(signature == signature_from_reading(n, reading), (n, reading))
        fibers.setdefault(signature, []).append(reading)
    path_count = sum(map(len, fibers.values()))
    require(path_count == EXPECTED_PATH_COUNTS[n], (n, path_count))
    collisions = {signature: sorted(members) for signature, members in fibers.items()
                  if len(members) >= 2}
    for signature, members in collisions.items():
        require(decode_area_seven_signature(n, list(signature)) == members,
                (n, signature, members))

    expected_nonbinary = expected_nonbinary_specs(n)
    expected_by_signature = {spec["signature"]: spec for spec in expected_nonbinary}
    actual_nonbinary = {signature: members for signature, members in collisions.items()
                        if len(members) >= 3}
    require(set(actual_nonbinary) == set(expected_by_signature), n)
    for signature, members in actual_nonbinary.items():
        require(list(expected_by_signature[signature]["members"]) == members,
                (n, signature, members))

    actual_low_mixed = {}
    for signature, members in collisions.items():
        families = {reading[0] for reading in members}
        if (len(members) == 2 and len(families) == 2 and not families <= {H, T}):
            actual_low_mixed[signature] = members
    expected_low = expected_low_mixed_specs(n)
    require(set(actual_low_mixed) == {spec["signature"] for spec in expected_low}, n)
    for spec in expected_low:
        require(actual_low_mixed[spec["signature"]] == list(spec["members"]), (n, spec))

    key_count = len(fibers)
    collision_count = len(collisions)
    require(collision_count == EXPECTED_FINITE_COLLISION_KEYS[n - 1], n)
    sizes = collections.Counter(len(members) for members in fibers.values())
    maximum = max(sizes, default=0)
    require(maximum == EXPECTED_MAXIMUM_FIBERS[n - 1] == maximum_fiber_size(n), n)
    return {
        "order": n, "complete_area_seven_actual_path_count": path_count,
        "complete_area_seven_key_count_in_this_finite_census": key_count,
        "finite_collision_key_count": collision_count,
        "finite_key_deficit": path_count - key_count,
        "finite_fiber_size_histogram": {str(size): sizes[size] for size in sorted(sizes)},
        "finite_maximum_fiber_size": maximum,
        "finite_nonbinary_key_count": len(actual_nonbinary),
        "finite_low_mixed_binary_key_count": len(actual_low_mixed),
        "nonbinary_fibers": expected_nonbinary_fibers(n, True),
        "low_mixed_binary_fibers": expected_low_mixed_fibers(n, True),
        "every_collision_signature_decoded_exactly_in_this_finite_census": True,
        "finite_evidence_not_the_arbitrary_order_proof": True,
        "all_binary_fibers_classified_at_arbitrary_order": False,
    }


def formula_replay(n: int) -> dict:
    """Replay all nonbinary formulas, without enumerating the complete area-seven fiber."""
    validate_order(n)
    specs = expected_nonbinary_specs(n)
    hhh = sum(len(spec["members"]) == 3 and
              all(reading[0] == H for reading in spec["members"]) for spec in specs)
    sss = sum(all(reading[0] == S for reading in spec["members"]) for spec in specs)
    hht = sum({reading[0] for reading in spec["members"]} == {H, T} for spec in specs)
    hhhh = sum(len(spec["members"]) == 4 for spec in specs)
    require(len(specs) == nonbinary_count(n), (n, len(specs), nonbinary_count(n)))
    require((hhh, sss, hht, hhhh) ==
            (hhh_count(n), sss_count(n), int(n >= 9), int(n >= 12)), n)
    low = expected_low_mixed_specs(n)
    sizes = collections.Counter(len(spec["members"]) for spec in specs)
    return {
        "order": n, "arithmetic_nonbinary_key_count": len(specs),
        "HHH_key_count": hhh, "SSS_key_count": sss, "HHT_key_count": hht,
        "HHHH_key_count": hhhh,
        "nonbinary_fiber_size_histogram": {str(size): sizes[size] for size in sorted(sizes)},
        "low_mixed_binary_key_count": len(low),
        "arithmetic_maximum_fiber_size": maximum_fiber_size(n),
        "complete_area_seven_fiber_enumerated": False,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
        "total_key_count_computed": False,
    }


def representative_replay(n: int) -> dict:
    """Explicit actual words for every template mechanism at selected higher orders."""
    require(n in REPRESENTATIVE_REPLAY_ORDERS, n)
    specs = expected_nonbinary_specs(n)
    selected = [spec for spec in specs if
                spec["kind"].startswith(("S1_", "S2_", "HHT_", "H4_")) or
                spec["kind"].startswith("H3_terminal_three_runs_")]
    chains = [spec for spec in specs if spec["kind"].startswith("H3_chain_")]
    selected += ([chains[0], chains[-1]] if len(chains) > 1 else chains)
    for position in range(3):
        rows = [spec for spec in specs if
                spec["kind"].startswith(f"H3_terminal_four_runs_position_{position}_")]
        selected += ([rows[0], rows[-1]] if len(rows) > 1 else rows)
    selected = list({spec["signature"]: spec for spec in selected}.values())
    selected.sort(key=lambda spec: spec["signature"])
    strict = n <= 22
    nonbinary = [fiber_record(n, spec, strict) for spec in selected]
    low = [fiber_record(n, spec, strict) for spec in expected_low_mixed_specs(n)]
    for row in nonbinary + low:
        decoded = decode_area_seven_signature(n, row["descent_positions"])
        require([reading_json(reading) for reading in decoded] == row["readings"],
                (n, row["kind"]))
    return {
        "order": n, "arithmetic_nonbinary_key_count": nonbinary_count(n),
        "arithmetic_maximum_fiber_size": maximum_fiber_size(n),
        "selected_nonbinary_fibers": nonbinary,
        "all_six_low_mixed_binary_fibers": low,
        "selected_nonbinary_fiber_count": len(nonbinary),
        "strict_inverse_checked": strict,
        "complete_area_seven_fiber_enumerated": False,
        "all_nonbinary_fibers_entity_materialized": False,
        "high_order_replay_not_the_arbitrary_order_proof": True,
    }


def metadata() -> dict:
    return {
        "round": 219, "section": 225, "date": "2026-12-10",
        "title": "面积七非二元完整递降纤维与最大纤维四",
        "fixed_key": "K(D)=(area(D),Des(T(D))) restricted to area(D)=7",
        "independent_structure_source": (
            "Round-218 ten-family path classification, ordinary-support successors, "
            "distance-two/three block tokens, minimal/maximal zero rows, run-gap "
            "compositions, and terminal zero-row comparisons"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "old_formal_witnesses_modified": False,
        "github_uploaded": False, "update_package_created": False,
        "next_round_started": False, "tentative_packaging_round": 220,
        "round218_witness_sha256":
            "25cb5dbb8384b844856842341327c05c9be7d5fd585de8a76750e07db902a908",
        "independent_replay_scope": (
            "standard-library paths, area and descents, strict inverses, all ten "
            "readings, uniform Z/E formulas, signature decoder, every nonbinary "
            "template, six low-mixed pair mechanisms, and complete finite censuses"
        ),
    }


def arbitrary_order_theorem() -> dict:
    return {
        "uniform_signature_formulas": (
            "Write B(O)=O union {o+1:o in O,o<n-1} and "
            "C_L(h)={h} union ({h+L} if h+L<n else the empty set).  For Q, "
            "(Z,E)=(B(R),{2r+2:r in R,r<n-1}).  H, D and U have "
            "Z=B(O) union C_L(h) with L=2,3,4 and their respective ordinary "
            "sets O; E consists of 2o+2 for nonterminal o in O.  S has "
            "Z=B({e}) union C_2(h) union C_2(k) and E={2e+2} exactly when "
            "e<n-1.  These are equivalent to the general decoration formula: "
            "if h+L already belongs to the support it is a zero row for another "
            "reason, and otherwise it is the new nonterminal run successor.  "
            "For A(i,e), Z={i,...,min(i+3,n-1)} union {e} union "
            "({e+1} if e<n-1), while E={2i+4} union ({2e+2} if e<n-1).  "
            "V(e) has Z={n-3,n-1,e,e+1}, E={2e+2}; W(h) has "
            "Z={h,h+2,n-2,n-1}, E empty; T(S) has support R=S union "
            "{n-2,n-1}, Z=R union Q(R), E={2s+2:s in S}; the unique X has "
            "Z={n-3,n-2,n-1}, E={2n-2}.  Odd positions are recovered by "
            "deleting 2z+1 for z in Z from all initial odd positions."
        ),
        "parity_separation_and_injective_families": (
            "Q has six or seven even descents and is uniquely decoded by them, "
            "including appending n-1 in the six-even case.  H has three or four, "
            "T has exactly three, and all remaining families have at most two.  "
            "T is uniquely decoded by its three even descents.  V is unique from "
            "its only even descent; W and U are unique from min Z; X is unique.  "
            "A is also unique: one even descent forces its extra row to be n-1 "
            "and fixes i; with two even descents the only alternative interchanges "
            "the core and extra readings.  If e<i, their minima are e and e-1; "
            "if e>i+2, their minima are i and i+1.  Hence the alternative is "
            "impossible.  Thus no nonbinary fiber contains Q, two T, two A, or "
            "two copies of any of V,W,U,X."
        ),
        "single_token_lemma": (
            "Fix O and compare Z=B(O) union C_L(h).  If one token adds two new "
            "elements, the common union fixes that token.  If it adds one new "
            "element x, then h=x or h=x-L, so there are at most two starts.  "
            "Consequently three colliding starts can occur only in the common "
            "class C_L(h) subset B(O), where every start gives Z=B(O).  This "
            "proves the nonbinary dichotomy without listing binary collisions."
        ),
        "H_common_class_and_run_gap_classification": (
            "For H, even descents fix all four ordinary singles O, including "
            "terminal membership n-1.  A common-class start h must lie in "
            "B(O) minus O.  Legality excludes h,h+1 from O, so h-1 ends an "
            "O-run.  For h<=n-3, h+2 cannot be a new run successor and hence "
            "must belong to O.  Internal candidates are therefore exactly gaps "
            "with two empty rows between consecutive O-runs.  There is one "
            "terminal candidate h=n-2 exactly when the last O-run ends at n-3 "
            "and n-2,n-1 are absent from O.  Each run contributes at most one "
            "candidate, so |C(O)|<=4.  Three candidates occur only as follows: "
            "(i) O={a,a+3,a+6,a+9}, n>=a+10, n!=a+12, with starts "
            "a+1,a+4,a+7; (ii) three runs of lengths (2,1,1), (1,2,1), or "
            "(1,1,2), two internal exact gaps and the terminal candidate, with "
            "a=n-10 and the three displayed O sets; (iii) four singleton runs, "
            "last row n-3, exactly two internal gaps equal to 3 and the third "
            "gap d in {2,4,5,...}.  In (iii), each choice of the nonexact gap "
            "position has indicator(n>=11)+max(0,n-12) possibilities.  Four "
            "candidates require four singleton runs, three exact gaps and the "
            "terminal candidate, hence uniquely O={a,a+3,a+6,a+9}, a=n-12, "
            "with starts a+1,a+4,a+7,a+10.  Therefore N_HHH=0 for n<10, 4 at "
            "n=10, 8 at n=11, and 4n-40 for n>=12; N_HHHH=1 for n>=12 and "
            "zero otherwise.  Noncommon H fibers have at most two members."
        ),
        "H_T_gap_three_lemma": (
            "If a T reading meets H, its three singles R and the H ordinary set "
            "O=R union {n-1} are fixed by the even descents.  Cancelling "
            "B(R) and the terminal zero row reduces equality to comparing the H "
            "token with the additional terminal row n-2.  If max R<n-3, the "
            "only possible start is n-4, so at most one H member.  If max R=n-3, "
            "the terminal H start n-2 is illegal because n-1 belongs to O; every "
            "H member instead corresponds exactly to a gap of three between "
            "consecutive rows of R, with start left+1=right-2.  Three rows have "
            "only two such gaps, and both occur exactly for R={a,a+3,a+6}, "
            "a=n-9.  This gives the unique HHT fiber with H starts a+1,a+4 and "
            "ordinary rows a,a+3,a+6,n-1.  It exists exactly for n>=9.  Other "
            "H--T collisions may be binary; no claim that this is the only H--T "
            "binary template is made."
        ),
        "S_two_token_classification": (
            "Even descents fix e, including e=n-1 in the zero-even case.  Put "
            "B=B({e}) and compare unions B union C_2(h) union C_2(k), where "
            "h+2<=k.  If every first start is left of e, min Z fixes h; if one "
            "is left and another right, the minima differ.  Fixing either token "
            "leaves a one-token comparison, and the four-point base admits at "
            "most two completions.  Thus three members require e<h for every "
            "member, hence e<=n-6 and max Z>e+1.  The largest token row fixes "
            "k unless max Z=n-2, when the only possibilities are k=n-4 and "
            "k=n-2.  Three members need both.  Comparing the terminal token "
            "{n-2} with the nonterminal token {n-4,n-2} forces a terminal-first "
            "start n-4 or n-6.  The first alternative gives e=n-7 and the three "
            "(h,k) pairs (a,a+2),(a,a+4),(a+2,a+4), a=n-6.  The second gives "
            "either only a binary fiber, or e=n-9 and the three pairs "
            "(a,a+4),(a+2,a+4),(a+2,a+6), a=n-8.  These are respectively S1 "
            "for n>=7 and S2 for n>=9.  There are no other SSS fibers and no "
            "S fiber of size four.  Their common signatures contain no n-1 zero "
            "row, whereas every possible one-even other-family candidate has "
            "such a row, so both triples are pure S."
        ),
        "low_family_mixed_collision_table": (
            "Direct parity and zero-row comparisons give the complete mixed "
            "table below the H/T range.  U is isolated: its at most two zero "
            "rows cannot equal the three or more rows of terminal S or W.  X is "
            "isolated: its even descent 2n-2 is unavailable to legal one-even A "
            "or V, would force S to have e=n-1, and forces D to have ordinary "
            "rows n-2,n-1, whose token comparison is incompatible with Z_X.  "
            "V meets only S(e=n-6;h=n-5,k=n-3) and D(h=n-6;O={n-7,n-1}); "
            "A never meets V or S.  W meets only S(h=n-6,k=n-4,e=n-1).  "
            "A meets D in exactly two ways: A(n-3,n-7) with "
            "D(n-6;{n-7,n-2}), and A(n-6,n-7) with D(n-3;{n-7,n-5}).  "
            "D meets S only as D(n-6;{n-9,n-1}) with S(n-8,n-3;n-9).  "
            "The displayed minima, forced n-1/n-2 rows, and one-token "
            "comparisons prove uniqueness of the other member in every mixed "
            "pair.  Hence no DD or SS pair can absorb a third low-family path. "
            "D itself has only two ordinary rows, so its common class has at "
            "most two starts; therefore no DDD fiber exists."
        ),
        "nonbinary_classification_and_exact_maximum": (
            "Every area-seven signature fiber has at most four paths.  Its size "
            "is at least three exactly for the explicit HHH, HHHH, SSS and HHT "
            "templates above.  The total number N_{>=3}(n) is 0 for n<7, 1 for "
            "n=7,8, 3 for n=9, 7 for n=10, 11 for n=11, and 4n-36 for n>=12.  "
            "The exact maximum area-seven fiber size is 0 for n=1,2, 1 for "
            "n=3,4,5, 2 for n=6, 3 for n=7,...,11, and 4 for every n>=12.  "
            "The uniform bound and all cases n>=6 follow from the symbolic proof "
            "and displayed templates; the three fixed orders n=3,4,5 use their "
            "complete finite censuses to exclude binary fibers.  Existence at six "
            "comes from SV/SW and at higher ranges from the nonbinary templates."
        ),
        "scope_boundary": (
            "This is a complete arbitrary-order classification only of fibers of "
            "size at least three, together with the low-family mixed pairs needed "
            "for its proof.  It does not classify all H-H, S-S, D-D, H-T or other "
            "binary fibers and gives no total area-seven key-count or key-deficit "
            "formula.  It constructs no natural area partner, actual individual "
            "second exponent, arbitrary-order saved target, or target decomposition."
        ),
        "finite_replay_promoted_to_arbitrary_order_proof": False,
        "all_binary_fibers_classified": False,
        "total_key_count_formula_claimed": False,
        "round217_lower_bound_changed": False,
        "original_problem_solved": False,
    }


def build_analysis() -> dict:
    finite = [complete_census(n) for n in COMPLETE_CENSUS_ORDERS]
    formulas = [formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    representatives = [representative_replay(n) for n in REPRESENTATIVE_REPLAY_ORDERS]
    require(sum(row["complete_area_seven_actual_path_count"] for row in finite) == 75102,
            "finite path total")
    require(sum(row["finite_collision_key_count"] for row in finite) == 3446,
            "finite collision-key total")
    require(sum(row["finite_nonbinary_key_count"] for row in finite) == 123,
            "finite nonbinary-key total")
    require(sum(row["finite_low_mixed_binary_key_count"] for row in finite) == 60,
            "finite low-mixed-key total")
    require(sum(len(row["nonbinary_fibers"]) for row in finite) == 123,
            "finite retained nonbinary-fiber total")
    require([row["arithmetic_nonbinary_key_count"] for row in formulas[:16]] ==
            [EXPECTED_NONBINARY_COUNTS[n] for n in range(1, 17)],
            "formula/nonbinary finite-count mismatch")
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "complete_finite_censuses": finite,
        "closed_form_nonbinary_replays": formulas,
        "higher_order_representative_replays": representatives,
        "summary": {
            "arbitrary_order_nonbinary_classification_proved": True,
            "arbitrary_order_maximum_fiber_size_proved": True,
            "nonbinary_key_count_formula": (
                "0 (n<7); 1 (n=7,8); 3 (n=9); 7 (n=10); 11 (n=11); "
                "4n-36 (n>=12)"
            ),
            "HHH_key_count_formula": "0 (n<10); 4 (n=10); 8 (n=11); 4n-40 (n>=12)",
            "SSS_key_count_formula": "0 (n<7); 1 (n=7,8); 2 (n>=9)",
            "HHT_key_count_formula": "1 exactly for n>=9",
            "HHHH_key_count_formula": "1 exactly for n>=12",
            "exact_maximum_fiber_size": (
                "0 (n=1,2); 1 (n=3,4,5); 2 (n=6); 3 (7<=n<=11); 4 (n>=12)"
            ),
            "complete_census_order_range": [1, 16],
            "complete_census_path_total": 75102,
            "finite_collision_key_total": 3446,
            "finite_nonbinary_key_total": 123,
            "finite_nonbinary_path_total": sum(
                sum(fiber["fiber_size"] for fiber in row["nonbinary_fibers"])
                for row in finite),
            "finite_low_mixed_binary_key_total": 60,
            "formula_replay_count": len(formulas),
            "higher_order_representative_replay_count": len(representatives),
            "higher_order_selected_nonbinary_fiber_total": sum(
                row["selected_nonbinary_fiber_count"] for row in representatives),
            "arbitrary_order_all_binary_collisions_classified": False,
            "arbitrary_order_total_key_count_formula_claimed": False,
            "round217_lower_bound_changed": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_constructed": False,
            "arbitrary_order_actual_saved_target_constructed": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_proof": (
                "The Z/E formulas, parity separation, single-token lemma, H run-gap "
                "classification, H-T gap-three lemma, S minimal/maximal-token "
                "classification, and low mixed table prove the nonbinary "
                "classification and uniform four-path bound without a finite "
                "census premise.  Only the exact singleton maxima at the three "
                "fixed orders n=3,4,5 use complete finite binary exclusion; "
                "candidate decoder assertions never replace the symbolic proof."
            ),
            "finite_computation": (
                "Orders one through sixteen enumerate all 75102 area-seven paths, "
                "decode every collision signature, and compare all 123 nonbinary "
                "keys and 60 low mixed binary keys with the templates.  These are "
                "finite checks only; binary collision totals are retained from the "
                "same census but no arbitrary-order binary count is inferred."
            ),
            "formula_and_high_order_replay": (
                "All template counts and distinct signatures are replayed through "
                "order twenty-five and at orders fifty, one hundred, and one "
                "thousand.  Selected higher-order actual words and strict inverses "
                "do not entity-materialize all linearly many nonbinary fibers or "
                "the much larger complete area-seven fiber."
            ),
            "original_problem": (
                "The maximum-fiber theorem measures information loss of this fixed "
                "key at area seven only.  It neither constructs nor excludes a "
                "natural area partner elsewhere; the original problem remains open."
            ),
        },
    }
# ROUND219_SHARED_BODY_END


def validate_against_round218() -> None:
    require(base.metadata()["round"] == 218, "Round-218 predecessor mismatch")
    base.validate_against_round217()
    require({n: base.EXPECTED_PATH_COUNTS[n] for n in COMPLETE_CENSUS_ORDERS} ==
            EXPECTED_PATH_COUNTS, "Round-218 finite path counts changed")
    require(sum(EXPECTED_PATH_COUNTS.values()) == 75102, "Round-218 path total")


def write_new(result: dict, path: Path = DEFAULT_WITNESS) -> None:
    require(not path.exists(), f"refusing to overwrite formal witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), path)
    validate_against_round218()
    rebuilt = build_analysis()
    require(rebuilt == result and canonical_bytes(rebuilt) == raw, path)
    return {"round": result["metadata"]["round"], "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(), "verified": True}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--write-new", action="store_true")
    arguments = parser.parse_args(argv)
    if arguments.verify:
        print(json.dumps(verify_witness(), ensure_ascii=False, sort_keys=True))
        return 0
    validate_against_round218()
    result = build_analysis()
    if arguments.write_new:
        write_new(result)
    else:
        sys.stdout.buffer.write(canonical_bytes(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
