#!/usr/bin/env python3
"""Round 220: arbitrary-order classification of every area-seven signature fiber.

The Round-218 ten-family reading formulas and the Round-219 nonbinary theorem are
reused without modification.  Run-gap, token-difference and terminal-legality
arguments classify all remaining HH, SS, DD and HT binary fibers.  Together with
the six low mixed pairs this gives exact binary, collision, key-deficit and total
key counts for every order.  No saved target or solver is used.
"""
from __future__ import annotations

import argparse
import collections
import functools
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from . import area_seven_descent_set_nonbinary as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "area-seven-descent-set-all-fibers.json"
base = previous.base
VerificationError = base.VerificationError
require = base.require
canonical_bytes = base.canonical_bytes
validate_order = base.validate_order
record_from_reading = base.record_from_reading
reading_from_losses = base.reading_from_losses
area_seven_loss_partitions = base.area_seven_loss_partitions
area_seven_path_count = base.area_seven_path_count
staircase = base.staircase

Q = previous.Q
H = previous.H
S = previous.S
D = previous.D
T = previous.T
heavy_reading = previous.heavy_reading
separated_reading = previous.separated_reading
signature_from_reading = previous.signature_from_reading
word_from_reading = previous.word_from_reading
reading_json = previous.reading_json
r219_expected_nonbinary_specs = previous.expected_nonbinary_specs
r219_expected_low_mixed_specs = previous.expected_low_mixed_specs
r219_decode_area_seven_signature = previous.decode_area_seven_signature
r219_fiber_record = previous.fiber_record
r219_fiber_projection = previous.fiber_projection
r219_nonbinary_count = previous.nonbinary_count
r219_hhh_count = previous.hhh_count
r219_maximum_fiber_size = previous.maximum_fiber_size

# ROUND220_SHARED_BODY_START
ROUND220_COMPLETE_CENSUS_ORDERS = tuple(range(1, 17))
ROUND220_FORMULA_REPLAY_ORDERS = tuple(range(1, 26)) + (50, 100, 1000)
ROUND220_REPRESENTATIVE_ORDERS = tuple(range(17, 23)) + (50, 1000)
EXPECTED_PATH_COUNTS = {
    1: 0, 2: 0, 3: 1, 4: 6, 5: 20, 6: 55, 7: 134, 8: 299,
    9: 622, 10: 1220, 11: 2275, 12: 4060, 13: 6972, 14: 11573,
    15: 18640, 16: 29225,
}
EXPECTED_BINARY_COUNTS = (
    0, 0, 0, 0, 0, 2, 11, 32, 63, 105, 170, 268, 391, 549, 746, 986,
)
EXPECTED_COLLISION_COUNTS = (
    0, 0, 0, 0, 0, 2, 12, 33, 66, 112, 181, 280, 407, 569, 770, 1014,
)
EXPECTED_KEY_COUNTS = (
    0, 0, 1, 6, 20, 53, 121, 265, 553, 1101, 2083, 3767,
    6548, 10983, 17845, 28182,
)
EXPECTED_MAXIMUM_FIBERS = (0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4)


def _binary_spec(n: int, kind: str, members) -> dict:
    """Validate one actual two-path fiber and retain its proof-template label."""
    members = tuple(sorted(members))
    require(len(members) == 2 and len(set(members)) == 2, (n, kind, members))
    signatures = {signature_from_reading(n, reading) for reading in members}
    require(len(signatures) == 1, (n, kind, members, signatures))
    signature = next(iter(signatures))
    words = {word_from_reading(n, reading) for reading in members}
    require(len(words) == 2, (n, kind, members))
    return {"kind": kind, "signature": signature, "members": members}


def _hht_ordinary(n: int) -> tuple[int, int, int, int] | None:
    if n < 9:
        return None
    a = n - 9
    return a, a + 3, a + 6, n - 1


def _hh_specs(n: int) -> list[dict]:
    """All H--H pairs, separated into common and noncommon token classes."""
    result = []
    hht_ordinary = _hht_ordinary(n)
    for ordinary_tuple in itertools.combinations(range(n), 4):
        ordinary = tuple(ordinary_tuple)
        common_starts = [left + 1 for left, right in zip(ordinary, ordinary[1:])
                         if right - left == 3]
        if ordinary[-1] == n - 3:
            common_starts.append(n - 2)
        if len(common_starts) == 2 and ordinary != hht_ordinary:
            result.append(_binary_spec(
                n, f"HH_common_O_{'_'.join(map(str, ordinary))}",
                [heavy_reading(h, ordinary) for h in common_starts]))
        for left, right in zip(ordinary, ordinary[1:]):
            if right - left == 5:
                result.append(_binary_spec(
                    n, f"HH_internal_gap5_O_{'_'.join(map(str, ordinary))}",
                    [heavy_reading(left + 1, ordinary),
                     heavy_reading(left + 3, ordinary)]))
        if ordinary[-1] == n - 5:
            result.append(_binary_spec(
                n, f"HH_terminal_gap5_O_{'_'.join(map(str, ordinary))}",
                [heavy_reading(n - 4, ordinary), heavy_reading(n - 2, ordinary)]))
    return result


def _ss_specs(n: int) -> list[dict]:
    """The five SS pair mechanisms, deleting the two SSS subpairs in B and C."""
    result = []

    def add(kind, first, second):
        result.append(_binary_spec(n, kind, [first, second]))

    # A: the right endpoint of the second block supplies the unique new row.
    for a in range(max(0, n - 6)):
        add(f"SS_A_left_overlap_at_{a}",
            separated_reading(a, a + 2, a + 6),
            separated_reading(a, a + 4, a + 6))

    # B: different first blocks e+1/e+3, one common second block e+5.
    for extra in range(max(0, n - 6)):
        if extra in (n - 7, n - 9):
            continue
        add(f"SS_B_right_first_overlap_extra_{extra}",
            separated_reading(extra + 1, extra + 5, extra),
            separated_reading(extra + 3, extra + 5, extra))

    # C: common first block n-6, overlapping terminal second blocks.
    for extra in range(max(0, n - 6)):
        if extra in (n - 7, n - 9):
            continue
        add(f"SS_C_terminal_second_overlap_extra_{extra}",
            separated_reading(n - 6, n - 4, extra),
            separated_reading(n - 6, n - 2, extra))

    # D: the extra singleton is n-5, forcing the same terminal second overlap.
    if n >= 6:
        extra = n - 5
        for h in range(max(0, n - 6)):
            add(f"SS_D_terminal_extra_first_{h}",
                separated_reading(h, n - 4, extra),
                separated_reading(h, n - 2, extra))

    # E: the unique two-token common class.
    if n >= 7:
        add("SS_E_terminal_common_class",
            separated_reading(n - 7, n - 5, n - 3),
            separated_reading(n - 7, n - 2, n - 3))
    return result


def _dd_specs(n: int) -> list[dict]:
    """One common class, internal gap seven, and terminal gap seven."""
    result = []
    if n >= 8:
        ordinary = (n - 8, n - 4)
        result.append(_binary_spec(
            n, "DD_common", [(D, (n - 7, *ordinary)), (D, (n - 3, *ordinary))]))
        for a in range(n - 7):
            ordinary = (a, a + 7)
            result.append(_binary_spec(
                n, f"DD_internal_gap7_at_{a}",
                [(D, (a + 1, *ordinary)), (D, (a + 4, *ordinary))]))
            ordinary = (a, n - 7)
            result.append(_binary_spec(
                n, f"DD_terminal_gap7_other_{a}",
                [(D, (n - 6, *ordinary)), (D, (n - 3, *ordinary))]))
    return result


def _ht_specs(n: int) -> list[dict]:
    """All H--T binary pairs, excluding the two H members of the unique HHT triple."""
    result = []

    def add(kind, t_reading, h_start):
        ordinary = (*t_reading[1], n - 1)
        result.append(_binary_spec(n, kind, [t_reading, heavy_reading(h_start, ordinary)]))

    # A: max R=n-5 and the terminal zero row n-2 is the H token start n-4.
    if n >= 5:
        for first, second in itertools.combinations(range(max(0, n - 5)), 2):
            rows = (first, second, n - 5)
            add(f"HT_A_terminal_start_R_{'_'.join(map(str, rows))}",
                (T, rows), n - 4)
    if n >= 7:
        # B and C: exactly one gap three in R; a=n-9 is the HHT triple.
        for a in range(n - 6):
            if a == n - 9:
                continue
            rows = (a, a + 3, n - 3)
            add(f"HT_B_left_gap3_at_{a}", (T, rows), a + 1)
            rows = (a, n - 6, n - 3)
            add(f"HT_C_right_gap3_other_{a}", (T, rows), n - 5)
    return result


@functools.lru_cache(maxsize=None)
def expected_binary_specs(n: int) -> list[dict]:
    """The proved exhaustive list of all area-seven fibers of size exactly two."""
    validate_order(n)
    result = _hh_specs(n) + _ss_specs(n) + _dd_specs(n) + _ht_specs(n)
    result.extend(r219_expected_low_mixed_specs(n))
    result.sort(key=lambda row: row["signature"])
    signatures = [row["signature"] for row in result]
    require(len(set(signatures)) == len(signatures),
            (n, "duplicate binary templates", len(signatures)))
    nonbinary_signatures = {row["signature"] for row in r219_expected_nonbinary_specs(n)}
    require(not nonbinary_signatures.intersection(signatures),
            (n, "binary/nonbinary template overlap"))
    require(len(result) == binary_key_count(n),
            (n, len(result), binary_key_count(n)))
    return result


@functools.lru_cache(maxsize=None)
def expected_collision_specs(n: int) -> list[dict]:
    """All binary and nonbinary templates, disjoint and sorted by full signature."""
    result = expected_binary_specs(n) + r219_expected_nonbinary_specs(n)
    result.sort(key=lambda row: row["signature"])
    require(len({row["signature"] for row in result}) == len(result), n)
    return result


def hh_noncommon_count(n: int) -> int:
    validate_order(n)
    if n < 8:
        return 0
    return 2 * (n - 5) * (n - 6) * (n - 7) // 3


def hh_marked_candidate_pair_count(n: int) -> int:
    """All pairs of common H starts, including pairs inside larger fibers."""
    validate_order(n)
    return 3 * max(n - 6, 0) * max(n - 7, 0)


def hh_common_binary_count(n: int) -> int:
    validate_order(n)
    return (hh_marked_candidate_pair_count(n)
            - 3 * r219_hhh_count(n) - 6 * int(n >= 12) - int(n >= 9))


def hh_binary_count(n: int) -> int:
    return hh_noncommon_count(n) + hh_common_binary_count(n)


def ss_binary_count(n: int) -> int:
    validate_order(n)
    return 4 * max(n - 6, 0) - int(n >= 7) - 2 * int(n >= 9)


def dd_binary_count(n: int) -> int:
    validate_order(n)
    return 2 * n - 13 if n >= 8 else 0


def ht_binary_count(n: int) -> int:
    validate_order(n)
    return (math.comb(n - 5, 2) if n >= 7 else 0) + 2 * max(n - 6, 0) - 2 * int(n >= 9)


def low_mixed_binary_count(n: int) -> int:
    validate_order(n)
    if n < 6:
        return 0
    if n == 6:
        return 2
    if n in (7, 8):
        return 5
    return 6


def binary_key_count(n: int) -> int:
    """Exact number of area-seven two-path fibers, for every n>=1."""
    validate_order(n)
    return (hh_binary_count(n) + ss_binary_count(n) + dd_binary_count(n)
            + ht_binary_count(n) + low_mixed_binary_count(n))


def collision_key_count(n: int) -> int:
    return binary_key_count(n) + r219_nonbinary_count(n)


def key_deficit(n: int) -> int:
    """Paths minus distinct keys: binary loses one, triples two, the quadruple three."""
    return binary_key_count(n) + 2 * r219_nonbinary_count(n) + int(n >= 12)


def total_key_count(n: int) -> int:
    """Exact number of distinct (area,Des) keys on the area-seven path set."""
    return area_seven_path_count(n) - key_deficit(n)


def _finite_count_checks(n: int) -> None:
    if n <= 16:
        index = n - 1
        require(binary_key_count(n) == EXPECTED_BINARY_COUNTS[index], n)
        require(collision_key_count(n) == EXPECTED_COLLISION_COUNTS[index], n)
        require(total_key_count(n) == EXPECTED_KEY_COUNTS[index], n)


def _binary_family_counts_from_specs(specs) -> dict:
    result = {"HH": 0, "SS": 0, "DD": 0, "HT": 0, "low_mixed": 0}
    for spec in specs:
        kind = spec["kind"]
        if kind.startswith("HH_"):
            result["HH"] += 1
        elif kind.startswith("SS_"):
            result["SS"] += 1
        elif kind.startswith("DD_"):
            result["DD"] += 1
        elif kind.startswith("HT_"):
            result["HT"] += 1
        else:
            require(kind in ("SV", "SW", "AD_terminal_core", "AD_terminal_221", "DV", "DS"),
                    spec)
            result["low_mixed"] += 1
    return result


@functools.lru_cache(maxsize=None)
def complete_census(n: int) -> dict:
    """A complete finite path census, kept strictly separate from the proof."""
    require(n in ROUND220_COMPLETE_CENSUS_ORDERS, n)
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
    require(path_count == EXPECTED_PATH_COUNTS[n] == area_seven_path_count(n), n)
    collisions = {signature: sorted(members) for signature, members in fibers.items()
                  if len(members) >= 2}
    for signature, members in collisions.items():
        require(r219_decode_area_seven_signature(n, list(signature)) == members,
                (n, signature, members))

    expected = expected_collision_specs(n)
    expected_by_signature = {spec["signature"]: spec for spec in expected}
    require(set(collisions) == set(expected_by_signature), n)
    for signature, members in collisions.items():
        require(list(expected_by_signature[signature]["members"]) == members,
                (n, signature, members))
    actual_binary = {signature: members for signature, members in collisions.items()
                     if len(members) == 2}
    require(set(actual_binary) == {row["signature"] for row in expected_binary_specs(n)}, n)
    actual_nonbinary = {signature: members for signature, members in collisions.items()
                        if len(members) >= 3}
    require(set(actual_nonbinary) ==
            {row["signature"] for row in r219_expected_nonbinary_specs(n)}, n)

    sizes = collections.Counter(len(members) for members in fibers.values())
    maximum = max(sizes, default=0)
    require(maximum == EXPECTED_MAXIMUM_FIBERS[n - 1] == r219_maximum_fiber_size(n), n)
    require(len(fibers) == total_key_count(n), n)
    require(len(collisions) == collision_key_count(n), n)
    require(path_count - len(fibers) == key_deficit(n), n)
    binary_fibers = [r219_fiber_record(n, spec, True) for spec in expected_binary_specs(n)]
    return {
        "order": n,
        "complete_area_seven_actual_path_count": path_count,
        "complete_area_seven_key_count_in_this_finite_census": len(fibers),
        "finite_binary_key_count": len(actual_binary),
        "finite_nonbinary_key_count": len(actual_nonbinary),
        "finite_collision_key_count": len(collisions),
        "finite_key_deficit": path_count - len(fibers),
        "finite_fiber_size_histogram": {str(size): sizes[size] for size in sorted(sizes)},
        "finite_maximum_fiber_size": maximum,
        "binary_family_counts": _binary_family_counts_from_specs(expected_binary_specs(n)),
        "binary_fibers": binary_fibers,
        "nonbinary_fibers": [r219_fiber_record(n, spec, True)
                             for spec in r219_expected_nonbinary_specs(n)],
        "every_collision_signature_decoded_exactly_in_this_finite_census": True,
        "every_collision_fiber_matched_to_exactly_one_template": True,
        "finite_evidence_not_the_arbitrary_order_proof": True,
        "all_binary_fibers_classified_at_arbitrary_order": True,
    }


def formula_replay(n: int) -> dict:
    """Replay every closed form; entity-materialize templates only through order 25."""
    validate_order(n)
    _finite_count_checks(n)
    hh = hh_binary_count(n)
    ss = ss_binary_count(n)
    dd = dd_binary_count(n)
    ht = ht_binary_count(n)
    low = low_mixed_binary_count(n)
    binary = binary_key_count(n)
    nonbinary = r219_nonbinary_count(n)
    collision = collision_key_count(n)
    deficit = key_deficit(n)
    keys = total_key_count(n)
    if n >= 8:
        require(hh_noncommon_count(n) ==
                (n - 5) * math.comb(n - 6, 2) + math.comb(n - 5, 3), n)
    if n >= 12:
        require(6 * binary == 4 * n**3 - 51 * n**2 + 137 * n + 396, n)
        require(6 * collision == 4 * n**3 - 51 * n**2 + 161 * n + 180, n)
        require(6 * deficit == 4 * n**3 - 51 * n**2 + 185 * n - 30, n)
    materialized = n <= 25
    family_counts = None
    if materialized:
        specs = expected_binary_specs(n)
        family_counts = _binary_family_counts_from_specs(specs)
        require(family_counts == {"HH": hh, "SS": ss, "DD": dd, "HT": ht,
                                  "low_mixed": low}, (n, family_counts))
        require(len(expected_collision_specs(n)) == collision, n)
    return {
        "order": n,
        "arithmetic_path_count": area_seven_path_count(n),
        "HH_binary_key_count": hh,
        "HH_common_binary_key_count": hh_common_binary_count(n),
        "HH_noncommon_binary_key_count": hh_noncommon_count(n),
        "HH_marked_common_candidate_pair_count": hh_marked_candidate_pair_count(n),
        "SS_binary_key_count": ss,
        "DD_binary_key_count": dd,
        "HT_binary_key_count": ht,
        "low_mixed_binary_key_count": low,
        "arithmetic_binary_key_count": binary,
        "arithmetic_nonbinary_key_count": nonbinary,
        "arithmetic_collision_key_count": collision,
        "arithmetic_key_deficit": deficit,
        "arithmetic_total_key_count": keys,
        "binary_templates_entity_materialized": materialized,
        "materialized_binary_family_counts": family_counts,
        "complete_area_seven_fiber_enumerated": False,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
        "total_key_count_computed": True,
    }


def _first_last(values):
    values = list(values)
    if not values:
        return []
    return values[:1] + (values[-1:] if len(values) > 1 else [])


def representative_binary_specs(n: int) -> list[dict]:
    """Selected representatives of every binary mechanism, without cubic materialization."""
    require(n in ROUND220_REPRESENTATIVE_ORDERS, n)
    result = []

    def add(kind, members):
        result.append(_binary_spec(n, kind, members))

    # HH: both common variants, internal gap five, and terminal gap five.
    a = 1 if n == 9 else 0
    ordinary = (a, a + 3, a + 6, n - 1)
    starts = [left + 1 for left, right in zip(ordinary, ordinary[1:]) if right - left == 3]
    if ordinary[-1] == n - 3:
        starts.append(n - 2)
    require(len(starts) == 2 and ordinary != _hht_ordinary(n), (n, ordinary, starts))
    add(f"HH_common_O_{'_'.join(map(str, ordinary))}",
        [heavy_reading(h, ordinary) for h in starts])
    ordinary = (0, 3, n - 4, n - 3)
    starts = [left + 1 for left, right in zip(ordinary, ordinary[1:]) if right - left == 3]
    if ordinary[-1] == n - 3:
        starts.append(n - 2)
    require(len(starts) == 2 and ordinary != _hht_ordinary(n), (n, ordinary, starts))
    add(f"HH_common_O_{'_'.join(map(str, ordinary))}",
        [heavy_reading(h, ordinary) for h in starts])
    ordinary = (0, 5, n - 2, n - 1)
    add(f"HH_internal_gap5_O_{'_'.join(map(str, ordinary))}",
        [heavy_reading(1, ordinary), heavy_reading(3, ordinary)])
    ordinary = (0, 1, 2, n - 5)
    add(f"HH_terminal_gap5_O_{'_'.join(map(str, ordinary))}",
        [heavy_reading(n - 4, ordinary), heavy_reading(n - 2, ordinary)])

    # SS: first and last representative of each parametrized family, plus E.
    for a in _first_last(range(n - 6)):
        add(f"SS_A_left_overlap_at_{a}",
            [separated_reading(a, a + 2, a + 6),
             separated_reading(a, a + 4, a + 6)])
    valid_extras = [e for e in range(n - 6) if e not in (n - 7, n - 9)]
    for extra in _first_last(valid_extras):
        add(f"SS_B_right_first_overlap_extra_{extra}",
            [separated_reading(extra + 1, extra + 5, extra),
             separated_reading(extra + 3, extra + 5, extra)])
        add(f"SS_C_terminal_second_overlap_extra_{extra}",
            [separated_reading(n - 6, n - 4, extra),
             separated_reading(n - 6, n - 2, extra)])
    for h in _first_last(range(n - 6)):
        add(f"SS_D_terminal_extra_first_{h}",
            [separated_reading(h, n - 4, n - 5),
             separated_reading(h, n - 2, n - 5)])
    add("SS_E_terminal_common_class",
        [separated_reading(n - 7, n - 5, n - 3),
         separated_reading(n - 7, n - 2, n - 3)])

    # DD: common, both ends of internal gap seven, both ends of terminal gap seven.
    ordinary = (n - 8, n - 4)
    add("DD_common", [(D, (n - 7, *ordinary)), (D, (n - 3, *ordinary))])
    for a in _first_last(range(n - 7)):
        ordinary = (a, a + 7)
        add(f"DD_internal_gap7_at_{a}",
            [(D, (a + 1, *ordinary)), (D, (a + 4, *ordinary))])
        ordinary = (a, n - 7)
        add(f"DD_terminal_gap7_other_{a}",
            [(D, (n - 6, *ordinary)), (D, (n - 3, *ordinary))])

    # HT: terminal-start A and the first/last legal left/right gap-three pairs.
    pairs = list(itertools.combinations(range(n - 5), 2))
    for first, second in _first_last(pairs):
        rows = (first, second, n - 5)
        add(f"HT_A_terminal_start_R_{'_'.join(map(str, rows))}",
            [(T, rows), heavy_reading(n - 4, (*rows, n - 1))])
    legal_a = [a for a in range(n - 6) if a != n - 9]
    for a in _first_last(legal_a):
        rows = (a, a + 3, n - 3)
        add(f"HT_B_left_gap3_at_{a}",
            [(T, rows), heavy_reading(a + 1, (*rows, n - 1))])
        rows = (a, n - 6, n - 3)
        add(f"HT_C_right_gap3_other_{a}",
            [(T, rows), heavy_reading(n - 5, (*rows, n - 1))])

    result.extend(r219_expected_low_mixed_specs(n))
    unique = {spec["signature"]: spec for spec in result}
    require(len(unique) == len(result), (n, "duplicate representatives"))
    result = list(unique.values())
    result.sort(key=lambda row: row["signature"])
    return result


def representative_replay(n: int) -> dict:
    """Actual path words for selected high-order binary representatives."""
    require(n in ROUND220_REPRESENTATIVE_ORDERS, n)
    specs = representative_binary_specs(n)
    strict = n <= 22
    fibers = [r219_fiber_record(n, spec, strict) for spec in specs]
    if strict:
        for row in fibers:
            decoded = r219_decode_area_seven_signature(n, row["descent_positions"])
            require([reading_json(reading) for reading in decoded] == row["readings"],
                    (n, row["kind"]))
    return {
        "order": n,
        "arithmetic_binary_key_count": binary_key_count(n),
        "arithmetic_collision_key_count": collision_key_count(n),
        "arithmetic_total_key_count": total_key_count(n),
        "selected_binary_fibers": fibers,
        "selected_binary_fiber_count": len(fibers),
        "selected_mechanism_counts": _binary_family_counts_from_specs(specs),
        "strict_inverse_checked": strict,
        "full_decoder_checked_for_every_selected_fiber": strict,
        "complete_area_seven_fiber_enumerated": False,
        "all_binary_fibers_entity_materialized": False,
        "high_order_replay_not_the_arbitrary_order_proof": True,
    }


def metadata() -> dict:
    return {
        "round": 220, "section": 226, "date": "2026-12-10",
        "title": "面积七全部递降碰撞纤维与总键数",
        "fixed_key": "K(D)=(area(D),Des(T(D))) restricted to area(D)=7",
        "independent_structure_source": (
            "Round-218 ten-family path classification; Round-219 uniform Z/E "
            "signatures, nonbinary templates and six low mixed pairs; new "
            "run-gap, token-difference and terminal-legality classifications"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "old_formal_witnesses_modified": False,
        "github_uploaded": False, "update_package_created": False,
        "next_round_started": False, "tentative_packaging_round": 220,
        "round219_module_sha256":
            "0c0cfe2b044b5dfaa3e90945bd092824de9a92d6119d4e11b9c821ea2f6c585f",
        "independent_replay_scope": (
            "standard-library paths, area and descents, strict inverses, all ten "
            "readings, uniform Z/E formulas, every nonbinary and binary template, "
            "all collision decodings, complete finite censuses, exact count formulas, "
            "and selected higher-order actual path words"
        ),
    }


def arbitrary_order_theorem() -> dict:
    return {
        "complete_fiber_classification": (
            "For every n>=1, the area-seven signature fibers are exactly the "
            "singletons, the binary templates HH, SS-A...SS-E, DD-common/internal/"
            "terminal, HT-A/B/C and SV/SW/AD-I/AD-II/DV/DS, and the Round-219 "
            "HHH, HHHH, S1, S2 and HHT templates.  Q,U,A,V,W,X have no same-family "
            "collision; the Round-219 parity and zero-row arguments exclude every "
            "mixed type not displayed.  The unique HHT triple is removed from the "
            "HH common pairs and from HT-B/HT-C, and S1/S2 subpairs are removed "
            "from SS-B/SS-C.  Every other collision fiber has exactly two members."
        ),
        "HH_token_classification": (
            "Even descents fix the four ordinary rows O.  Relative to B(O), two "
            "different legal C_2 starts either both belong to the common class, "
            "or have one new row x and starts x-2,x.  Common starts are exactly "
            "left+1 for an adjacent ordinary gap right-left=3, plus n-2 when "
            "max O=n-3.  A noncommon pair requires two empty rows on each side "
            "of x.  Internally this is exactly an adjacent ordinary gap five, "
            "with starts left+1,left+3.  Terminally it is exactly max O=n-5, "
            "with starts n-4,n-2.  The common pair with O={n-9,n-6,n-3,n-1} is "
            "not binary: its two H paths and the T path form the unique HHT triple."
        ),
        "HH_count_proof": (
            "Noncommon pairs split into those whose other two ordinary rows lie "
            "left of an internal gap-five pair and those with one ordinary row on "
            "each side.  Their number is (n-5)binom(n-6,2)+binom(n-5,3)= "
            "2(n-5)(n-6)(n-7)/3 for n>=8, and zero below eight.  The terminal "
            "gap-five count is the second binomial term.  If c(O) is the number "
            "of common candidates, summing binom(c(O),2) gives 3(n-6)(n-7) for "
            "n>=8.  Indeed, there are three unordered pairs of internal gap markers "
            "and three internal/terminal marker pairs.  For each fixed marker pair, "
            "the remaining start, nonmarked gaps and end slack form a composition "
            "with binom(n-6,2) solutions, so M=6binom(n-6,2)=3(n-6)(n-7).  "
            "Delete three marked pairs per "
            "HHH, six per HHHH, and the one HH subpair of HHT.  Thus N_HH= "
            "N_HH_noncommon+3(n-6)(n-7)-3N_HHH-6*1_{n>=12}-1_{n>=9}."
        ),
        "SS_fixed_first_token_table": (
            "Even descents fix the extra row e.  Put B=B({e}).  If two colliding "
            "S readings have the same first start h, legality and the one-token "
            "lemma leave exactly four possibilities.  A singleton-new-row pair "
            "with k=h+2 forces either e=h+6 (SS-A), or h+6=n (SS-C); the formal "
            "alternative e=h+5 is illegal because e lies in the second block.  "
            "A legal start k=e is impossible, while k=e+1 forces the terminal "
            "case e+5=n (SS-D).  In the common class, the only possible pair has "
            "e=h+4, e=n-3, h=n-7 and second starts n-5,n-2 (SS-E).  These are "
            "all same-first-start binary possibilities."
        ),
        "SS_different_first_token_proof": (
            "If e<h<h', equality of minima above B forces h=e+1 and h'=e+3.  "
            "The row e+5 must then occur in the first second-block token, so its "
            "start k is e+3 or e+5.  If k=e+3, the only possible different second "
            "start is terminal k'=e+5 with e+7=n, and a third legal reading "
            "(h,e+5) exists: this is an S1 subpair, not a binary fiber.  If k=e+5, "
            "equal second starts give SS-B.  A different second start forces "
            "k'=e+7 and e+9=n, and again a third legal reading (h',e+5) exists: "
            "this is an S2 subpair.  Hence every SS pair with different first "
            "starts is either SS-B or lies in S1/S2.  In SS-B and SS-C the raw "
            "ranges are e=0,...,n-7; delete e=n-7 (S1) and e=n-9 (S2)."
        ),
        "SS_count_proof": (
            "SS-A and SS-D each have n-6 pairs.  SS-B and SS-C each have raw "
            "count n-6, then lose one S1 subpair for n>=7 and one S2 subpair for "
            "n>=9.  SS-E has one pair for n>=7.  Therefore N_SS=4max(n-6,0)-"
            "1_{n>=7}-2*1_{n>=9}; equivalently 0 below seven, 3 at seven, 7 at "
            "eight, and 4n-27 for n>=9."
        ),
        "DD_token_classification_and_count": (
            "Even descents fix the two ordinary rows O.  The same one-token lemma "
            "with L=3 gives common candidates exactly for gap four, plus n-3 when "
            "max O=n-4.  The only common pair is O={n-8,n-4}, starts n-7,n-3.  "
            "A noncommon pair has starts x-3,x and two empty rows around x; "
            "internally this is O={a,a+7}, starts a+1,a+4.  Terminally max O=n-7 "
            "and starts n-6,n-3, with the other ordinary row a=0,...,n-8.  Hence "
            "N_DD=1+(n-7)+(n-7)=2n-13 for n>=8 and zero otherwise."
        ),
        "HT_classification_and_count": (
            "A T reading has three ordinary singles R; an H collision must have "
            "O=R union {n-1}.  After cancelling common zero rows, equality is a "
            "one-token comparison with the additional T row n-2.  If max R<n-3, "
            "only H start n-4 can occur, and legality plus coverage force max R=n-5; "
            "the other two rows are arbitrary below n-5, giving binom(n-5,2) pairs "
            "HT-A.  If max R=n-4 there is no legal solution.  If max R=n-3, H "
            "starts are exactly the gap-three positions of R.  One such gap gives "
            "HT-B or HT-C for a=0,...,n-7.  Two gaps occur only at a=n-9 and give "
            "the HHT triple, so delete two pairs when n>=9.  Thus N_HT="
            "binom(n-5,2)+2max(n-6,0)-2*1_{n>=9}, with out-of-range binomials zero."
        ),
        "total_key_count_and_deficit": (
            "Write B_7=N_HH+N_SS+N_DD+N_HT+N_low, where N_low is 0 below six, "
            "2 at six, 5 at seven and eight, and 6 from nine onward.  Let "
            "N_{>=3} be the Round-219 nonbinary key count.  Then C_7=B_7+N_{>=3}, "
            "Delta_7=P_7-K_7=B_7+2N_{>=3}+1_{n>=12}, because the unique "
            "quadruple contributes one further deficit beyond the triple term.  "
            "Consequently K_7=P_7-B_7-2N_{>=3}-1_{n>=12}.  For n>=12, "
            "B_7=2n^3/3-17n^2/2+137n/6+66, C_7=2n^3/3-17n^2/2+161n/6+30, "
            "and Delta_7=2n^3/3-17n^2/2+185n/6-5."
        ),
        "scope_boundary": (
            "This completes the fixed-key fiber classification and total key count "
            "at area seven only.  It does not classify other areas or general m, "
            "and constructs no natural area partner, actual individual second "
            "exponent, arbitrary-order saved target, or target decomposition.  "
            "The Round-217 construction lower bound is unchanged."
        ),
        "finite_replay_promoted_to_arbitrary_order_proof": False,
        "all_binary_fibers_classified": True,
        "all_collision_fibers_classified": True,
        "total_key_count_formula_claimed": True,
        "round217_lower_bound_changed": False,
        "original_problem_solved": False,
    }


def build_analysis() -> dict:
    finite = [complete_census(n) for n in ROUND220_COMPLETE_CENSUS_ORDERS]
    formulas = [formula_replay(n) for n in ROUND220_FORMULA_REPLAY_ORDERS]
    representatives = [representative_replay(n) for n in ROUND220_REPRESENTATIVE_ORDERS]
    require(sum(row["complete_area_seven_actual_path_count"] for row in finite) == 75102,
            "finite path total")
    require(sum(row["finite_binary_key_count"] for row in finite) == 3323,
            "finite binary-key total")
    require(sum(row["finite_nonbinary_key_count"] for row in finite) == 123,
            "finite nonbinary-key total")
    require(sum(row["finite_collision_key_count"] for row in finite) == 3446,
            "finite collision-key total")
    require(sum(row["binary_family_counts"]["low_mixed"] for row in finite) == 60,
            "finite low-mixed-key total")
    require(sum(len(row["binary_fibers"]) for row in finite) == 3323,
            "retained binary-fiber total")
    require([row["arithmetic_binary_key_count"] for row in formulas[:16]] ==
            list(EXPECTED_BINARY_COUNTS), "formula/binary finite-count mismatch")
    require([row["arithmetic_total_key_count"] for row in formulas[:16]] ==
            list(EXPECTED_KEY_COUNTS), "formula/key finite-count mismatch")
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "complete_finite_censuses": finite,
        "closed_form_all_key_replays": formulas,
        "higher_order_binary_representative_replays": representatives,
        "summary": {
            "arbitrary_order_all_binary_collisions_classified": True,
            "arbitrary_order_all_collision_fibers_classified": True,
            "arbitrary_order_total_key_count_formula_claimed": True,
            "binary_key_count_formula": (
                "sum of HH, SS, DD, HT and low-mixed formulas; for n>=12, "
                "2n^3/3-17n^2/2+137n/6+66"
            ),
            "collision_key_count_formula": (
                "B_7+N_{>=3}; for n>=12, 2n^3/3-17n^2/2+161n/6+30"
            ),
            "key_deficit_formula": (
                "B_7+2N_{>=3}+1_{n>=12}; for n>=12, "
                "2n^3/3-17n^2/2+185n/6-5"
            ),
            "total_key_count_formula": "K_7=P_7-B_7-2N_{>=3}-1_{n>=12}",
            "complete_census_order_range": [1, 16],
            "complete_census_path_total": 75102,
            "finite_binary_key_total": 3323,
            "finite_binary_path_total": sum(
                sum(fiber["fiber_size"] for fiber in row["binary_fibers"])
                for row in finite),
            "finite_nonbinary_key_total": 123,
            "finite_nonbinary_path_total": sum(
                sum(fiber["fiber_size"] for fiber in row["nonbinary_fibers"])
                for row in finite),
            "finite_collision_key_total": 3446,
            "finite_low_mixed_binary_key_total": 60,
            "finite_total_key_sum": sum(
                row["complete_area_seven_key_count_in_this_finite_census"] for row in finite),
            "finite_total_key_deficit": sum(row["finite_key_deficit"] for row in finite),
            "formula_replay_count": len(formulas),
            "higher_order_representative_replay_count": len(representatives),
            "higher_order_selected_binary_fiber_total": sum(
                row["selected_binary_fiber_count"] for row in representatives),
            "round217_lower_bound_changed": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_constructed": False,
            "arbitrary_order_actual_saved_target_constructed": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_proof": (
                "The HH run-gap and one-new-row argument, SS fixed-first table and "
                "different-first minimum argument, DD one-token argument, HT "
                "terminal/gap-three argument, and the Round-219 nonbinary and mixed "
                "classifications prove every template and every count for arbitrary n.  "
                "The HHT and S1/S2 deletions are forced by an actual third member, "
                "not inferred from a count mismatch."
            ),
            "finite_computation": (
                "Orders one through sixteen enumerate all 75102 area-seven paths, "
                "decode all 3446 collision signatures, and match all 3323 binary "
                "and 123 nonbinary fibers to exactly one template.  Actual words and "
                "strict inverses are checked for every retained collision member.  "
                "This is finite verification, not a premise of the arbitrary-order proof."
            ),
            "formula_and_high_order_replay": (
                "All counts are replayed through order twenty-five and at orders "
                "fifty, one hundred and one thousand.  All templates are materially "
                "generated only through order twenty-five; selected representatives "
                "cover every mechanism at higher orders without materializing the "
                "cubic number of HH fibers or the full area-seven path set."
            ),
            "original_problem": (
                "The result is a complete information-loss formula for one fixed "
                "key at one fixed area.  It does not construct an area partner or "
                "solve the original Type-B q,t-Catalan problem."
            ),
        },
    }
# ROUND220_SHARED_BODY_END


def validate_against_round219() -> None:
    require(previous.metadata()["round"] == 219, "Round-219 predecessor mismatch")
    previous.validate_against_round218()
    require({n: previous.base.EXPECTED_PATH_COUNTS[n]
             for n in ROUND220_COMPLETE_CENSUS_ORDERS} == EXPECTED_PATH_COUNTS,
            "Round-218/219 finite path counts changed")
    require([r219_nonbinary_count(n) for n in range(1, 17)] ==
            [previous.EXPECTED_NONBINARY_COUNTS[n] for n in range(1, 17)],
            "Round-219 nonbinary counts changed")
    require(sum(EXPECTED_PATH_COUNTS.values()) == 75102, "Round-218 path total")


def write_new(result: dict, path: Path = DEFAULT_WITNESS) -> None:
    require(not path.exists(), f"refusing to overwrite formal witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), path)
    validate_against_round219()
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
    validate_against_round219()
    result = build_analysis()
    if arguments.write_new:
        write_new(result)
    else:
        sys.stdout.buffer.write(canonical_bytes(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
