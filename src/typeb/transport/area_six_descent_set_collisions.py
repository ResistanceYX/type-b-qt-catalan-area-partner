#!/usr/bin/env python3
"""Round 196: exact area-six full-descent-set collision classification.

The Round 195 seven-family classification and unique triple are fixed inputs.
Binary classes are H--H (five parametrized types), H--T, one D--D suspension,
and one S--S suspension.  Closed-form replays check every collision class;
finite computation is not the arbitrary-order proof.  No target or solver is read.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from typeb.transport import area_six_descent_set_nonbinary as base

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "area-six-descent-set-collisions.json"
VerificationError = base.VerificationError
require = base.require
canonical_bytes = base.canonical_bytes
validate_order = base.validate_order

# INDEPENDENT COMMON START
EXHAUSTIVE_MAX_ORDER = 9
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (16,)
BINARY_REPLAY_ORDERS = tuple(range(6, 13)) + (16,)
HIGH_ORDER_REPLAY_ORDERS = (50, 1000)
EXPECTED_AREA_SIX_COUNTS = {
    1: 0, 2: 0, 3: 2, 4: 7, 5: 20, 6: 50, 7: 113, 8: 235, 9: 456,
}
EXPECTED_BINARY_COLLISION_COUNTS = {
    1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 3, 7: 11, 8: 21, 9: 31,
}
HEAVY_FAMILY = "two_one_three_singles"
DOUBLE_FAMILY = "two_two_one_one"
SEPARATED_FAMILY = "separated_two_one_blocks"


def area_six_heavy_binary_class_count(n: int) -> int:
    """Number of binary H--H classes, excluding all pairs inside the HHH triple."""
    validate_order(n)
    if n <= 6:
        return 0
    if n in (7, 8):
        return 3 * (n - 6) * (n - 3) // 2
    return (3 * n * n - 27 * n + 48) // 2


def area_six_binary_collision_class_count(n: int) -> int:
    validate_order(n)
    if n <= 5:
        return 0
    if n == 6:
        return 3
    if n == 7:
        return 11
    if n == 8:
        return 21
    return (3 * n * n - 25 * n + 44) // 2


def area_six_collision_class_count(n: int) -> int:
    return area_six_binary_collision_class_count(n) + int(n >= 9)


def area_six_key_count(n: int) -> int:
    """Each binary class loses one key; the unique triple loses two."""
    validate_order(n)
    return (base.area_six_path_count(n) - area_six_binary_collision_class_count(n)
            - 2 * int(n >= 9))


def _spec(kind: str, parameters: tuple[int, ...],
          left: tuple[str, tuple[int, ...]],
          right: tuple[str, tuple[int, ...]]) -> dict:
    require(left != right, (kind, left))
    return {"kind": kind, "parameters": list(parameters),
            "left": left, "right": right}


def expected_binary_specs(n: int) -> list[dict]:
    """The proved exhaustive binary list, without constructing any path.

    F3, F4, and F5 each lose one raw parameter from order nine: those three
    parameters are the three two-member subsets of the unique HHH triple.
    """
    validate_order(n)
    specs: list[dict] = []

    # F1: adjacent heavy blocks with immediate continuation by a+5.
    for a in range(max(0, n - 5)):
        for e in list(range(a)) + list(range(a + 6, n)):
            singles = tuple(sorted((a, a + 5, e)))
            specs.append(_spec(
                "H1_immediate_continuation", (a, e),
                (HEAVY_FAMILY, (a + 1, *singles)),
                (HEAVY_FAMILY, (a + 3, *singles)),
            ))

    # F2: the second heavy block is terminal; two earlier singles are free.
    a = n - 5
    for earlier in itertools.combinations(range(max(0, n - 5)), 2):
        singles = tuple(sorted((a, *earlier)))
        specs.append(_spec(
            "H2_terminal_second_block", earlier,
            (HEAVY_FAMILY, (a + 1, *singles)),
            (HEAVY_FAMILY, (a + 3, *singles)),
        ))

    # F3: three-block chain with immediate continuation.
    for a in range(max(0, n - 6)):
        if n >= 9 and a == n - 9:
            continue
        singles = (a, a + 3, a + 6)
        specs.append(_spec(
            "H3_chain_immediate_continuation", (a,),
            (HEAVY_FAMILY, (a + 1, *singles)),
            (HEAVY_FAMILY, (a + 4, *singles)),
        ))

    # F4: three-block chain whose second heavy run is absorbed at the terminal.
    a = n - 6
    for d in range(max(0, n - 6)):
        if n >= 9 and d == n - 9:
            continue
        singles = tuple(sorted((a, a + 3, d)))
        specs.append(_spec(
            "H4_chain_terminal_absorption", (d,),
            (HEAVY_FAMILY, (a + 1, *singles)),
            (HEAVY_FAMILY, (a + 4, *singles)),
        ))

    # F5: the third single triggers equality with the terminal heavy block.
    for a in range(max(0, n - 6)):
        if n >= 9 and a == n - 9:
            continue
        singles = (a, a + 3, n - 3)
        specs.append(_spec(
            "H5_third_single_terminal_trigger", (a,),
            (HEAVY_FAMILY, (a + 1, *singles)),
            (HEAVY_FAMILY, (n - 2, *singles)),
        ))

    # The H--T list was completely proved in Round 195 and is unchanged.
    for old in base.expected_mixed_specs(n):
        specs.append(_spec(
            "HT_" + old["kind"],
            () if old["parameter"] is None else (old["parameter"],),
            old["terminal"], old["heavy"],
        ))

    # Unique D--D and S--S terminal-absorption suspensions.
    if n >= 7:
        specs.append(_spec(
            "D_terminal_absorption", (),
            (DOUBLE_FAMILY, (n - 6, n - 7)),
            (DOUBLE_FAMILY, (n - 3, n - 7)),
        ))
    if n >= 6:
        specs.append(_spec(
            "S_terminal_absorption", (),
            (SEPARATED_FAMILY, (n - 6, n - 4)),
            (SEPARATED_FAMILY, (n - 6, n - 2)),
        ))

    require(len(specs) == area_six_binary_collision_class_count(n),
            (n, len(specs), area_six_binary_collision_class_count(n)))
    reading_pairs = [frozenset((row["left"], row["right"])) for row in specs]
    require(len(set(reading_pairs)) == len(reading_pairs), (n, "duplicate reading pair"))
    return specs


def binary_pair_from_spec(n: int, spec: dict,
                          check_strict_inverse: bool = False) -> dict:
    first = base.record_from_family(n, spec["left"], check_strict_inverse)
    second = base.record_from_family(n, spec["right"], check_strict_inverse)
    require(first["word"] != second["word"] and
            first["descent_positions"] == second["descent_positions"], (n, spec))
    classes = base.collision_classes([first, second])
    require(len(classes) == 1 and classes[0]["fiber_size"] == 2, (n, spec, classes))
    decoded = base.decode_area_six_signature(n, first["descent_positions"])
    require(set(decoded) == {spec["left"], spec["right"]}, (n, spec, decoded))
    return {
        "order": n, "collision_kind": spec["kind"],
        "family_parameters": spec["parameters"],
        "first": first, "second": second, "collision_class": classes[0],
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def binary_pair_record(n: int, kind: str, parameters: tuple[int, ...] = (),
                       check_strict_inverse: bool = False) -> dict:
    matches = [spec for spec in expected_binary_specs(n)
               if spec["kind"] == kind and tuple(spec["parameters"]) == parameters]
    require(len(matches) == 1, (n, kind, parameters))
    return binary_pair_from_spec(n, matches[0], check_strict_inverse)


def expected_binary_pairs(n: int, check_strict_inverse: bool = False) -> list[dict]:
    pairs = [binary_pair_from_spec(n, spec, check_strict_inverse)
             for spec in expected_binary_specs(n)]
    pairs.sort(key=lambda row: row["collision_class"]["descent_positions"])
    require(len(pairs) == area_six_binary_collision_class_count(n), n)
    signatures = [tuple(row["collision_class"]["descent_positions"]) for row in pairs]
    require(len(set(signatures)) == len(signatures), (n, "duplicate binary signature"))
    return pairs


def expected_binary_collision_classes(n: int) -> list[dict]:
    return [pair["collision_class"] for pair in expected_binary_pairs(n)]


def expected_all_collision_classes(n: int) -> list[dict]:
    classes = expected_binary_collision_classes(n) + base.expected_nonbinary_collision_classes(n)
    classes.sort(key=lambda row: row["descent_positions"])
    require(len(classes) == area_six_collision_class_count(n), n)
    signatures = [tuple(row["descent_positions"]) for row in classes]
    require(len(set(signatures)) == len(signatures), (n, "binary/nonbinary overlap"))
    return classes


def area_six_collision_checked_records(n: int, check_strict_inverse: bool = True) -> list[dict]:
    """Complete seven-family records, now checked against every collision class."""
    records = base.area_six_records(n, check_strict_inverse)
    collisions = base.collision_classes(records)
    require(collisions == expected_all_collision_classes(n),
            (n, "unregistered or missing collision", collisions))
    key_count = len({tuple(row["descent_positions"]) for row in records})
    require(key_count == area_six_key_count(n), (n, key_count, area_six_key_count(n)))
    return records


def collision_replay_statistics(records: list[dict]) -> dict:
    collisions = base.collision_classes(records)
    binary = sum(row["fiber_size"] == 2 for row in collisions)
    nonbinary = sum(row["fiber_size"] >= 3 for row in collisions)
    key_count = len({tuple(row["descent_positions"]) for row in records})
    require(binary + nonbinary == len(collisions), "unexpected fiber size")
    return {
        "area_six_path_count": len(records),
        "area_six_key_count": key_count,
        "collision_class_count": len(collisions),
        "binary_collision_class_count": binary,
        "nonbinary_collision_class_count": nonbinary,
        "singleton_key_count": key_count - len(collisions),
        "maximum_collision_fiber_size": max([1] + [row["fiber_size"] for row in collisions]),
    }


def collision_formula_replay(n: int) -> dict:
    records = area_six_collision_checked_records(n)
    collisions = base.collision_classes(records)
    counts = base.family_counts(records)
    require(counts == base.expected_family_counts(n), (n, counts))
    return {
        "order": n, "family_counts": counts, **collision_replay_statistics(records),
        "collision_classes": collisions, "records": records,
        "all_binary_collision_classes_match_the_proved_list": True,
        "closed_form_replay_not_full_path_enumeration": True,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def collision_census_order(n: int) -> dict:
    """Exhaust the whole order and compare every area-six collision class."""
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    row = base.census_order(n)
    collisions = row["area_six_collision_classes"]
    require(collisions == expected_all_collision_classes(n), (n, collisions))
    require(row["area_six_path_count"] == EXPECTED_AREA_SIX_COUNTS[n] ==
            base.area_six_path_count(n), n)
    require(row["area_six_key_count_in_this_replay"] == area_six_key_count(n), n)
    require(row["binary_collision_class_count"] ==
            EXPECTED_BINARY_COLLISION_COUNTS[n] ==
            area_six_binary_collision_class_count(n), n)
    row.pop("no_arbitrary_order_total_key_count_formula_claimed")
    row["area_six_key_count"] = area_six_key_count(n)
    row["all_binary_collision_classes_match_the_proved_list"] = True
    row["arbitrary_order_key_formula_checked_for_this_order_only"] = True
    return row


def high_order_selected_specs(n: int) -> list[dict]:
    """One representative of each new binary mechanism; never the full quadratic list."""
    validate_order(n, 10)
    first_singles = tuple(sorted((0, 5, n - 1)))
    second_singles = tuple(sorted((0, 1, n - 5)))
    fourth_singles = tuple(sorted((0, n - 6, n - 3)))
    return [
        _spec("D_terminal_absorption", (),
              (DOUBLE_FAMILY, (n - 6, n - 7)),
              (DOUBLE_FAMILY, (n - 3, n - 7))),
        _spec("S_terminal_absorption", (),
              (SEPARATED_FAMILY, (n - 6, n - 4)),
              (SEPARATED_FAMILY, (n - 6, n - 2))),
        _spec("H1_immediate_continuation", (0, n - 1),
              (HEAVY_FAMILY, (1, *first_singles)),
              (HEAVY_FAMILY, (3, *first_singles))),
        _spec("H2_terminal_second_block", (0, 1),
              (HEAVY_FAMILY, (n - 4, *second_singles)),
              (HEAVY_FAMILY, (n - 2, *second_singles))),
        _spec("H3_chain_immediate_continuation", (0,),
              (HEAVY_FAMILY, (1, 0, 3, 6)),
              (HEAVY_FAMILY, (4, 0, 3, 6))),
        _spec("H4_chain_terminal_absorption", (0,),
              (HEAVY_FAMILY, (n - 5, *fourth_singles)),
              (HEAVY_FAMILY, (n - 2, *fourth_singles))),
        _spec("H5_third_single_terminal_trigger", (0,),
              (HEAVY_FAMILY, (1, 0, 3, n - 3)),
              (HEAVY_FAMILY, (n - 2, 0, 3, n - 3))),
    ]


def collision_high_order_boundary_replay(n: int) -> dict:
    """Explicit representatives only, including every binary mechanism."""
    old = base.high_order_boundary_replay(n)
    selected = [binary_pair_from_spec(n, spec, False)
                for spec in high_order_selected_specs(n)]
    by_word = {row["word"]: row for row in old["representatives"]}
    for pair in selected:
        by_word[pair["first"]["word"]] = pair["first"]
        by_word[pair["second"]["word"]] = pair["second"]
    records = [by_word[word] for word in sorted(by_word)]
    require(len(records) == 36, (n, len(records)))
    collisions = base.collision_classes(records)
    expected = (old["representative_nonbinary_collision_classes"] +
                [pair["collision_class"] for pair in old["selected_mixed_h_t_pairs"]] +
                [pair["collision_class"] for pair in selected])
    expected.sort(key=lambda row: row["descent_positions"])
    require(collisions == expected, (n, collisions, expected))
    require(sum(row["fiber_size"] == 2 for row in collisions) == 10 and
            sum(row["fiber_size"] == 3 for row in collisions) == 1, (n, collisions))
    return {
        "order": n,
        "arithmetic_area_six_path_count": base.area_six_path_count(n),
        "arithmetic_binary_collision_class_count": area_six_binary_collision_class_count(n),
        "arithmetic_collision_class_count": area_six_collision_class_count(n),
        "arithmetic_area_six_key_count": area_six_key_count(n),
        "representatives": records,
        "representative_collision_classes": collisions,
        "selected_new_binary_pairs": selected,
        "selected_mixed_h_t_pairs": old["selected_mixed_h_t_pairs"],
        "representative_nonbinary_collision_classes":
            old["representative_nonbinary_collision_classes"],
        "full_fiber_enumerated": False,
        "strict_partition_bijection_replayed_at_this_order": False,
        "complete_binary_list_constructed_at_this_order": False,
        "arithmetic_formulas_evaluated_without_full_fiber_enumeration": True,
    }


def metadata() -> dict:
    return {
        "round": 196, "section": 202, "date": "2026-12-08",
        "title": "Exact arbitrary-order area-six full-descent-set collisions and key count",
        "fixed_key": "K(D)=(area(D),Des(T(D))) restricted to area(D)=6",
        "independent_structure_source": (
            "the fixed seven-family loss classification, maximal-run successor equations, "
            "terminal absorption, the H gap lemma, and explicit finite-set comparisons; "
            "independently replayed using only the standard library"
        ),
        "round_195_nonbinary_classification_modified": False,
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "fixed_round_195_inputs": (
            "The seven families, their parity signatures, the exclusion of all cross-family "
            "collisions other than H--T, the n-4 H--T classes, and the unique HHH triple "
            "from order nine are used unchanged.  No four-path fiber exists."
        ),
        "D_binary_uniqueness": (
            "A common D signature fixes the external single k.  If i<j are the two starts, "
            "Round 195 gives i=k+1.  The first support is the run k,...,k+3, so j, being a "
            "larger fixed zero of the second path, must be its successor k+4.  The second "
            "path has no further zero exactly when its triple k+4,k+5,k+6 is terminal.  "
            "Thus k=n-7 and the only pair is D(n-6,n-7)=D(n-3,n-7), for n>=7.  Its zero "
            "rows are {n-7,n-6,n-3} and its even descent is 2n-12."
        ),
        "S_binary_uniqueness": (
            "The first start h=min Z is fixed.  If j<j' are second starts, Round 195 gives "
            "j=h+2.  The first support is the run h,...,h+3; membership of the larger fixed "
            "zero j' forces j'=h+4.  Avoiding one further successor forces the second block "
            "h+4,h+5 to be terminal.  Hence h=n-6 and the only pair is "
            "S(n-6,n-4)=S(n-6,n-2), for n>=6, with zero rows {n-6,n-4,n-2} and no even descent."
        ),
        "H_binary_case_split": (
            "Fix the ordinary singles S and compare h<h'.  Membership of h in U(h') gives "
            "a=h-1 in S.  The gap lemma leaves h'=a+3 or a+3 in S.  In the first case, the "
            "second heavy run must either join an immediate single a+5 or be terminal; these "
            "are H1 and H2.  In the second case write S={a,a+3,d}.  Membership of h' in U(a+1) "
            "leaves h'=a+4 or h'=d+1.  The first alternative requires d=a+6 or terminal "
            "absorption, giving H3 and H4; the second requires d=n-3 and a terminal heavy "
            "block, giving H5.  Adjacent runs are included rather than treated as separated."
        ),
        "five_H_binary_families": (
            "H1: S={a,a+5,e}, starts a+1,a+3, with 0<=a<=n-6 and e<a or e>=a+6; "
            "H2: a=n-5, starts n-4,n-2, and the two other singles are chosen from 0,...,n-6; "
            "H3: S={a,a+3,a+6}, starts a+1,a+4, with 0<=a<=n-7; "
            "H4: S={n-6,n-3,d}, starts n-5,n-2, with 0<=d<=n-7; "
            "H5: S={a,a+3,n-3}, starts a+1,n-2, with 0<=a<=n-7.  H3/H4/H5 respectively "
            "exclude a=n-9, d=n-9, a=n-9 when n>=9, because those are the three pairs inside "
            "the unique HHH triple.  All other signatures are distinct."
        ),
        "H_raw_and_binary_counts": (
            "H1 contributes (n-5)(n-6), H2 contributes C(n-5,2), and H3/H4/H5 have n-6 raw "
            "parameters each.  For n>=9, one raw parameter in each of H3/H4/H5 is nonbinary, "
            "so their combined binary contribution is 3(n-7).  Thus H--H has 0 classes for "
            "n<=6, 6 at n=7, 15 at n=8, and (3n^2-27n+48)/2 for n>=9."
        ),
        "complete_binary_conclusion": (
            "All binary classes are exactly the five H--H types, the previously proved H--T "
            "types, the unique D--D type, and the unique S--S type.  There are 0 for n<=5, "
            "3 at n=6, 11 at n=7, 21 at n=8, and (3n^2-25n+44)/2 for n>=9."
        ),
        "all_collision_and_key_counts": (
            "The total collision-class count is B6(n)+1_(n>=9).  If P6(n) is the fixed "
            "seven-family path count with its safe low-order convention, the distinct-key "
            "count is K6(n)=P6(n)-B6(n)-2*1_(n>=9): every binary class reduces the path "
            "count by one and the unique triple reduces it by two."
        ),
        "areas_proved_complete_at_every_order": [0, 1, 2, 3],
        "area_four_and_five_exactly_classified_at_every_order": True,
        "area_six_all_binary_fibers_classified": True,
        "area_six_exactly_classified_at_every_order": True,
        "area_six_complete_at_every_order": False,
        "area_seven_classified": False,
        "global_key_injective_claimed": False,
        "global_collision_classification_claimed": False,
        "finite_replay_promoted_to_arbitrary_order_proof": False,
        "partner_excluded": False, "partner_constructed": False,
        "saved_target_used": False, "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [collision_census_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formulas = [collision_formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    binary = [pair for n in BINARY_REPLAY_ORDERS for pair in expected_binary_pairs(n)]
    high = [collision_high_order_boundary_replay(n) for n in HIGH_ORDER_REPLAY_ORDERS]
    require(sum(row["all_paths_checked"] for row in finite) == 66196, finite)
    require(sum(row["area_six_path_count"] for row in finite) == 883, finite)
    require(sum(row["binary_collision_class_count"] for row in finite) == 66, finite)
    require(sum(row["collision_class_count"] for row in finite) == 67, finite)
    require(sum(row["nonbinary_collision_class_count"] for row in finite) == 1, finite)
    require([row["area_six_path_count"] for row in finite] ==
            [EXPECTED_AREA_SIX_COUNTS[n] for n in range(1, 10)], finite)
    require([row["binary_collision_class_count"] for row in finite] ==
            [EXPECTED_BINARY_COLLISION_COUNTS[n] for n in range(1, 10)], finite)
    require(sum(row["area_six_path_count"] for row in formulas) == 19456, formulas)
    require(sum(row["binary_collision_class_count"] for row in formulas) == 473, formulas)
    require(sum(row["collision_class_count"] for row in formulas) == 478, formulas)
    require(sum(row["nonbinary_collision_class_count"] for row in formulas) == 5, formulas)
    require(len(binary) == 473 and
            sum(len((pair["first"], pair["second"])) for pair in binary) == 946, binary)
    require(sum(len(row["representatives"]) for row in high) == 72, high)
    require([row["arithmetic_area_six_path_count"] for row in high] ==
            [16742765, 1368338306807515], high)
    require([row["arithmetic_binary_collision_class_count"] for row in high] ==
            [3147, 1487522], high)
    require([row["arithmetic_area_six_key_count"] for row in high] ==
            [16739616, 1368338305319991], high)
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_area_six_censuses": finite,
        "closed_form_area_six_replays": formulas,
        "closed_form_binary_collision_replays": binary,
        "high_order_boundary_replays": high,
        "summary": {
            "areas_with_arbitrary_order_descent_set_completeness": [0, 1, 2, 3],
            "area_six_count_formula": (
                "the fixed seven-family P6(n), with safe low-order family counts"
            ),
            "area_six_H_H_binary_class_formula": (
                "0 for n<=6; 6 at n=7; 15 at n=8; (3n^2-27n+48)/2 for n>=9"
            ),
            "area_six_binary_collision_class_formula": (
                "0 for n<=5; 3 at n=6; 11 at n=7; 21 at n=8; "
                "(3n^2-25n+44)/2 for n>=9"
            ),
            "area_six_all_collision_class_formula": "B6(n)+1_(n>=9)",
            "area_six_key_formula": "P6(n)-B6(n)-2*1_(n>=9)",
            "area_six_collision_fiber_sizes": [2, 3],
            "area_six_nonbinary_classes_for_each_n_at_least_nine": 1,
            "area_six_four_or_larger_fibers": 0,
            "area_six_all_binary_collisions_classified": True,
            "area_seven_classified": False,
            "global_key_injective_claimed": False,
            "global_collision_classification_claimed": False,
            "area_six_collision_is_partner_nonexistence_proof": False,
            "other_area_six_paths_are_partner_existence_proof": False,
            "partner_constructed": False, "partner_excluded": False,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "all_paths_checked_per_order_sum": 66196,
            "finite_area_six_records": 883,
            "finite_area_six_binary_collision_classes": 66,
            "finite_area_six_collision_classes": 67,
            "finite_area_six_nonbinary_classes": 1,
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_area_six_records": 19456,
            "closed_form_binary_collision_classes": 473,
            "closed_form_collision_classes": 478,
            "closed_form_nonbinary_classes": 5,
            "binary_collision_replay_orders": list(BINARY_REPLAY_ORDERS),
            "closed_form_binary_collision_member_records": 946,
            "high_order_replay_orders": list(HIGH_ORDER_REPLAY_ORDERS),
            "high_order_explicit_representatives": 72,
            "high_order_representative_binary_classes": 20,
            "high_order_representative_nonbinary_classes": 2,
            "high_order_full_fibers_enumerated": False,
            "saved_target_coefficients_used": False, "solver_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_proof": (
                "The D/S successor equations, the H gap-lemma case split, terminal-run "
                "absorption, and direct comparison of the five H parameter types prove the "
                "classification and count formulas at every order.  Round 195 supplies the "
                "fixed unique triple and H--T list.  No finite enumeration is a premise."
            ),
            "finite_census": (
                "Orders one through nine enumerate 66196 paths and 883 area-six paths.  "
                "Binary class counts by order are 0,0,0,0,0,3,11,21,31; adding the unique "
                "order-nine triple gives total collision counts 0,0,0,0,0,3,11,21,32.  "
                "These are finite facts."
            ),
            "closed_form_and_high_order_replay": (
                "The 19456 closed-form records replay 473 binary classes and five triples.  "
                "All 473 binary pairs are also stored with 946 member records.  Orders 50 "
                "and 1000 use 36 representatives each and evaluate only arithmetic count "
                "formulas; neither the quadratic binary list nor the full fiber is built."
            ),
            "scope_boundary": (
                "This completes area six only.  It does not classify area seven, prove global "
                "injectivity or global collision classification, or change the exact meaning "
                "of completeness: area six is noninjective from order six and has a triple "
                "from order nine."
            ),
            "partner_meaning": (
                "The exact collision list describes information loss in this one key.  It "
                "neither excludes every natural area partner nor constructs one, and unique "
                "decoding elsewhere does not prove preservation of the saved target."
            ),
            "original_problem": (
                "No natural area partner, actual individual second exponent, arbitrary-order "
                "saved target, or complete target decomposition is obtained.  The original "
                "problem remains unsolved."
            ),
        },
    }
# INDEPENDENT COMMON END


def write_new(result: dict, output: Path) -> None:
    require(not output.exists(), f"refuse to overwrite {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = build_analysis()
    require(saved == rebuilt, "field mismatch between saved and rebuilt witness")
    require(raw == canonical_bytes(rebuilt), "byte mismatch after rebuild")
    return saved


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        print("optimized mode is refused by the main witness entry point", file=sys.stderr)
        raise SystemExit(2)
    if args.output is not None:
        require(not args.verify, "--output and --verify are mutually exclusive")
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({
            "status": "written", "bytes": args.output.stat().st_size,
            "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
            "summary": result["summary"],
        }, ensure_ascii=False, sort_keys=True, indent=2))
        return
    require(args.verify, "use --verify or an explicit new --output path")
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "ok", "round": 196, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
