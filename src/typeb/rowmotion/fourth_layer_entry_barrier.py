#!/usr/bin/env python3
"""Round 78: the fourth-layer entry wall in the frozen transport family.

For n>=7, freeze the Round-73 augmented family, Round-76 third-layer chains,
and all Round-77 one-part chains.  Among the remaining labels (3,1), (2,2),
(2,1,1), at most one chain can have a prefix of constant old defect four from
its formal entry to the post-extremal size.  The old hook occupies (7,4), while
Round 77 occupies (7,4,1),(7,4,2),(7,4,3), forming a wall across every grid
channel.  The only other zero-extra channel is shared by (5,3,2,1) and
(4,3,2,1).

Consequently at least two of the three chains need additional prefix
modifications.  The frozen fourth layer needs at least 44 modifications.  Thus
B_4^+ is unattainable in this frozen model for n>=8, with gap at least two for
n>=9.  This is not a general nonsharpness theorem: old-chain rearrangement and
extra modifications remain allowed.  No target or solver is used.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import post_extremal_census as pec
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
VerificationError = dpr.VerificationError
require = dpr.require
LABELS = ((3, 1), (2, 2), (2, 1, 1))
GRID_ENTRIES = {
    (3, 1): ((6, 4, 1), (5, 4, 2)),
    (2, 2): ((5, 4, 1),),
    (2, 1, 1): ((5, 4, 1),),
}
TYPE_B_ENTRIES = {
    (3, 1): (5, 3, 2, 1),
    (2, 2): (4, 3, 2, 1),
    (2, 1, 1): (4, 3, 2, 1),
}
WALL = ((7, 4), (7, 4, 1), (7, 4, 2), (7, 4, 3))


def validate_order(n: int) -> None:
    sp.validate_order(n)
    require(type(n) is int and n >= 7, n)


def strict_partitions_of_size(n: int, size: int) -> tuple[Partition, ...]:
    """Small exact-size census used only for entries of sizes ten and eleven."""
    validate_order(n)
    require(type(size) is int and size in (10, 11), size)
    delta = tuple(2 * n - 1 - 2 * i for i in range(n))
    result: list[Partition] = []

    def visit(prefix: tuple[int, ...], remaining: int) -> None:
        if remaining == 0:
            if prefix:
                result.append(prefix)
            return
        row = len(prefix)
        if row >= n:
            return
        upper = min(delta[row], remaining,
                    prefix[-1] - 1 if prefix else remaining)
        for value in range(upper, 0, -1):
            if value <= remaining:
                visit(prefix + (value,), remaining - value)

    visit((), size)
    return tuple(sorted(set(result)))


def entry_census(n: int, label: Partition) -> dict:
    validate_order(n)
    require(type(label) is tuple and label in LABELS, label)
    size = 8 + label[0]
    old_four = [p for p in strict_partitions_of_size(n, size)
                if third._simple_defect(n, p) == 4]
    hook_at_size = {sum(p): p for p in tri.canonical_chain(n, 4)}[size]
    available = tuple(p for p in old_four if p != hook_at_size)
    expected = GRID_ENTRIES[label] + (TYPE_B_ENTRIES[label],)
    require(set(available) == set(expected) and len(available) == len(expected),
            (n, label, available, expected))
    require(hook_at_size == ((7, 4) if size == 11 else (6, 4)),
            (n, label, hook_at_size))
    return {
        "label": list(label), "entry_size": size,
        "all_old_defect_four": [list(p) for p in old_four],
        "frozen_hook_entry": list(hook_at_size),
        "available_old_defect_four": [list(p) for p in available],
        "grid_entries_left_of_wall": [list(p) for p in GRID_ENTRIES[label]],
        "type_B_entry": list(TYPE_B_ENTRIES[label]),
    }


def wall_certificate(n: int) -> dict:
    validate_order(n)
    old = {sum(p): p for p in tri.canonical_chain(n, 4)}
    new = {sum(p): p for p in op.one_part_chain(n, 4)}
    expected = {11: WALL[0], 12: WALL[1], 13: WALL[2], 14: WALL[3]}
    require(old[11] == WALL[0], (n, old[11]))
    require(tuple(new[size] for size in (12, 13, 14)) == WALL[1:],
            (n, "Round-77 wall"))
    records = []
    for size, vertex in expected.items():
        require(third._simple_defect(n, vertex) == 4, (n, vertex))
        records.append({
            "size": size, "vertex": list(vertex), "first_row": 7,
            "third_row_options": list(range(4)),
            "occupied_by": "Round-73 old hook" if size == 11 else "Round-77 (4)",
        })
    return {
        "identity": "at first row 7, (7,4,y) is frozen for y=0,1,2,3",
        "records": records, "complete_grid_wall": True,
    }


def type_B_channel(n: int, start: int) -> list[Partition]:
    validate_order(n)
    require(type(start) is int and start in (4, 5), start)
    X = 2 * n - 5
    member = (start, 3, 2, 1)
    members = [member]
    while member[0] < X:
        member = third.apply_action(n, member, 1)
        members.append(member)
    require(len(members) == X - start + 1 and
            all(third._simple_defect(n, p) == 4 for p in members),
            (n, start, "type-B channel"))
    return members


def channel_certificate(n: int) -> dict:
    validate_order(n)
    wall = wall_certificate(n)
    first = type_B_channel(n, 4)
    second = type_B_channel(n, 5)
    require(second == first[1:] and
            [sum(p) for p in second] == list(range(11, 2 * n + 2)),
            (n, "shared type-B channel"))
    for label in LABELS:
        for entry in GRID_ENTRIES[label]:
            require(entry[0] < 7 and len(entry) == 3 and entry[1] == 4 and
                    0 <= entry[2] <= 3, (n, label, entry))
    return {
        "wall": wall,
        "type_B_start_4": [list(p) for p in first],
        "type_B_start_5": [list(p) for p in second],
        "shared_type_B_suffix": True,
        "zero_extra_grid_entry_can_cross_wall": False,
        "at_most_one_zero_extra_prefix_among_three_labels": True,
        "at_least_two_labels_need_extra_prefix_modifications": True,
    }


def lower_bound_certificate(n: int) -> dict:
    validate_order(n)
    base = sp.layer_bound(4)
    strengthened = pec.strengthened_layer_bound(n, 4)
    require(base["layer_modification_lower_bound"] == 42, base)
    baseline = {"old_hook": 9, "round_77_one_part": 7,
                "remaining_formal_suffixes": 8 + 9 + 9}
    require(sum(baseline.values()) == 42, baseline)
    frozen_lower_bound = 44
    B_plus = strengthened["B_r_plus"]
    require(B_plus == max(42, 51 - n), (n, B_plus))
    require(frozen_lower_bound >= B_plus, (n, frozen_lower_bound, B_plus))
    return {
        "B_4": 42, "B_4_plus": B_plus,
        "baseline_modifications": baseline,
        "additional_prefix_chains": 2,
        "frozen_fourth_layer_lower_bound": frozen_lower_bound,
        "gap_over_B_4_plus": frozen_lower_bound - B_plus,
        "frozen_B_4_plus_unattainable": n >= 8,
        "exact_frozen_minimum_claimed": False,
        "general_B_4_plus_nonsharpness_claimed": False,
    }


def _frozen_family(n: int) -> set[Partition]:
    frozen = set().union(*(set(c) for c in tri.augmented_chains(n)))
    for label in third.LABELS:
        frozen.update(third.third_layer_chain(n, label))
    for r in range(4, n - 2):
        frozen.update(op.one_part_chain(n, r))
    return frozen


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 7 <= n <= 16, n)
    entries = [entry_census(n, label) for label in LABELS]
    channel = channel_certificate(n)
    frozen = _frozen_family(n)
    entry_sizes = (10, 11)
    frozen_old_four = sorted(p for p in frozen if sum(p) in entry_sizes and
                             third._simple_defect(n, p) == 4)
    require(frozen_old_four == [(6, 4), (7, 4)], (n, frozen_old_four))
    for row in entries:
        for value in row["available_old_defect_four"]:
            require(tuple(value) not in frozen, (n, row["label"], value))
    for start in (4, 5):
        require(not (set(type_B_channel(n, start)) & frozen),
                (n, start, "type-B frozen collision"))
    return {
        "n": n, "entries": entries, "channels": channel,
        "lower_bound": lower_bound_certificate(n),
        "complete_frozen_entry_census": [list(p) for p in frozen_old_four],
        "all_available_entries_and_type_B_channels_avoid_frozen_family": True,
    }


def formula_order_certificate(n: int) -> dict:
    validate_order(n)
    entries = [entry_census(n, label) for label in LABELS]
    channel = channel_certificate(n)
    lower = lower_bound_certificate(n)
    return {
        "n": n, "entries": entries,
        "channels": {
            "wall": channel["wall"],
            "shared_type_B_suffix": channel["shared_type_B_suffix"],
            "zero_extra_grid_entry_can_cross_wall": False,
            "at_most_one_zero_extra_prefix_among_three_labels": True,
            "at_least_two_labels_need_extra_prefix_modifications": True,
            "type_B_sizes": [10, 2 * n + 1],
        },
        "lower_bound": lower,
    }


def build_analysis(max_n: int = 12, formula_max_n: int = 60) -> dict:
    require(type(max_n) is int and 7 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 100,
            (max_n, formula_max_n))
    detailed = [detailed_order_certificate(n) for n in range(7, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(7, formula_max_n + 1)]
    for detail, formula in zip(detailed, formulas):
        require(detail["entries"] == formula["entries"] and
                detail["lower_bound"] == formula["lower_bound"],
                (detail["n"], "detail/formula mismatch"))
    return {
        "metadata": {
            "witness_kind": "fourth-layer-entry-barrier-round78-v1",
            "round": 78, "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "scope": "n>=7; strengthened B_4^+ separation for n>=8",
            "zero_extra_prefixes_for_all_three_remaining_labels": False,
            "at_most_one_zero_extra_prefix": True,
            "at_least_two_extra_prefix_chains": True,
            "whole_fourth_layer_constructed": False,
            "exact_frozen_fourth_layer_minimum_proved": False,
            "general_B_4_plus_proved_sharp_or_nonsharp": False,
            "C002_proved": False, "C002_disproved": False,
            "natural_area_partner_found": False,
            "complete_target_string_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "detailed_orders": [7, max_n], "formula_orders": [7, formula_max_n],
            "reads_saved_target": False, "calls_solver": False,
            "finite_entry_census_sizes": [10, 11],
            "arbitrary_order_proof": "frozen wall at first row 7 and shared type-B channel",
            "project_dependencies": [
                "one_part_stable_transport.py", "post_extremal_census.py",
                "stable_partition_defect_bound.py", "third_layer_double_transport.py",
                "triangular_layer_transport.py",
            ],
        },
        "definitions": {
            "remaining_labels": [list(label) for label in LABELS],
            "grid_channel": "(x,4,y), 0<=y<=3",
            "type_B_channel": "(x,3,2,1)",
            "wall": [list(p) for p in WALL],
            "zero_extra_prefix": "every vertex from entry through size n^2-11 has old defect four",
            "baseline_modifications": "9+7+8+9+9=42",
        },
        "detailed_orders": detailed, "formula_orders": formulas,
        "summary": {
            "detailed_order_count": len(detailed),
            "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n,
            "maximum_formula_order": formula_max_n,
            "available_zero_extra_entry_counts": {str(label): 3 if label == (3, 1) else 2
                                                   for label in LABELS},
            "at_most_one_zero_extra_prefix": True,
            "frozen_fourth_layer_lower_bound": 44,
            "minimum_gap_over_B_4_plus_for_n_at_least_9": 2,
            "new_actual_stable_chains": 0,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("detailed_orders", [None, None])[1]
    formula_maximum = generation.get("formula_orders", [None, None])[1]
    rebuilt = build_analysis(maximum, formula_maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--max-n", type=int, default=12)
    parser.add_argument("--formula-max-n", type=int, default=60)
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    if args.verify is not None:
        require(args.output is None, "choose --verify or --output, not both")
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    result = build_analysis(args.max_n, args.formula_max_n)
    packed = json.dumps(result, ensure_ascii=False, separators=(",", ":"))
    if args.output is not None:
        if args.output.exists() and not args.force:
            raise VerificationError("refusing to overwrite an existing output without --force")
        args.output.write_text(packed, encoding="utf-8")
    print(json.dumps({"sha256": hashlib.sha256(packed.encode()).hexdigest(),
                      "bytes": len(packed.encode()), "summary": result["summary"]},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
