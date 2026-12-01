#!/usr/bin/env python3
"""Round 79: the one-modification funnel in the frozen fourth layer.

For n>=7, freeze the Round-73 augmented family, the Round-76 third-layer
chains, and every Round-77 one-part chain.  Consider prefixes of the remaining
labels (3,1),(2,2),(2,1,1), from their formal entries through size n^2-11,
and charge every vertex whose simple defect is not four.

Every prefix of cost at most one passes through Q_n=(2n-5,4,2,1) at size
2n+2.  A zero-cost prefix is forced into the type-B channel and then into Q_n.
If the unique charged vertex occurs before Q_n, it must be
(2n-6,4,2,1), immediately followed by Q_n; every other detour either hits the
Round-78 wall or needs a second charged vertex before it can return to simple
defect four.  Thus at most one of three pairwise-disjoint prefixes can have
cost at most one.  The other two each cost at least two, so the frozen fourth
layer needs at least 42+4=46 modifications.

The resulting gaps over B_4^+ are 2,3,4 for n=7,n=8,n>=9 respectively.  This
is a lower bound, not an exact minimum or a general nonsharpness theorem.  No
saved target or solver is used, and no actual stable chain is constructed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import fourth_layer_entry_barrier as barrier
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import post_extremal_census as pec
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
VerificationError = dpr.VerificationError
require = dpr.require
LABELS = barrier.LABELS
AVAILABLE = {
    (3, 1): ((6, 4, 1), (5, 4, 2), (5, 3, 2, 1)),
    (2, 2): ((5, 4, 1), (4, 3, 2, 1)),
    (2, 1, 1): ((5, 4, 1), (4, 3, 2, 1)),
}
ENTRY_OWNERS = {
    (10,): "principal",
    (11,): "principal",
    (9, 1): "old_hook_1", (10, 1): "old_hook_1",
    (8, 2): "old_hook_2", (9, 2): "old_hook_2",
    (7, 2, 1): "alternate_(2)", (8, 2, 1): "alternate_(2)",
    (7, 3): "old_hook_3", (8, 3): "old_hook_3",
    (5, 3, 2): "third_(3)", (6, 3, 2): "third_(3)",
    (6, 3, 1): "third_(2,1)", (7, 3, 1): "third_(2,1)",
    (6, 4): "old_hook_4", (7, 4): "old_hook_4",
    (6, 5): "old_hook_5",
}


def validate_order(n: int) -> None:
    sp.validate_order(n)
    require(type(n) is int and n >= 7, n)


def funnel_vertex(n: int) -> Partition:
    validate_order(n)
    return (2 * n - 5, 4, 2, 1)


def _owner_chains(n: int) -> dict[str, list[Partition]]:
    """Only the fixed chains needed for the size-ten/eleven entry census."""
    validate_order(n)
    return {
        # The principal chain's one-row trunk is exactly (1,),...,(2n-1,).
        # Only two of these fixed vertices occur in the entry census.
        "principal": [(part,) for part in range(1, 2 * n)],
        "old_hook_1": tri.canonical_chain(n, 1),
        "old_hook_2": tri.canonical_chain(n, 2),
        # Round 72's alternate chain begins (3,2,1), then fills row one.
        "alternate_(2)": [(part, 2, 1) for part in range(3, 9)],
        "old_hook_3": tri.canonical_chain(n, 3),
        "third_(3)": third.third_layer_chain(n, (3,)),
        "third_(2,1)": third.third_layer_chain(n, (2, 1)),
        "old_hook_4": tri.canonical_chain(n, 4),
        "old_hook_5": tri.canonical_chain(n, 5),
    }


def entry_census(n: int, label: Partition,
                 owner_chains: dict[str, list[Partition]] | None = None) -> dict:
    """Exhaust one fixed-size entry set; arbitrary-order ownership is symbolic."""
    validate_order(n)
    require(type(label) is tuple and label in LABELS, label)
    size = 8 + label[0]
    owners = _owner_chains(n) if owner_chains is None else owner_chains
    rows = []
    actual_available = []
    for vertex in barrier.strict_partitions_of_size(n, size):
        defect = third._simple_defect(n, vertex)
        owner = ENTRY_OWNERS.get(vertex)
        if owner is not None:
            require(vertex in owners[owner], (n, label, vertex, owner))
        available = vertex in AVAILABLE[label]
        if available:
            require(owner is None and defect == 4, (n, label, vertex, owner, defect))
            actual_available.append(vertex)
        else:
            require(owner is not None, (n, label, vertex, "unclassified entry"))
        rows.append({
            "vertex": list(vertex), "simple_defect": defect,
            "initial_low_cost": int(defect != 4),
            "frozen_owner": owner, "available": available,
        })
    require(tuple(actual_available) == AVAILABLE[label] or
            set(actual_available) == set(AVAILABLE[label]),
            (n, label, actual_available))
    return {
        "label": list(label), "entry_size": size,
        "all_entries": rows,
        "available_cost_zero_entries": [list(p) for p in actual_available],
        "every_other_entry_is_frozen": True,
        "no_cost_one_entry_survives_freezing": True,
    }


def detour_certificate(n: int) -> dict:
    """Closed local calculations at the unique possible one-cost detour."""
    validate_order(n)
    X = 2 * n - 5
    before = (X - 1, 3, 2, 1)
    middle = (X - 1, 4, 2, 1)
    at_X = (X, 3, 2, 1)
    funnel = funnel_vertex(n)
    require(third.apply_action(n, before, 2) == middle, (n, "detour entry"))
    require(third.apply_action(n, middle, 1) == funnel, (n, "detour return"))
    require(third.apply_action(n, at_X, 2) == funnel, (n, "zero-cost funnel"))
    require([third._simple_defect(n, p) for p in (before, middle, at_X, funnel)] ==
            [4, 5, 4, 4], (n, "detour defects"))
    require((sum(before), sum(middle), sum(at_X), sum(funnel)) ==
            (2 * n, 2 * n + 1, 2 * n + 1, 2 * n + 2), n)
    channel = barrier.type_B_channel(n, 4)
    require(channel[-2:] == [before, at_X], (n, "channel end", channel[-2:]))
    wall = barrier.wall_certificate(n)
    old_four = {sum(p): p for p in tri.canonical_chain(n, 4)}
    one_part_four = {sum(p): p for p in op.one_part_chain(n, 4)}
    require(old_four[sum(funnel)] == (X, 7), (n, old_four.get(sum(funnel))))
    require(one_part_four[sum(funnel)] == (X, 4, 3),
            (n, one_part_four.get(sum(funnel))))
    return {
        "X": X, "before": list(before), "charged_detour": list(middle),
        "type_B_at_X": list(at_X), "funnel": list(funnel),
        "funnel_size": 2 * n + 2,
        "defects_before_detour_at_X_funnel": [4, 5, 4, 4],
        "zero_cost_action_at_X": 2,
        "one_cost_actions_at_X_minus_1": [2, 1],
        "round_78_complete_grid_wall": wall["complete_grid_wall"],
        "same_size_old_hook_vertex": list(old_four[sum(funnel)]),
        "same_size_round_77_vertex": list(one_part_four[sum(funnel)]),
        "all_cost_at_most_one_prefixes_pass_funnel": True,
    }


def lower_bound_certificate(n: int) -> dict:
    validate_order(n)
    base = sp.layer_bound(4)["layer_modification_lower_bound"]
    B_plus = pec.strengthened_layer_bound(n, 4)["B_r_plus"]
    require(base == 42 and B_plus == max(42, 51 - n), (n, base, B_plus))
    # Sorted prefix costs c0<=c1<=c2 satisfy c1,c2>=2.
    minimum_extra_sum = 0 + 2 + 2
    frozen = base + minimum_extra_sum
    require(frozen == 46 and frozen >= B_plus, (n, frozen, B_plus))
    expected_gap = {7: 2, 8: 3}.get(n, 4)
    require(frozen - B_plus == expected_gap, (n, frozen, B_plus))
    return {
        "B_4": base, "B_4_plus": B_plus,
        "baseline_modifications": {"old_hook": 9, "round_77_one_part": 7,
                                   "remaining_formal_suffixes": 8 + 9 + 9},
        "maximum_number_of_prefixes_with_cost_at_most_one": 1,
        "other_two_prefix_costs_at_least": 2,
        "minimum_additional_prefix_cost_sum": minimum_extra_sum,
        "frozen_fourth_layer_lower_bound": frozen,
        "gap_over_B_4_plus": frozen - B_plus,
        "improvement_over_round_78_lower_bound": frozen - 44,
        "exact_frozen_minimum_claimed": False,
        "general_B_4_plus_nonsharpness_claimed": False,
    }


def _children(n: int, partition: Partition) -> list[Partition]:
    result = []
    for action in range(1, len(partition) + 2):
        try:
            result.append(third.apply_action(n, partition, action))
        except VerificationError:
            pass
    return result


def low_cost_layers(n: int, label: Partition,
                    frozen: set[Partition] | None = None) -> list[dict]:
    """Finite detailed replay through the funnel, retaining every state and cost."""
    require(type(n) is int and 7 <= n <= 16, n)
    require(type(label) is tuple and label in LABELS, label)
    frozen = barrier._frozen_family(n) if frozen is None else frozen
    size = 8 + label[0]
    current: set[tuple[Partition, int]] = set()
    for vertex in barrier.strict_partitions_of_size(n, size):
        if vertex in frozen:
            continue
        cost = int(third._simple_defect(n, vertex) != 4)
        if cost <= 1:
            current.add((vertex, cost))
    require(current, (n, label, "no available entry"))
    layers = []

    def record(size_value: int, states: set[tuple[Partition, int]]) -> dict:
        return {"size": size_value, "state_count": len(states),
                "states": [{"vertex": list(p), "cost": cost}
                           for p, cost in sorted(states)]}

    layers.append(record(size, current))
    funnel_size = 2 * n + 2
    while size < funnel_size:
        following: set[tuple[Partition, int]] = set()
        for vertex, cost in current:
            for child in _children(n, vertex):
                if child in frozen:
                    continue
                new_cost = cost + int(third._simple_defect(n, child) != 4)
                if new_cost <= 1:
                    following.add((child, new_cost))
        current = following
        size += 1
        require(current, (n, label, size, "low-cost channel died before funnel"))
        layers.append(record(size, current))
    expected = {(funnel_vertex(n), 0), (funnel_vertex(n), 1)}
    require(current == expected, (n, label, current, expected))
    return layers


def _frozen_family(n: int) -> set[Partition]:
    return barrier._frozen_family(n)


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 7 <= n <= 16, n)
    frozen = _frozen_family(n)
    owners = _owner_chains(n)
    entries = [entry_census(n, label, owners) for label in LABELS]
    graphs = {}
    for label in LABELS:
        layers = low_cost_layers(n, label, frozen)
        graphs[str(list(label))] = layers
        final = layers[-1]["states"]
        require([(row["vertex"], row["cost"]) for row in final] ==
                [(list(funnel_vertex(n)), 0), (list(funnel_vertex(n)), 1)],
                (n, label, final))
    funnel = funnel_vertex(n)
    require(funnel not in frozen, (n, funnel, "funnel frozen"))
    # The two detailed frozen vertices at the funnel size are independent of n.
    at_size = sorted(p for p in frozen if sum(p) == 2 * n + 2 and
                     third._simple_defect(n, p) == 4)
    require(at_size == [(2 * n - 5, 4, 3), (2 * n - 5, 7)],
            (n, at_size))
    return {
        "n": n, "entries": entries, "detour": detour_certificate(n),
        "low_cost_graphs": graphs,
        "complete_frozen_old_defect_four_at_funnel_size": [list(p) for p in at_size],
        "funnel_avoids_complete_frozen_family": True,
        "all_three_labels_have_identical_funnel_states": True,
        "lower_bound": lower_bound_certificate(n),
    }


def formula_order_certificate(n: int) -> dict:
    validate_order(n)
    owners = _owner_chains(n)
    entries = [entry_census(n, label, owners) for label in LABELS]
    return {
        "n": n, "entries": entries, "detour": detour_certificate(n),
        "symbolic_argument": {
            "before_X_simple_defect_four": "r=4 and w>4",
            "charged_child_before_X": "an even-row action makes r=5",
            "next_defect_four_child_requires": "first row X and w=4",
            "grid_alternatives_excluded_by": "Round-78 wall at first row 7",
            "only_detour": "(X-1,3,2,1) -> (X-1,4,2,1) -> (X,4,2,1)",
            "zero_channel_last_action": "(X,3,2,1) -> (X,4,2,1)",
        },
        "lower_bound": lower_bound_certificate(n),
    }


def build_analysis(max_n: int = 12, formula_max_n: int = 60) -> dict:
    require(type(max_n) is int and 7 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 100,
            (max_n, formula_max_n))
    detailed = [detailed_order_certificate(n) for n in range(7, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(7, formula_max_n + 1)]
    for detail, formula in zip(detailed, formulas):
        require(detail["entries"] == formula["entries"] and
                detail["detour"] == formula["detour"] and
                detail["lower_bound"] == formula["lower_bound"],
                (detail["n"], "detail/formula mismatch"))
    return {
        "metadata": {
            "witness_kind": "fourth-layer-low-cost-funnel-round79-v1",
            "round": 79, "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "scope": "n>=7; frozen fourth-layer prefixes through size n^2-11",
            "at_most_one_prefix_with_cost_at_most_one": True,
            "frozen_fourth_layer_lower_bound": 46,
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
            "finite_graph_cost_budget": 1,
            "finite_graph_terminal_size": "2n+2, strictly before n^2-11",
            "arbitrary_order_proof": "single-detour return criterion and common funnel Q_n",
            "project_dependencies": [
                "fourth_layer_entry_barrier.py", "one_part_stable_transport.py",
                "post_extremal_census.py", "stable_partition_defect_bound.py",
                "third_layer_double_transport.py", "triangular_layer_transport.py",
            ],
        },
        "definitions": {
            "remaining_labels": [list(label) for label in LABELS],
            "prefix_cost": "number of vertices with simple defect different from four",
            "funnel": "(2n-5,4,2,1) at size 2n+2",
            "charged_detour": "(2n-6,4,2,1) at size 2n+1",
            "baseline_modifications": "9+7+8+9+9=42",
            "cost_sorting": "c0<=c1<=c2; c1>=2 and c2>=2",
        },
        "detailed_orders": detailed, "formula_orders": formulas,
        "summary": {
            "detailed_order_count": len(detailed),
            "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n,
            "maximum_formula_order": formula_max_n,
            "funnel_size_formula": "2n+2",
            "at_most_one_prefix_with_cost_at_most_one": True,
            "minimum_additional_prefix_cost_sum": 4,
            "frozen_fourth_layer_lower_bound": 46,
            "gap_over_B_4_plus_at_orders_7_8_and_at_least_9": [2, 3, 4],
            "new_actual_stable_chains": 0,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("detailed_orders", [None, None])[1]
    formula_maximum = generation.get("formula_orders", [None, None])[1]
    require(type(maximum) is int and type(formula_maximum) is int,
            (maximum, formula_maximum))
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
