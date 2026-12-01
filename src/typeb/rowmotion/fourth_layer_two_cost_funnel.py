#!/usr/bin/env python3
"""Round 80: the two-modification funnel in the frozen fourth layer.

Freeze the Round-73 augmented family, Round-76 third-layer chains, and every
Round-77 one-part chain.  For n>=7, every completable prefix of a remaining
fourth-layer label with additional prefix cost at most two passes through
R_n=(2n-5,5,2,1) at size 2n+3.

Before first row X=2n-5, a charged excursion from a defect-four channel cannot
return to defect four before first row X.  The grid wall still excludes every
grid excursion of cost at most two.  From the type-B channel, the only two-cost
excursions return to Q_n=(X,4,2,1), return directly to R_n, or hit the frozen
vertex (X,4,3,1).  At Q_n, the first- and third-row exits are frozen, leaving
only R_n.  Thus at most one of three pairwise-disjoint prefixes has cost at
most two; the other two each cost at least three.  The frozen fourth layer
therefore needs at least 42+6=48 modifications, with gaps 4,5,6 over B_4^+
for n=7,n=8,n>=9.  This is a lower bound, not an exact minimum or a general
nonsharpness theorem.  No saved target or solver is used, and no actual stable
chain is constructed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import fourth_layer_entry_barrier as barrier
from typeb.rowmotion import fourth_layer_low_cost_funnel as low
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import post_extremal_census as pec
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
VerificationError = low.VerificationError
require = low.require
LABELS = barrier.LABELS


def validate_order(n: int) -> None:
    low.validate_order(n)


def second_funnel_vertex(n: int) -> Partition:
    validate_order(n)
    return (2 * n - 5, 5, 2, 1)


def _at_sizes(chain: list[Partition], sizes: range) -> dict[int, Partition]:
    by_size = {sum(p): p for p in chain}
    return {size: by_size[size] for size in sizes}


def excursion_certificate(n: int, frozen: set[Partition] | None = None) -> dict:
    """Closed actions and explicit owners; detailed orders may pass the full frozen set."""
    validate_order(n)
    X = 2 * n - 5
    Q = low.funnel_vertex(n)
    R = second_funnel_vertex(n)
    B_X = (X, 3, 2, 1)
    first_from_B = (X + 1, 3, 2, 1)
    first_from_Q = (X + 1, 4, 2, 1)
    blocked_return = (X, 4, 3, 1)

    one_cost = [(X - 1, 3, 2, 1), (X - 1, 4, 2, 1), Q]
    two_to_Q = [(X - 2, 3, 2, 1), (X - 2, 4, 2, 1),
                (X - 1, 4, 2, 1), Q]
    two_to_R = [(X - 1, 3, 2, 1), (X - 1, 4, 2, 1),
                (X - 1, 5, 2, 1), R]
    blocked = [(X - 1, 3, 2, 1), (X - 1, 4, 2, 1),
               (X - 1, 4, 3, 1), blocked_return]
    expected_actions = {
        "one_cost_to_Q": [2, 1],
        "two_cost_to_Q": [2, 1, 1],
        "two_cost_direct_to_R": [2, 2, 1],
        "two_cost_blocked_third_row_return": [2, 3, 1],
    }
    paths = {
        "one_cost_to_Q": one_cost,
        "two_cost_to_Q": two_to_Q,
        "two_cost_direct_to_R": two_to_R,
        "two_cost_blocked_third_row_return": blocked,
    }
    expected_defects = {
        "one_cost_to_Q": [4, 5, 4],
        "two_cost_to_Q": [4, 5, 5, 4],
        "two_cost_direct_to_R": [4, 5, 5, 4],
        "two_cost_blocked_third_row_return": [4, 5, 5, 4],
    }
    records = {}
    for name, path in paths.items():
        for parent, action, child in zip(path, expected_actions[name], path[1:]):
            require(third.apply_action(n, parent, action) == child,
                    (n, name, parent, action, child))
        defects = [third._simple_defect(n, p) for p in path]
        require(defects == expected_defects[name], (n, name, defects))
        if frozen is not None:
            require(all(p not in frozen for p in path[:-1]), (n, name, "prefix frozen"))
        records[name] = {
            "vertices": [list(p) for p in path],
            "actions": expected_actions[name], "simple_defects": defects,
            "cost": defects.count(5),
            "terminal": list(path[-1]),
            "terminal_frozen": name == "two_cost_blocked_third_row_return",
        }
    require(records["one_cost_to_Q"]["cost"] == 1, (n, "one-cost cost"))
    require(records["two_cost_to_Q"]["cost"] == 2, (n, "two-to-Q cost"))
    require(records["two_cost_direct_to_R"]["cost"] == 2, (n, "two-to-R cost"))
    require(records["two_cost_blocked_third_row_return"]["cost"] == 2,
            (n, "blocked cost"))
    require(blocked_return in op.one_part_chain(n, 4), (n, "blocked return owner"))
    if frozen is not None:
        require(blocked_return in frozen and R not in frozen and Q not in frozen,
                (n, "funnel freezing"))

    # These are all legal exits; no illegal action is silently omitted.
    require(lf_children(n, B_X) == [first_from_B, Q], (n, "B_X exits"))
    require(lf_children(n, Q) == [first_from_Q, R, blocked_return],
            (n, "Q exits"))
    require(first_from_B in third.third_layer_chain(n, (3,)), (n, "B first owner"))
    require(first_from_Q in third.third_layer_chain(n, (3,)), (n, "Q first owner"))
    if frozen is not None:
        require(first_from_B in frozen and first_from_Q in frozen,
                (n, "first exits frozen"))
    require(third._simple_defect(n, first_from_B) == 3, (n, "B first defect"))
    require(third._simple_defect(n, first_from_Q) == 3, (n, "Q first defect"))
    require(third._simple_defect(n, R) == 4, (n, "R defect"))

    old_four = _at_sizes(tri.canonical_chain(n, 4), range(2 * n + 2, 2 * n + 4))
    new_four = _at_sizes(op.one_part_chain(n, 4), range(2 * n + 2, 2 * n + 4))
    third_three = _at_sizes(third.third_layer_chain(n, (3,)),
                            range(2 * n + 2, 2 * n + 4))
    require(old_four == {2 * n + 2: (X, 7), 2 * n + 3: (X, 8)},
            (n, "old four at funnel sizes"))
    require(new_four == {2 * n + 2: (X, 4, 3), 2 * n + 3: blocked_return},
            (n, "new four at funnel sizes"))
    require(third_three == {2 * n + 2: first_from_B,
                            2 * n + 3: first_from_Q},
            (n, "third three at funnel sizes"))
    return {
        "X": X, "Q": list(Q), "R": list(R),
        "Q_size": 2 * n + 2, "R_size": 2 * n + 3,
        "excursions": records,
        "B_X_legal_exits": [list(first_from_B), list(Q)],
        "Q_legal_exits": [list(first_from_Q), list(R), list(blocked_return)],
        "only_unfrozen_exit_from_B_X": list(Q),
        "only_unfrozen_exit_from_Q": list(R),
        "blocked_return_owner": "Round-77 one-part (4) chain",
        "first_exit_owner": "Round-76 third-layer (3) chain",
        "same_size_old_hook_vertices": {str(k): list(v) for k, v in old_four.items()},
        "same_size_round_77_vertices": {str(k): list(v) for k, v in new_four.items()},
        "same_size_round_76_third_vertices": {str(k): list(v) for k, v in third_three.items()},
    }


def lf_children(n: int, partition: Partition) -> list[Partition]:
    """Local import-free alias kept separate for independent test replacement."""
    return low._children(n, partition)


def grid_wall_certificate(n: int) -> dict:
    """Arithmetic showing why cost two cannot make a grid detour around the wall."""
    validate_order(n)
    X = 2 * n - 5
    wall = barrier.wall_certificate(n)
    for label in LABELS:
        for entry in barrier.GRID_ENTRIES[label]:
            require(entry[0] < 7, (n, label, entry))
    # If the first charged action starts at x<=6, at most two subsequent row-one
    # actions can occur before the budget is exhausted, so the return has x<=8<X.
    # If it starts at x>=X-2, the preceding zero-cost grid segment meets x=7;
    # at n=7 the start x=X-2=7 itself is frozen.
    require(X >= 9 and X - 2 >= 7, (n, "wall arithmetic"))
    return {
        "wall": wall,
        "first_charge_before_wall_has_first_row_at_most": 6,
        "maximum_first_row_after_two_further_actions": 8,
        "X_at_least": 9,
        "late_grid_excursion_requires_zero_cost_wall_crossing": True,
        "n_7_late_start_wall_vertices": [list(p) for p in barrier.WALL],
        "all_grid_paths_of_cost_at_most_two_excluded": True,
    }


def lower_bound_certificate(n: int) -> dict:
    validate_order(n)
    base = sp.layer_bound(4)["layer_modification_lower_bound"]
    B_plus = pec.strengthened_layer_bound(n, 4)["B_r_plus"]
    require(base == 42 and B_plus == max(42, 51 - n), (n, base, B_plus))
    # Sorted costs c0<=c1<=c2 now satisfy c1,c2>=3.
    minimum_extra_sum = 0 + 3 + 3
    frozen = base + minimum_extra_sum
    require(frozen == 48 and frozen >= B_plus, (n, frozen, B_plus))
    expected_gap = {7: 4, 8: 5}.get(n, 6)
    require(frozen - B_plus == expected_gap, (n, frozen, B_plus))
    return {
        "B_4": base, "B_4_plus": B_plus,
        "baseline_modifications": {"old_hook": 9, "round_77_one_part": 7,
                                   "remaining_formal_suffixes": 8 + 9 + 9},
        "maximum_number_of_prefixes_with_cost_at_most_two": 1,
        "other_two_prefix_costs_at_least": 3,
        "minimum_additional_prefix_cost_sum": minimum_extra_sum,
        "frozen_fourth_layer_lower_bound": frozen,
        "gap_over_B_4_plus": frozen - B_plus,
        "improvement_over_round_79_lower_bound": frozen - 46,
        "improvement_over_round_78_lower_bound": frozen - 44,
        "exact_frozen_minimum_claimed": False,
        "general_B_4_plus_nonsharpness_claimed": False,
    }


def two_cost_layers(n: int, label: Partition,
                    frozen: set[Partition] | None = None) -> list[dict]:
    """Finite detailed replay through R_n, retaining every state and cost."""
    require(type(n) is int and 7 <= n <= 16, n)
    require(type(label) is tuple and label in LABELS, label)
    frozen = barrier._frozen_family(n) if frozen is None else frozen
    size = 8 + label[0]
    current: set[tuple[Partition, int]] = set()
    for vertex in barrier.strict_partitions_of_size(n, size):
        if vertex in frozen:
            continue
        cost = int(third._simple_defect(n, vertex) != 4)
        if cost <= 2:
            current.add((vertex, cost))
    require(current, (n, label, "no available entry"))
    layers = []

    def record(size_value: int, states: set[tuple[Partition, int]]) -> dict:
        return {"size": size_value, "state_count": len(states),
                "states": [{"vertex": list(p), "cost": cost}
                           for p, cost in sorted(states)]}

    layers.append(record(size, current))
    terminal_size = 2 * n + 3
    while size < terminal_size:
        following: set[tuple[Partition, int]] = set()
        for vertex, cost in current:
            for child in low._children(n, vertex):
                if child in frozen:
                    continue
                new_cost = cost + int(third._simple_defect(n, child) != 4)
                if new_cost <= 2:
                    following.add((child, new_cost))
        current = following
        size += 1
        require(current, (n, label, size, "two-cost channel died before R"))
        layers.append(record(size, current))
    R = second_funnel_vertex(n)
    expected = {(R, 0), (R, 1), (R, 2)}
    require(current == expected, (n, label, current, expected))
    return layers


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 7 <= n <= 16, n)
    frozen = barrier._frozen_family(n)
    owners = low._owner_chains(n)
    entries = [low.entry_census(n, label, owners) for label in LABELS]
    graphs = {}
    for label in LABELS:
        layers = two_cost_layers(n, label, frozen)
        graphs[str(list(label))] = layers
        final = layers[-1]["states"]
        require([(row["vertex"], row["cost"]) for row in final] ==
                [(list(second_funnel_vertex(n)), cost) for cost in range(3)],
                (n, label, final))
    R = second_funnel_vertex(n)
    require(R not in frozen, (n, R, "second funnel frozen"))
    return {
        "n": n, "entries": entries,
        "excursions": excursion_certificate(n, frozen),
        "grid_wall": grid_wall_certificate(n),
        "two_cost_graphs": graphs,
        "R_avoids_complete_frozen_family": True,
        "all_three_labels_have_identical_R_states": True,
        "lower_bound": lower_bound_certificate(n),
    }


def formula_order_certificate(n: int) -> dict:
    validate_order(n)
    owners = low._owner_chains(n)
    entries = [low.entry_census(n, label, owners) for label in LABELS]
    return {
        "n": n, "entries": entries,
        "excursions": excursion_certificate(n),
        "grid_wall": grid_wall_certificate(n),
        "symbolic_argument": {
            "before_X_defect_four": "r=4 and w>4",
            "charged_excursion": "even-row sum becomes at least five and cannot decrease",
            "return_before_X_impossible": "w>4 and r>=5 imply simple defect at least five",
            "grid": "early charge cannot reach X; late charge has a zero-cost wall prefix",
            "B_second_action_row_one": "start X-2 and return to Q",
            "B_second_action_row_two": "start X-1 and return directly to R",
            "B_second_action_row_three": "start X-1 and hit frozen (X,4,3,1)",
            "Q_exit": "first and third rows frozen; second row reaches R",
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
                detail["excursions"] == formula["excursions"] and
                detail["grid_wall"] == formula["grid_wall"] and
                detail["lower_bound"] == formula["lower_bound"],
                (detail["n"], "detail/formula mismatch"))
    return {
        "metadata": {
            "witness_kind": "fourth-layer-two-cost-funnel-round80-v1",
            "round": 80, "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "scope": "n>=7; frozen fourth-layer prefixes through size n^2-11",
            "at_most_one_prefix_with_cost_at_most_two": True,
            "frozen_fourth_layer_lower_bound": 48,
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
            "finite_graph_cost_budget": 2,
            "finite_graph_terminal_size": "2n+3, strictly before n^2-11",
            "arbitrary_order_proof": "charged-excursion return criterion, grid wall, B excursions and Q exit occupancy",
            "project_dependencies": [
                "fourth_layer_low_cost_funnel.py", "fourth_layer_entry_barrier.py",
                "one_part_stable_transport.py", "post_extremal_census.py",
                "stable_partition_defect_bound.py", "third_layer_double_transport.py",
                "triangular_layer_transport.py",
            ],
        },
        "definitions": {
            "remaining_labels": [list(label) for label in LABELS],
            "prefix_cost": "number of vertices with simple defect different from four",
            "first_funnel": "(2n-5,4,2,1) at size 2n+2",
            "second_funnel": "(2n-5,5,2,1) at size 2n+3",
            "baseline_modifications": "9+7+8+9+9=42",
            "cost_sorting": "c0<=c1<=c2; c1>=3 and c2>=3",
        },
        "detailed_orders": detailed, "formula_orders": formulas,
        "summary": {
            "detailed_order_count": len(detailed),
            "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n,
            "maximum_formula_order": formula_max_n,
            "second_funnel_size_formula": "2n+3",
            "at_most_one_prefix_with_cost_at_most_two": True,
            "minimum_additional_prefix_cost_sum": 6,
            "frozen_fourth_layer_lower_bound": 48,
            "gap_over_B_4_plus_at_orders_7_8_and_at_least_9": [4, 5, 6],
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
