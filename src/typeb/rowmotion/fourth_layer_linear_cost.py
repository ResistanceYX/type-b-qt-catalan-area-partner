#!/usr/bin/env python3
"""Round 81: a common low-cost trunk and a linear frozen fourth-layer bound.

For n>=7, put X=2n-5 and K=X-7.  In the same frozen model as Rounds 78--80,
every completable remaining fourth-layer prefix of cost at most K passes
through B_7=(7,3,2,1) at size 13.  Hence at most one of three disjoint prefixes
has cost at most K; the other two cost at least K+1 each.  The frozen layer
therefore needs at least 42+2(K+1)=4n+20 modifications.

Three explicit, pairwise-disjoint entry-to-first-return segments attain total
cost 2(K+1)=4n-22: a zero-cost type-B segment, a second-row grid excursion,
and a fourth-row grid excursion.  This makes the entry-to-first-return network
bound sharp, but the displayed triple cannot jointly extend beyond its type-B
terminal.  No complete prefix minimum, complete stable chain, general
nonsharpness theorem, or original-problem solution is claimed.  Neither the
construction nor verification reads saved targets or calls a solver.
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
ASSIGNMENT = {
    (3, 1): "fourth_row_grid",
    (2, 2): "second_row_grid",
    (2, 1, 1): "type_B",
}


def validate_order(n: int) -> None:
    low.validate_order(n)


def parameters(n: int) -> dict[str, int]:
    validate_order(n)
    X = 2 * n - 5
    K = X - 7
    L = K + 1
    require(K >= 2 and L == 2 * n - 11, (n, X, K, L))
    return {"n": n, "N": n * n, "X": X, "K": K, "L": L}


def common_trunk_vertex(n: int) -> Partition:
    validate_order(n)
    return (7, 3, 2, 1)


def _fill_first_row(n: int, start: Partition) -> list[Partition]:
    X = parameters(n)["X"]
    member = start
    members = [member]
    while member[0] < X:
        member = third.apply_action(n, member, 1)
        members.append(member)
    return members


def transport_paths(n: int) -> dict[Partition, tuple[Partition, ...]]:
    """Closed entry-to-first-return segments; no path search is performed."""
    par = parameters(n)
    X = par["X"]
    type_b = tuple(_fill_first_row(n, (4, 3, 2, 1)))

    second = [(5, 4, 1), (6, 4, 1)]
    charged = third.apply_action(n, (6, 4, 1), 2)
    require(charged == (6, 5, 1), (n, charged))
    second += _fill_first_row(n, charged)
    second_row = tuple(second)

    fourth = [(5, 4, 2), (6, 4, 2)]
    charged = third.apply_action(n, (6, 4, 2), 4)
    require(charged == (6, 4, 2, 1), (n, charged))
    fourth += _fill_first_row(n, charged)
    fourth_row = tuple(fourth)

    result = {
        (3, 1): fourth_row,
        (2, 2): second_row,
        (2, 1, 1): type_b,
    }
    expected_terminals = {
        (3, 1): (X, 4, 2, 1),
        (2, 2): (X, 5, 1),
        (2, 1, 1): (X, 3, 2, 1),
    }
    for label, members in result.items():
        require(label in LABELS and members[0] in low.AVAILABLE[label],
                (n, label, members[0]))
        require(members[-1] == expected_terminals[label], (n, label, members[-1]))
        require(len(members) == 2 * n - 8, (n, label, len(members)))
        require(all(members[i + 1] in low._children(n, members[i])
                    for i in range(len(members) - 1)), (n, label, "edge"))
        require([sum(p) for p in members] ==
                list(range(sum(members[0]), sum(members[-1]) + 1)),
                (n, label, "sizes"))
    return result


def path_cost(n: int, members: tuple[Partition, ...]) -> int:
    validate_order(n)
    return sum(third._simple_defect(n, p) != 4 for p in members)


def _path_record(n: int, label: Partition, members: tuple[Partition, ...],
                 detailed: bool) -> dict:
    X = parameters(n)["X"]
    defects = [third._simple_defect(n, p) for p in members]
    expected_cost = 0 if label == (2, 1, 1) else parameters(n)["L"]
    require(defects[-1] == 4 and members[-1][0] == X, (n, label, "return"))
    require(all(p[0] < X or defect == 4 for p, defect in zip(members, defects)),
            (n, label, "pre-X defect-four"))
    require(path_cost(n, members) == expected_cost, (n, label, defects))
    actions = []
    for parent, child in zip(members, members[1:]):
        matches = [a for a in range(1, len(parent) + 2)
                   if (lambda value: value == child)(_safe_action(n, parent, a))]
        require(len(matches) == 1, (n, label, parent, child, matches))
        actions.append(matches[0])
    row = {
        "label": list(label), "channel": ASSIGNMENT[label],
        "entry": list(members[0]), "terminal": list(members[-1]),
        "entry_size": sum(members[0]), "terminal_size": sum(members[-1]),
        "vertex_count": len(members), "cost": expected_cost,
        "defects_are_only_four_or_five": set(defects) <= {4, 5},
        "actions": actions,
    }
    if detailed:
        row["vertices"] = [list(p) for p in members]
        row["simple_defects"] = defects
    return row


def _safe_action(n: int, partition: Partition, action: int) -> Partition | None:
    try:
        return third.apply_action(n, partition, action)
    except VerificationError:
        return None


def common_trunk_certificate(n: int) -> dict:
    par = parameters(n)
    X, K = par["X"], par["K"]
    B = common_trunk_vertex(n)
    require(sum(B) == 13 and third._simple_defect(n, B) == 4, (n, B))
    terminals = pec.post_extremal_vertices(n, 4)
    require(all(sum(p) == n * n - 11 and third._simple_defect(n, p) == 4
                for p in terminals), (n, "post-extremal terminal"))
    require(n * n - 11 > 13, (n, "trunk lies strictly inside prefix"))
    # A first charge does not increase row one.  If there are c charged vertices
    # before the first defect-four return, at most c subsequent edges can raise
    # row one: c-1 edges between charged vertices and one return edge.
    require(X - K == 7 and X - 6 == K + 1, (n, "return arithmetic"))
    for x in range(4, 7):
        require(x + K < X, (n, x, "early charge cannot return"))
    for x in range(7, X):
        require(7 <= x and x + K >= X, (n, x, "B trunk criterion"))
    entries = [low.entry_census(n, label) for label in LABELS]
    return {
        "common_vertex": list(B), "common_size": 13,
        "cost_budget_K": K, "next_budget_L": K + 1,
        "terminal_size": n * n - 11,
        "all_post_extremal_terminals_have_old_defect_four": True,
        "grid_late_charge_crosses_round_78_wall": True,
        "grid_early_charge_satisfies_x_plus_c_at_most_x_plus_K_less_than_X": True,
        "type_B_first_charge_satisfies_x_at_least_X_minus_c": True,
        "therefore_zero_cost_B_prefix_reaches_first_row_at_least_seven": True,
        "at_most_one_disjoint_prefix_has_cost_at_most_K": True,
        "entries": entries,
    }


def early_frozen_avoidance_certificate(n: int) -> dict:
    """Symbolic owner classification, plus explicit early-chain comparisons."""
    par = parameters(n)
    maximum = 2 * n + 2
    paths = transport_paths(n)
    new = set().union(*(set(members) for members in paths.values()))
    require(all(sum(p) <= maximum for p in new), (n, "early size"))
    require(all(third._simple_defect(n, p) in (4, 5) for p in new),
            (n, "only old defects four and five"))

    # Every modified canonical/third/one-part suffix starts above `maximum`.
    canonical_boundary_min = min(n * n - d * (d + 1) // 2 + 1
                                 for d in range(1, n))
    one_part_suffix_min = min(n * n - r * (r + 1) // 2
                              for r in range(4, n - 2))
    third_suffix_min = n * n - 6
    require(min(canonical_boundary_min, one_part_suffix_min, third_suffix_min) >
            maximum, (n, canonical_boundary_min, one_part_suffix_min, maximum))

    # Below the modified suffixes, low layers have old defect at most three and
    # layers r>=6 have old defect at least six.  Only canonical/one-part layers
    # four and five need direct shape comparisons.  Their relevant interiors
    # are respectively two-row, (x,4,3), and (x,5,4) type channels.
    comparisons = {}
    for d in (4, 5):
        early = [p for p in tri.canonical_interior(n, d) if sum(p) <= maximum]
        require(early and all((len(p) == 2 and p[1] >= d) or
                              (n == 7 and d == 5 and p == (8, 7, 1))
                              for p in early), (n, d, "canonical early shape"))
        require(not (new & set(early)), (n, d, "canonical collision"))
        comparisons[f"canonical_{d}"] = {
            "vertex_count": len(early), "entry": list(early[0]),
            "last": list(early[-1]), "all_two_rows": True,
        }
    for r in (4, 5):
        if r > n - 3:
            continue
        early = [p for p in op.one_part_prefix(n, r) if sum(p) <= maximum]
        require(early and not (new & set(early)), (n, r, "one-part collision"))
        if r == 4:
            require(all(len(p) == 3 and p[1] == 4 and
                        (p[2] in (1, 2) or p[2] == 3) for p in early),
                    (n, "one-part four early shape"))
        else:
            require(all(len(p) == 3 and p[1] == 5 and p[2] >= 2 for p in early),
                    (n, "one-part five early shape"))
        comparisons[f"one_part_{r}"] = {
            "vertex_count": len(early), "entry": list(early[0]),
            "last": list(early[-1]),
        }
    return {
        "maximum_new_size": maximum,
        "new_old_defects": [4, 5],
        "canonical_boundary_minimum_size": canonical_boundary_min,
        "one_part_suffix_minimum_size": one_part_suffix_min,
        "third_suffix_minimum_size": third_suffix_min,
        "modified_suffixes_start_above_new_segments": True,
        "low_layers_excluded_by_old_defect_at_most_three": True,
        "layers_at_least_six_excluded_by_old_defect": True,
        "explicit_comparisons": comparisons,
        "all_three_segments_avoid_complete_frozen_family": True,
    }


def continuation_obstruction_certificate(n: int) -> dict:
    """The displayed optimum is not directly extendable as a disjoint triple."""
    paths = transport_paths(n)
    B = paths[(2, 1, 1)][-1]
    Q = paths[(3, 1)][-1]
    children = low._children(n, B)
    first = (B[0] + 1, 3, 2, 1)
    require(children == [first, Q], (n, children))
    require(first in third.third_layer_chain(n, (3,)), (n, first))
    require(Q in paths[(3, 1)] and sum(Q) == sum(B) + 1, (n, Q))
    return {
        "type_B_terminal": list(B), "legal_children": [list(p) for p in children],
        "first_child_frozen_by_round_76": True,
        "second_child_already_used_by_fourth_row_segment": list(Q),
        "displayed_triple_can_jointly_extend_without_rewiring": False,
        "other_optimal_triples_or_rewiring_excluded": False,
    }


def transport_certificate(n: int, detailed: bool = False) -> dict:
    paths = transport_paths(n)
    member_sets = {label: set(members) for label, members in paths.items()}
    for i, label in enumerate(LABELS):
        for other in LABELS[:i]:
            require(not (member_sets[label] & member_sets[other]),
                    (n, label, other, "new segment collision"))
    rows = {str(list(label)): _path_record(n, label, paths[label], detailed)
            for label in LABELS}
    costs = [row["cost"] for row in rows.values()]
    L = parameters(n)["L"]
    require(costs == [L, L, 0] and sum(costs) == 2 * L, (n, costs))
    avoidance = early_frozen_avoidance_certificate(n)
    if detailed:
        frozen = barrier._frozen_family(n)
        require(not (set().union(*member_sets.values()) & frozen),
                (n, "complete frozen collision"))
    return {
        "paths": rows, "pairwise_vertex_disjoint": True,
        "costs_in_label_order": costs, "total_cost": sum(costs),
        "sharp_entry_to_first_return_total_cost": 2 * L,
        "frozen_avoidance": avoidance,
        "complete_frozen_set_checked": detailed,
        "continuation_obstruction": continuation_obstruction_certificate(n),
        "complete_prefixes_constructed": False,
        "complete_stable_chains_constructed": 0,
    }


def lower_bound_certificate(n: int) -> dict:
    par = parameters(n)
    K, L = par["K"], par["L"]
    base = sp.layer_bound(4)["layer_modification_lower_bound"]
    B_plus = pec.strengthened_layer_bound(n, 4)["B_r_plus"]
    require(base == 42 and B_plus == max(42, 51 - n), (n, base, B_plus))
    extra = 2 * L
    frozen = base + extra
    require(extra == 4 * n - 22 and frozen == 4 * n + 20, (n, extra, frozen))
    require(frozen >= B_plus, (n, frozen, B_plus))
    expected_gap = {7: 4, 8: 9}.get(n, 4 * n - 22)
    require(frozen - B_plus == expected_gap, (n, frozen, B_plus))
    return {
        "B_4": base, "B_4_plus": B_plus,
        "baseline_modifications": {"old_hook": 9, "round_77_one_part": 7,
                                   "remaining_formal_suffixes": 8 + 9 + 9},
        "maximum_number_of_prefixes_with_cost_at_most_K": 1,
        "other_two_prefix_costs_at_least": L,
        "minimum_additional_prefix_cost_sum": extra,
        "frozen_fourth_layer_lower_bound": frozen,
        "gap_over_B_4_plus": frozen - B_plus,
        "improvement_over_round_80_lower_bound": frozen - 48,
        "entry_to_first_return_minimum_is_sharp": True,
        "complete_prefix_minimum_is_sharp": False,
        "exact_frozen_minimum_claimed": False,
        "general_B_4_plus_nonsharpness_claimed": False,
    }


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 7 <= n <= 16, n)
    return {
        "n": n, "trunk": common_trunk_certificate(n),
        "transport": transport_certificate(n, detailed=True),
        "lower_bound": lower_bound_certificate(n),
    }


def formula_order_certificate(n: int) -> dict:
    validate_order(n)
    return {
        "n": n, "trunk": common_trunk_certificate(n),
        "transport": transport_certificate(n, detailed=False),
        "lower_bound": lower_bound_certificate(n),
    }


def build_analysis(max_n: int = 12, formula_max_n: int = 60) -> dict:
    require(type(max_n) is int and 7 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 100,
            (max_n, formula_max_n))
    detailed = [detailed_order_certificate(n) for n in range(7, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(7, formula_max_n + 1)]
    for detail, formula in zip(detailed, formulas):
        require(detail["trunk"] == formula["trunk"] and
                detail["lower_bound"] == formula["lower_bound"],
                (detail["n"], "detail/formula mismatch"))
        for label in LABELS:
            key = str(list(label))
            left = detail["transport"]["paths"][key].copy()
            right = formula["transport"]["paths"][key].copy()
            left.pop("vertices"), left.pop("simple_defects")
            require(left == right, (detail["n"], label, "path formula mismatch"))
    return {
        "metadata": {
            "witness_kind": "fourth-layer-linear-cost-round81-v1",
            "round": 81, "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "scope": "n>=7; frozen fourth layer and entry-to-first-return segments",
            "at_most_one_prefix_with_cost_at_most_K": True,
            "frozen_fourth_layer_lower_bound_formula": "4n+20",
            "entry_to_first_return_minimum_formula": "4n-22",
            "entry_to_first_return_minimum_proved_sharp": True,
            "displayed_optimal_triple_directly_extendable": False,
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
            "construction": "three closed row-action formulas; no path search",
            "arbitrary_order_proof": "return-window arithmetic, B_7 trunk, and early-owner shape classification",
            "project_dependencies": [
                "fourth_layer_entry_barrier.py", "fourth_layer_low_cost_funnel.py",
                "one_part_stable_transport.py", "post_extremal_census.py",
                "stable_partition_defect_bound.py", "third_layer_double_transport.py",
                "triangular_layer_transport.py",
            ],
        },
        "definitions": {
            "remaining_labels": [list(label) for label in LABELS],
            "label_assignment": {str(list(k)): v for k, v in ASSIGNMENT.items()},
            "X": "2n-5", "K": "X-7=2n-12", "L": "K+1=2n-11",
            "common_trunk": "(7,3,2,1) at size 13",
            "prefix_cost": "number of vertices through size n^2-11 with simple defect different from four",
            "first_return": "first old-defect-four vertex with first row X",
            "baseline_modifications": "9+7+8+9+9=42",
            "cost_sorting": "c0<=c1<=c2; c1>=K+1 and c2>=K+1",
        },
        "detailed_orders": detailed, "formula_orders": formulas,
        "summary": {
            "detailed_order_count": len(detailed),
            "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n,
            "maximum_formula_order": formula_max_n,
            "common_trunk_size": 13,
            "at_most_one_prefix_with_cost_at_most_K": True,
            "minimum_additional_prefix_cost_sum_formula": "4n-22",
            "frozen_fourth_layer_lower_bound_formula": "4n+20",
            "gap_over_B_4_plus_at_orders_7_8_and_at_least_9": [4, 9, "4n-22"],
            "entry_to_first_return_minimum_is_sharp": True,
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
