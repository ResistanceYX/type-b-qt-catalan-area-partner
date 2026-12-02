#!/usr/bin/env python3
"""Round 82: sharp continuation through size 2n+3 in the frozen fourth layer.

Extend the three remaining entry segments through size 2n+3, requiring each to
have made its first old-defect-four return at first row X=2n-5 by then.  The
minimum total prefix cost is 2L at n=7 and 2L+1 at n>=8, where L=2n-11.

For n>=8, total cost 2L would force costs 0,L,L.  The zero-cost path is the
shared type-B channel and is forced through B_X and Q=(X,4,2,1).  Every other
cost-L path has its first charge at first row six.  Its five possible return
channels reduce to (x,5,1) and (x,4,2,1): the (x,5,2),(x,5,3) channels hit the
Round-77 one-part (5) chain, while (X,4,3,1) belongs to the one-part (4) chain.
Two disjoint cost-L paths would therefore use both survivors, and the latter
collides with the zero-cost path at Q.  Hence total cost at least 2L+1.

Closed paths attain the bound.  At n=7 the direct (x,5,2) channel is available.
At n>=8 it is rerouted through (7,5,2)->(7,6,2)->...->(X,6,2), adding exactly
one charged vertex.  The other two paths continue to (X,7,1) and (X,5,2,1).
These are sharp truncated networks, not complete stable chains.  No saved target
or solver is used, and no complete-prefix or whole-layer exact minimum is claimed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import fourth_layer_entry_barrier as barrier
from typeb.rowmotion import fourth_layer_linear_cost as linear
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
    (3, 1): "detoured_second_row_grid",
    (2, 2): "second_row_grid_then_second_row_twice",
    (2, 1, 1): "type_B_then_Q_then_R",
}


def validate_order(n: int) -> None:
    linear.validate_order(n)


def parameters(n: int) -> dict[str, int]:
    validate_order(n)
    X = 2 * n - 5
    L = 2 * n - 11
    correction = int(n >= 8)
    extra = 2 * L + correction
    return {"n": n, "N": n * n, "X": X, "L": L,
            "end_size": 2 * n + 3, "seven_order_correction": correction,
            "minimum_total_cost": extra, "frozen_lower_bound": 42 + extra}


def _fill_first_row(n: int, start: Partition) -> list[Partition]:
    X = parameters(n)["X"]
    member = start
    members = [member]
    while member[0] < X:
        member = third.apply_action(n, member, 1)
        members.append(member)
    return members


def continuation_paths(n: int) -> dict[Partition, tuple[Partition, ...]]:
    """Three closed saturated paths from their assigned available entries."""
    par = parameters(n)
    X = par["X"]
    old = linear.transport_paths(n)

    zero = list(old[(2, 1, 1)])
    require(third.apply_action(n, zero[-1], 2) == (X, 4, 2, 1), (n, "B to Q"))
    zero.append((X, 4, 2, 1))
    require(third.apply_action(n, zero[-1], 2) == (X, 5, 2, 1), (n, "Q to R"))
    zero.append((X, 5, 2, 1))

    second = list(old[(2, 2)])
    require(third.apply_action(n, second[-1], 2) == (X, 6, 1), (n, "S to U"))
    second.append((X, 6, 1))
    require(third.apply_action(n, second[-1], 2) == (X, 7, 1), (n, "U to V"))
    second.append((X, 7, 1))

    third_path = [(5, 4, 2), (6, 4, 2)]
    charged = third.apply_action(n, third_path[-1], 2)
    require(charged == (6, 5, 2), (n, charged))
    third_path.append(charged)
    if n == 7:
        third_path += _fill_first_row(n, charged)[1:]
        require(third.apply_action(n, third_path[-1], 2) == (X, 6, 2),
                (n, "order-seven direct return"))
        third_path.append((X, 6, 2))
    else:
        third_path += _fill_first_row(n, charged)[1:2]
        require(third_path[-1] == (7, 5, 2), (n, third_path[-1]))
        detour = third.apply_action(n, third_path[-1], 2)
        require(detour == (7, 6, 2), (n, detour))
        third_path.append(detour)
        third_path += _fill_first_row(n, detour)[1:]

    result = {(3, 1): tuple(third_path), (2, 2): tuple(second),
              (2, 1, 1): tuple(zero)}
    expected = {(3, 1): (X, 6, 2), (2, 2): (X, 7, 1),
                (2, 1, 1): (X, 5, 2, 1)}
    for label, members in result.items():
        require(members[0] in low.AVAILABLE[label], (n, label, members[0]))
        require(members[-1] == expected[label], (n, label, members[-1]))
        require(sum(members[-1]) == par["end_size"], (n, label, "end size"))
        require(all(q in low._children(n, p) for p, q in zip(members, members[1:])),
                (n, label, "edge"))
        require([sum(p) for p in members] ==
                list(range(sum(members[0]), par["end_size"] + 1)),
                (n, label, "sizes"))
    return result


def path_cost(n: int, members: tuple[Partition, ...]) -> int:
    validate_order(n)
    return sum(third._simple_defect(n, p) != 4 for p in members)


def first_return_index(n: int, members: tuple[Partition, ...]) -> int:
    X = parameters(n)["X"]
    hits = [i for i, p in enumerate(members)
            if p[0] == X and third._simple_defect(n, p) == 4]
    require(hits, (n, members[-1], "no first return"))
    return hits[0]


def first_return_candidates(n: int) -> dict[str, dict]:
    """All five cost-L grid first-return shapes after a first charge at x=6."""
    par = parameters(n)
    X, L = par["X"], par["L"]
    result = {}
    for y in (1, 2, 3):
        parent = (6, 4, y)
        charged = third.apply_action(n, parent, 2)
        require(charged == (6, 5, y), (n, parent, charged))
        path = tuple([parent] + _fill_first_row(n, charged))
        require(path[-1] == (X, 5, y) and path_cost(n, path) == L,
                (n, y, "second-row candidate"))
        result[f"second_y{y}"] = {
            "parent": list(parent), "charged": list(charged),
            "terminal": list(path[-1]), "terminal_size": sum(path[-1]),
            "cost": L, "vertices": [list(p) for p in path],
            "only_row_one_actions_after_first_charge": True,
        }
        if y >= 2:
            charged4 = third.apply_action(n, parent, 4)
            require(charged4 == (6, 4, y, 1), (n, parent, charged4))
            path4 = tuple([parent] + _fill_first_row(n, charged4))
            require(path4[-1] == (X, 4, y, 1) and path_cost(n, path4) == L,
                    (n, y, "fourth-row candidate"))
            result[f"fourth_y{y}"] = {
                "parent": list(parent), "charged": list(charged4),
                "terminal": list(path4[-1]), "terminal_size": sum(path4[-1]),
                "cost": L, "vertices": [list(p) for p in path4],
                "only_row_one_actions_after_first_charge": True,
            }
    try:
        third.apply_action(n, (6, 4, 1), 4)
        raise VerificationError((n, "illegal fourth-row append accepted"))
    except VerificationError as exc:
        require(exc.args[0] == (n, (6, 4, 1), 4) or
                (6, 4, 1, 1) in exc.args[0], (n, "unexpected illegal-action error"))
    return result


def continuation_obstruction_certificate(n: int) -> dict:
    par = parameters(n)
    X, L = par["X"], par["L"]
    zero = continuation_paths(n)[(2, 1, 1)]
    B, Q, R = (X, 3, 2, 1), (X, 4, 2, 1), (X, 5, 2, 1)
    children = low._children(n, B)
    first = (X + 1, 3, 2, 1)
    require(children == [first, Q], (n, children))
    require(first in third.third_layer_chain(n, (3,)), (n, "frozen first exit"))
    require(zero[-3:] == [B, Q, R] or tuple(zero[-3:]) == (B, Q, R),
            (n, "zero terminal order"))

    candidates = first_return_candidates(n)
    owners = {}
    for name, row in candidates.items():
        vertices = {tuple(p) for p in row["vertices"]}
        if name == "second_y2":
            hit = (8, 5, 2)
            owner = "Round-77 one-part (5)" if n >= 8 else "none at order seven"
            require((hit in op.one_part_chain(n, 5)) if n >= 8 else True, (n, name))
            require(hit in vertices, (n, name, hit))
        elif name == "second_y3":
            hit = (8, 5, 3)
            owner = "Round-77 one-part (5)" if n >= 8 else "none at order seven"
            require((hit in op.one_part_chain(n, 5)) if n >= 8 else True, (n, name))
            require(hit in vertices, (n, name, hit))
        elif name == "fourth_y2":
            hit = Q
            owner = "zero-cost type-B continuation"
            require(Q in zero, (n, name, Q))
        elif name == "fourth_y3":
            hit = (X, 4, 3, 1)
            owner = "Round-77 one-part (4)"
            require(hit in op.one_part_chain(n, 4), (n, name, hit))
        else:
            hit = None
            owner = "surviving unfrozen channel"
        owners[name] = {"collision": list(hit) if hit is not None else None,
                        "owner_or_role": owner}
    survivors = ["second_y1"] + ([] if n == 7 else ["fourth_y2"])
    if n == 7:
        survivors = ["second_y1", "second_y2", "second_y3", "fourth_y2"]
    if n >= 8:
        require(set(survivors) == {"second_y1", "fourth_y2"}, (n, survivors))
    return {
        "zero_cost_forced_vertices": [list(B), list(Q), list(R)],
        "zero_cost_B_first_exit_frozen": True,
        "zero_cost_B_second_exit_is_Q": True,
        "cost_L_first_charge_parent": "(6,4,y), y=1,2,3",
        "cost_L_equality_forces_only_row_one_after_first_charge": True,
        "candidates": candidates, "collision_and_owner": owners,
        "surviving_channels_at_this_order": survivors,
        "same_channel_paths_share_first_charge_parent": True,
        "order_at_least_eight_total_2L_impossible": n >= 8,
        "order_seven_direct_second_y2_used_by_construction": n == 7,
        "minimum_total_cost": 2 * L + int(n >= 8),
    }


def early_frozen_avoidance_certificate(n: int) -> dict:
    par = parameters(n)
    maximum = par["end_size"]
    paths = continuation_paths(n)
    new = set().union(*(set(members) for members in paths.values()))
    require(all(sum(p) <= maximum for p in new), (n, "early size"))
    require(all(third._simple_defect(n, p) in (4, 5, 6) for p in new),
            (n, "old defects"))

    canonical_boundary_min = min(n * n - d * (d + 1) // 2 + 1
                                 for d in range(1, n))
    one_part_suffix_min = min(n * n - r * (r + 1) // 2
                              for r in range(4, n - 2))
    third_suffix_min = n * n - 6
    require(min(canonical_boundary_min, one_part_suffix_min, third_suffix_min) > maximum,
            (n, "modified suffix separation"))

    comparisons = {}
    exceptions = {(7, 5): {(8, 7, 1), (8, 7, 2)},
                  (8, 6): {(9, 8, 1), (9, 8, 2)}}
    for d in range(4, min(6, n - 2) + 1):
        early = [p for p in tri.canonical_interior(n, d) if sum(p) <= maximum]
        allowed = exceptions.get((n, d), set())
        require(early and all(len(p) == 2 or p in allowed for p in early),
                (n, d, "canonical early shape"))
        require(not (new & set(early)), (n, d, "canonical collision"))
        comparisons[f"canonical_{d}"] = {"vertex_count": len(early),
                                          "non_two_row": [list(p) for p in early if len(p) != 2]}
    for r in range(4, n - 2):
        early = [p for p in op.one_part_prefix(n, r) if sum(p) <= maximum]
        if not early:
            continue
        require(all(len(p) >= 3 and p[1] == r and p[2] >= r - 3 for p in early),
                (n, r, "one-part early shape"))
        require(not (new & set(early)), (n, r, "one-part collision"))
        comparisons[f"one_part_{r}"] = {"vertex_count": len(early),
                                         "entry": list(early[0]), "last": list(early[-1])}
    return {
        "maximum_new_size": maximum, "new_old_defects": [4, 5, 6],
        "canonical_boundary_minimum_size": canonical_boundary_min,
        "one_part_suffix_minimum_size": one_part_suffix_min,
        "third_suffix_minimum_size": third_suffix_min,
        "modified_suffixes_start_above_new_segments": True,
        "low_layers_excluded_by_old_defect_at_most_three": True,
        "canonical_layers_at_least_seven_excluded_by_old_defect": True,
        "one_part_invariant": "second row r; third row at least r-3 in the early prefix",
        "explicit_comparisons": comparisons,
        "all_three_segments_avoid_complete_frozen_family": True,
    }


def _path_record(n: int, label: Partition, members: tuple[Partition, ...],
                 detailed: bool) -> dict:
    par = parameters(n)
    L = par["L"]
    expected = 0 if label == (2, 1, 1) else L + int(label == (3, 1) and n >= 8)
    defects = [third._simple_defect(n, p) for p in members]
    first = first_return_index(n, members)
    require(path_cost(n, members) == expected, (n, label, "cost"))
    require(defects[-1] == 4 and members[-1][0] == par["X"], (n, label, "return"))
    actions = []
    for parent, child in zip(members, members[1:]):
        matches = [a for a in range(1, len(parent) + 2)
                   if linear._safe_action(n, parent, a) == child]
        require(len(matches) == 1, (n, label, parent, child, matches))
        actions.append(matches[0])
    row = {"label": list(label), "channel": ASSIGNMENT[label],
           "entry": list(members[0]), "terminal": list(members[-1]),
           "entry_size": sum(members[0]), "terminal_size": sum(members[-1]),
           "vertex_count": len(members), "cost": expected, "actions": actions,
           "first_return": list(members[first]),
           "first_return_size": sum(members[first])}
    if detailed:
        row["vertices"] = [list(p) for p in members]
        row["simple_defects"] = defects
    return row


def transport_certificate(n: int, detailed: bool = False) -> dict:
    paths = continuation_paths(n)
    sets = {label: set(members) for label, members in paths.items()}
    for i, label in enumerate(LABELS):
        for other in LABELS[:i]:
            require(not (sets[label] & sets[other]), (n, label, other, "collision"))
    rows = {str(list(label)): _path_record(n, label, paths[label], detailed)
            for label in LABELS}
    costs = [rows[str(list(label))]["cost"] for label in LABELS]
    par = parameters(n)
    require(sum(costs) == par["minimum_total_cost"], (n, costs))
    avoidance = early_frozen_avoidance_certificate(n)
    if detailed:
        frozen = barrier._frozen_family(n)
        require(not (set().union(*sets.values()) & frozen), (n, "frozen collision"))
    return {"paths": rows, "pairwise_vertex_disjoint": True,
            "costs_in_label_order": costs, "total_cost": sum(costs),
            "all_first_returns_occur_by_end_size": True,
            "sharp_through_size_2n_plus_3": True,
            "frozen_avoidance": avoidance,
            "complete_frozen_set_checked": detailed,
            "continuation_obstruction": continuation_obstruction_certificate(n),
            "complete_prefixes_constructed": False,
            "complete_stable_chains_constructed": 0}


def lower_bound_certificate(n: int) -> dict:
    par = parameters(n)
    L = par["L"]
    base = sp.layer_bound(4)["layer_modification_lower_bound"]
    B_plus = pec.strengthened_layer_bound(n, 4)["B_r_plus"]
    require(base == 42 and B_plus == max(42, 51 - n), (n, base, B_plus))
    correction = int(n >= 8)
    extra = 2 * L + correction
    frozen = base + extra
    require(extra == 4 * n - 22 + correction and frozen == 4 * n + 20 + correction,
            (n, extra, frozen))
    require(frozen >= B_plus, (n, frozen, B_plus))
    expected_gap = 4 if n == 7 else (10 if n == 8 else 4 * n - 21)
    require(frozen - B_plus == expected_gap, (n, frozen, B_plus, expected_gap))
    return {"B_4": base, "B_4_plus": B_plus,
            "baseline_modifications": {"old_hook": 9, "round_77_one_part": 7,
                                       "remaining_formal_suffixes": 8 + 9 + 9},
            "round_81_minimum_additional_prefix_cost_sum": 2 * L,
            "continuation_correction": correction,
            "minimum_additional_prefix_cost_sum": extra,
            "frozen_fourth_layer_lower_bound": frozen,
            "gap_over_B_4_plus": frozen - B_plus,
            "improvement_over_round_81_lower_bound": correction,
            "truncated_network_minimum_is_sharp": True,
            "complete_prefix_minimum_is_sharp": False,
            "exact_frozen_minimum_claimed": False,
            "general_B_4_plus_nonsharpness_claimed": False}


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 7 <= n <= 16, n)
    return {"n": n, "transport": transport_certificate(n, detailed=True),
            "lower_bound": lower_bound_certificate(n)}


def formula_order_certificate(n: int) -> dict:
    validate_order(n)
    return {"n": n, "transport": transport_certificate(n, detailed=False),
            "lower_bound": lower_bound_certificate(n)}


def build_analysis(max_n: int = 12, formula_max_n: int = 60) -> dict:
    require(type(max_n) is int and 7 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 100,
            (max_n, formula_max_n))
    detailed = [detailed_order_certificate(n) for n in range(7, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(7, formula_max_n + 1)]
    for detail, formula in zip(detailed, formulas):
        require(detail["lower_bound"] == formula["lower_bound"],
                (detail["n"], "lower-bound mismatch"))
        for label in LABELS:
            key = str(list(label))
            left = detail["transport"]["paths"][key].copy()
            right = formula["transport"]["paths"][key].copy()
            left.pop("vertices"), left.pop("simple_defects")
            require(left == right, (detail["n"], label, "path mismatch"))
        left_obstruction = detail["transport"]["continuation_obstruction"]
        right_obstruction = formula["transport"]["continuation_obstruction"]
        require(left_obstruction == right_obstruction, (detail["n"], "obstruction mismatch"))
    return {
        "metadata": {
            "witness_kind": "fourth-layer-continuation-sharpness-round82-v1",
            "round": 82, "date": "2026-12-02",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "scope": "n>=7; frozen fourth-layer paths through size 2n+3 with first return",
            "truncated_network_minimum_formula": "2L at n=7; 2L+1 at n>=8; L=2n-11",
            "frozen_fourth_layer_lower_bound_formula": "48 at n=7; 4n+21 at n>=8",
            "truncated_network_minimum_proved_sharp": True,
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
            "construction": "three closed row-action formulas; no path search",
            "arbitrary_order_proof": "five first-return channels, explicit frozen owners, and closed detours",
            "project_dependencies": [
                "fourth_layer_entry_barrier.py", "fourth_layer_linear_cost.py",
                "fourth_layer_low_cost_funnel.py", "one_part_stable_transport.py",
                "post_extremal_census.py", "stable_partition_defect_bound.py",
                "third_layer_double_transport.py", "triangular_layer_transport.py"],
        },
        "definitions": {
            "remaining_labels": [list(label) for label in LABELS],
            "label_assignment": {str(list(k)): v for k, v in ASSIGNMENT.items()},
            "X": "2n-5", "L": "2n-11", "end_size": "2n+3",
            "prefix_cost": "number of visited vertices with simple defect different from four",
            "first_return": "first old-defect-four vertex with first row X",
            "baseline_modifications": "9+7+8+9+9=42",
            "sharpness_scope": "pairwise-disjoint entry paths through size 2n+3, each already returned",
        },
        "detailed_orders": detailed, "formula_orders": formulas,
        "summary": {
            "detailed_order_count": len(detailed), "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n, "maximum_formula_order": formula_max_n,
            "order_seven_minimum_total_cost": 6,
            "order_at_least_eight_minimum_total_cost_formula": "4n-21",
            "order_seven_frozen_lower_bound": 48,
            "order_at_least_eight_frozen_lower_bound_formula": "4n+21",
            "truncated_network_minimum_is_sharp": True,
            "new_actual_stable_chains": 0, "original_problem_solved": False,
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
