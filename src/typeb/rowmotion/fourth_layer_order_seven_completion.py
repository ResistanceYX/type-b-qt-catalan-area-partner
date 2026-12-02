#!/usr/bin/env python3
"""Round 87: exact order-seven fourth-layer completion in the frozen model.

Keep every Round-73/76/77 chain frozen.  Unlike orders at least eight, the old
terminal correction is far from sharp at order seven.  Three explicit complete
stable chains have costs 14,14,11, hence total cost 39.  A synchronous layered
shortest-path certificate excludes every joint cost below 39.  Single-label
reverse DP supplies an admissible remaining-cost bound; only triples whose
actual prefix cost plus this bound is below 39 are expanded.  All 10698 such
states are exhausted without reaching a goal.  The displayed cost-39 chains
therefore prove the exact joint minimum.

Together with the old hook (9) and the one-part (4) chain (7), the exact fixed
frozen-model minimum is 16+39=55.  Equivalently, the complete-prefix costs are
6,5,2 and 42+(6+5+2)=55; the 26 charged near-top vertices are already in the
latter account and must not be added twice.  The three chains contain 112 vertices and
raise the actual formal-family coverage from 648+34=682 to 794; the chain count
rises from 19 to 22.  This finite theorem makes no claim about other orders,
rearranged frozen chains, general B_4^+, higher layers, a natural partner, or
the original problem.  No saved target or external solver is read or called.
"""

from __future__ import annotations

import argparse
from collections import Counter
import functools
import hashlib
import heapq
import itertools
import json
from pathlib import Path

from typeb.rowmotion import fourth_layer_complete_prefix as cp
from typeb.rowmotion import fourth_layer_entry_barrier as barrier
from typeb.rowmotion import fourth_layer_low_cost_funnel as low
from typeb.rowmotion import fourth_layer_stable_completion as sc
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
VerificationError = cp.VerificationError
require = cp.require
ORDER = 7
N = ORDER * ORDER
C, A, Z = LABELS = cp.LABELS
START_SIZE = {C: 11, A: 10, Z: 10}
END_SIZE = {C: 46, A: 47, Z: 47}
UPPER_BOUND = 39
EXPECTED_COSTS = {C: 14, A: 14, Z: 11}
EXPECTED_ENDPOINTS = {
    C: (13, 11, 9, 7, 4, 2),
    A: (13, 11, 8, 7, 5, 2, 1),
    Z: (13, 11, 9, 6, 5, 2, 1),
}
ACTIONS = {
    C: (3, 1, 2, 1, 1, 1, 2, 2, 3, 3, 3, 4, 2, 4, 4, 4, 4, 5,
        3, 5, 5, 5, 6, 4, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 6),
    A: (1, 3, 2, 1, 1, 1, 2, 2, 4, 2, 3, 3, 3, 4, 4, 4, 5, 3,
        3, 5, 5, 6, 4, 4, 6, 7, 1, 1, 1, 1, 2, 2, 2, 3, 4, 5, 5),
    Z: (1, 1, 1, 1, 1, 2, 2, 2, 3, 2, 3, 3, 4, 3, 4, 4, 4, 5,
        5, 2, 5, 5, 6, 6, 3, 4, 1, 1, 1, 1, 2, 2, 2, 3, 3, 5, 7),
}


def _apply(start: Partition, actions: tuple[int, ...]) -> tuple[Partition, ...]:
    members = [start]
    for action in actions:
        members.append(third.apply_action(ORDER, members[-1], action))
    return tuple(members)


def _cost(path: tuple[Partition, ...] | list[Partition]) -> int:
    return sum(third._simple_defect(ORDER, p) != 4 for p in path)


def parameters() -> dict[str, int | bool]:
    return {
        "n": ORDER, "N": N, "prefix_end_size": N - 11,
        "C_entry_size": 11, "A_Z_entry_size": 10,
        "C_end_size": N - 3, "A_Z_end_size": N - 2,
        "C_length": N - 13, "A_Z_length": N - 11,
        "new_chain_vertex_count": 3 * N - 35,
        "new_chain_modification_total": 39,
        "frozen_old_hook_and_one_part_modifications": 16,
        "round_83_frozen_lower_bound": 50,
        "frozen_fourth_layer_exact_minimum": 55,
        "old_formal_chain_count": 19, "current_formal_chain_count": 22,
        "old_covered_vertex_count": 682, "current_covered_vertex_count": 794,
        "order_seven_claimed": True,
        "other_orders_claimed_by_this_finite_search": False,
        "general_B_4_plus_exactness_claimed": False,
    }


@functools.lru_cache(maxsize=1)
def _frozen_family() -> frozenset[Partition]:
    return frozenset(barrier._frozen_family(ORDER))


@functools.lru_cache(maxsize=1)
def _stable_chains() -> dict[Partition, tuple[Partition, ...]]:
    result = {}
    for label in LABELS:
        entry = low.AVAILABLE[label][1 if label == C else 0 if label == A else 1]
        path = _apply(entry, ACTIONS[label])
        formal = sp.stable_string_parameters(ORDER, label)
        require((sum(path[0]), sum(path[-1]), len(path)) ==
                (formal["entry_size"], formal["end_size"], formal["L"]),
                (label, "formal endpoints"))
        require(path[-1] == EXPECTED_ENDPOINTS[label], (label, path[-1]))
        require([sum(p) for p in path] ==
                list(range(START_SIZE[label], END_SIZE[label] + 1)),
                (label, "chain sizes"))
        require(_cost(path) == EXPECTED_COSTS[label], (label, _cost(path)))
        result[label] = path
    require(sum(map(len, result.values())) == 112, "new vertex count")
    return result


def stable_chains() -> dict[Partition, tuple[Partition, ...]]:
    return dict(_stable_chains())


def _children(member: Partition) -> tuple[tuple[Partition, int], ...]:
    """All legal unfrozen children, with their explicit action labels."""
    frozen = _frozen_family()
    result = []
    for action in range(1, len(member) + 2):
        try:
            child = third.apply_action(ORDER, member, action)
        except VerificationError:
            continue
        if child not in frozen:
            result.append((child, action))
    return tuple(result)


@functools.lru_cache(maxsize=1)
def _reachable_data():
    """Forward reachable layers, adjacency, and exact single-label cost-to-go."""
    layers, adjacency, remaining = {}, {}, {}
    for label in LABELS:
        current = set(low.AVAILABLE[label])
        label_layers = {START_SIZE[label]: current}
        label_adjacency = {}
        for size in range(START_SIZE[label], END_SIZE[label]):
            following = set()
            for member in current:
                children = _children(member)
                label_adjacency[member] = children
                following.update(child for child, _ in children)
            current = following
            label_layers[size + 1] = current
        h = {member: 0 for member in label_layers[END_SIZE[label]]}
        for size in range(END_SIZE[label] - 1, START_SIZE[label] - 1, -1):
            for member in label_layers[size]:
                values = [_cost([child]) + h[child]
                          for child, _ in label_adjacency.get(member, ()) if child in h]
                if values:
                    h[member] = min(values)
        layers[label] = label_layers
        adjacency[label] = label_adjacency
        remaining[label] = h
    return layers, adjacency, remaining


def single_path_bound_certificate() -> dict:
    """These are lower bounds only; their sum 32 is not claimed jointly attainable."""
    layers, _, remaining = _reachable_data()
    entries, minima = {}, {}
    for label in LABELS:
        rows = [{"entry": list(p), "minimum_cost_including_entry": _cost([p]) + remaining[label][p]}
                for p in low.AVAILABLE[label] if p in remaining[label]]
        require(len(rows) == len(low.AVAILABLE[label]), (label, "unreachable entry"))
        entries[str(list(label))] = rows
        minima[label] = min(row["minimum_cost_including_entry"] for row in rows)
    require(minima == {C: 10, A: 11, Z: 11}, minima)
    return {
        "n": ORDER,
        "layer_vertex_counts": {str(list(label)): {str(size): len(members)
                                for size, members in sorted(layers[label].items())}
                                for label in LABELS},
        "reachable_terminal_counts": {str(list(label)): len(layers[label][END_SIZE[label]])
                                      for label in LABELS},
        "entry_remaining_costs": entries,
        "single_path_minima": {str(list(label)): value for label, value in minima.items()},
        "single_path_lower_bound_sum": sum(minima.values()),
        "fixed_round_82_single_path_sum_is_not_a_global_bound": True,
        "joint_attainment_claimed_for_sum_32": False,
    }


def joint_optimality_certificate() -> dict:
    """Exhaust every joint prefix that could possibly complete below cost 39.

    A state is the three current vertices.  Since every edge increases size by
    one, same-size triple comparisons suffice for pairwise disjointness.  For a
    state x, g(x) is its cheapest discovered prefix cost and h_i is the exact
    cheapest remaining cost of label i.  Every completion costs at least
    g(x)+sum_i h_i(x_i).  A hypothetical total below 39 therefore has all its
    prefix states in this search.  Keeping only the cheapest g for each triple
    is exact because the future feasibility and cost depend only on that triple.
    """
    _, adjacency, remaining = _reachable_data()
    serial = itertools.count()
    heap, distance, initial = [], {}, []
    for a0 in low.AVAILABLE[A]:
        for z0 in low.AVAILABLE[Z]:
            if a0 == z0:
                continue
            base = _cost([a0, z0])
            for a1, _ in adjacency[A].get(a0, ()):
                for z1, _ in adjacency[Z].get(z0, ()):
                    for c1 in low.AVAILABLE[C]:
                        state = (c1, a1, z1)
                        if len(set(state)) < 3 or any(
                                v not in remaining[label] for v, label in zip(state, LABELS)):
                            continue
                        g = base + _cost(list(state))
                        bound = g + sum(remaining[label][v] for v, label in zip(state, LABELS))
                        initial.append({"state": [list(v) for v in state],
                                        "prefix_cost": g, "completion_lower_bound": bound})
                        if bound < UPPER_BOUND and g < distance.get(state, 10**9):
                            distance[state] = g
                            heapq.heappush(heap, (bound, g, next(serial), state))
    require(len(initial) == 4, len(initial))
    expanded_by_bound, expanded_by_size = Counter(), Counter()
    goals = []
    while heap:
        bound, g, _, state = heapq.heappop(heap)
        if g != distance.get(state):
            continue
        require(bound < UPPER_BOUND, (bound, "search budget leak"))
        size = sum(state[0])
        expanded_by_bound[bound] += 1
        expanded_by_size[size] += 1
        if size == END_SIZE[C]:
            for a2, _ in adjacency[A].get(state[1], ()):
                for z2, _ in adjacency[Z].get(state[2], ()):
                    total = g + _cost([a2, z2])
                    if a2 != z2 and total < UPPER_BOUND:
                        goals.append((total, state, a2, z2))
            continue
        for c2, _ in adjacency[C].get(state[0], ()):
            for a2, _ in adjacency[A].get(state[1], ()):
                if a2 == c2:
                    continue
                for z2, _ in adjacency[Z].get(state[2], ()):
                    if z2 == c2 or z2 == a2:
                        continue
                    new_state = (c2, a2, z2)
                    new_g = g + _cost([c2, a2, z2])
                    if new_g >= distance.get(new_state, 10**9):
                        continue
                    if any(v not in remaining[label]
                           for v, label in zip(new_state, LABELS)):
                        continue
                    new_bound = new_g + sum(remaining[label][v]
                                            for v, label in zip(new_state, LABELS))
                    if new_bound < UPPER_BOUND:
                        distance[new_state] = new_g
                        heapq.heappush(heap, (new_bound, new_g, next(serial), new_state))
    require(not goals, goals[:1])
    expanded = sum(expanded_by_bound.values())
    require(expanded == 10698 and set(expanded_by_bound) == {38},
            (expanded, expanded_by_bound))
    require(sum(expanded_by_size.values()) == expanded, "size census")
    return {
        "n": ORDER, "excluded_strict_upper_bound": UPPER_BOUND,
        "initial_reachable_disjoint_states": len(initial),
        "initial_states": initial,
        "expanded_state_count": expanded,
        "expanded_state_count_by_completion_lower_bound": {
            str(key): expanded_by_bound[key] for key in sorted(expanded_by_bound)},
        "expanded_state_count_by_size": {str(key): expanded_by_size[key]
                                         for key in sorted(expanded_by_size)},
        "discovered_under_bound_state_count": len(distance),
        "goal_below_39_count": 0, "heap_exhausted": True,
        "all_joint_costs_below_39_excluded": True,
        "joint_minimum_lower_bound": 39,
        "same_size_checks_suffice_because_every_edge_adds_one_cell": True,
        "remaining_cost_bounds_recomputed_by_reverse_dp": True,
        "search_failure_or_timeout_used_as_proof": False,
    }


def terminal_barrier_certificate() -> dict:
    extreme = cp.extremal_four(ORDER)
    require(extreme == (9, 8, 7, 6, 5, 3, 1), extreme)
    terminals = {}
    for row in range(5, 8):
        member = list(extreme)
        member[row - 1] -= 1
        terminals[row] = tuple(x for x in member if x)
    frozen = _frozen_family()
    available = [p for p in terminals.values() if p not in frozen]
    require(available == [terminals[5]], available)
    require(terminals[6] in op.one_part_chain(ORDER, 4), "one-part owner")
    require(terminals[7] in tri.canonical_chain(ORDER, 4), "old-hook owner")
    dead = terminals[5]
    outgoing = []
    for action in range(1, len(dead) + 2):
        try:
            child = third.apply_action(ORDER, dead, action)
        except VerificationError:
            continue
        outgoing.append((action, child))
    require(outgoing == [(1, (10, 8, 7, 6, 4, 3, 1)), (5, extreme)], outgoing)
    require(outgoing[0][1] in third.third_layer_chain(ORDER, (3,)), "Round-76 owner")
    require(all(child in frozen for _, child in outgoing), "unfrozen successor")
    old = cp.lower_bound_certificate(ORDER)
    require((old["round_82_truncated_minimum"], old["terminal_correction"],
             old["complete_prefix_lower_bound"], old["frozen_fourth_layer_lower_bound"]) ==
            (6, 2, 8, 50), old)
    return {
        "n": ORDER, "terminal_size": 38,
        "all_old_defect_four_terminals": {str(row): list(p) for row, p in terminals.items()},
        "frozen_terminal_rows": [6, 7], "unfrozen_terminal_rows": [5],
        "charged_terminal_lower_bound_U": 2,
        "dead_terminal": list(dead),
        "legal_successors": [{"action": action, "vertex": list(child),
                              "owner": "Round-76 (3) chain" if action == 1
                              else "Round-73 fourth-layer old hook"}
                             for action, child in outgoing],
        "unfrozen_legal_successor_count": 0,
        "round_83_truncated_minimum": 6, "round_83_terminal_correction": 2,
        "round_83_complete_prefix_lower_bound": 8,
        "round_83_frozen_lower_bound": 50,
        "old_50_and_51_cases_subsumed_by_complete_below_39_exclusion": True,
        "other_prefixes_or_frozen_rearrangements_excluded": False,
    }


def frozen_avoidance_certificate() -> dict:
    frozen = _frozen_family()
    require(len(frozen) == 450, len(frozen))
    rows = {}
    for label, path in _stable_chains().items():
        require(not (set(path) & frozen), (label, "frozen collision"))
        rows[str(list(label))] = {"vertices_checked": len(path), "collision_count": 0,
                                  "complete_frozen_family_checked": True}
    return {"n": ORDER, "frozen_vertex_count": len(frozen), "paths": rows,
            "all_three_avoid_complete_frozen_family": True}


def pairwise_disjointness_certificate() -> dict:
    paths = _stable_chains()
    rows = []
    expected = {(C, A): [], (C, Z): [], (A, Z): [28]}
    for left, right in itertools.combinations(LABELS, 2):
        require(not (set(paths[left]) & set(paths[right])), (left, right))
        by_left = {sum(p): p for p in paths[left]}
        by_right = {sum(p): p for p in paths[right]}
        common = sorted(set(by_left) & set(by_right))
        collisions = [size for size in common
                      if sc.odd_last_signature(by_left[size]) ==
                      sc.odd_last_signature(by_right[size])]
        require(collisions == expected[left, right], (left, right, collisions))
        rows.append({"labels": [list(left), list(right)],
                     "common_size_count": len(common), "intersection_count": 0,
                     "signature_collision_sizes": collisions})
    return {"n": ORDER, "pairs": rows, "pairwise_complete_chains_disjoint": True,
            "proof_uses_direct_complete_vertex_comparison": True,
            "signature_alone_does_not_prove_order_seven_disjointness": True}


def exact_minimum_certificate() -> dict:
    paths = _stable_chains()
    modifications = {label: _cost(path) for label, path in paths.items()}
    require(modifications == EXPECTED_COSTS, modifications)
    old_hook = _cost(tri.canonical_chain(ORDER, 4))
    one_part = _cost(tuple(op.one_part_chain(ORDER, 4)))
    require((old_hook, one_part) == (9, 7), (old_hook, one_part))
    optimal = joint_optimality_certificate()
    require(optimal["all_joint_costs_below_39_excluded"], "joint exclusion")
    total = sum(modifications.values()) + old_hook + one_part
    prefix_costs = {label: _cost(path[:39 - START_SIZE[label]])
                    for label, path in paths.items()}
    require(prefix_costs == {C: 6, A: 5, Z: 2}, prefix_costs)
    require(total == 55 and total == 42 + sum(prefix_costs.values()), total)
    return {
        "n": ORDER,
        "new_chain_modifications": {str(list(k)): v for k, v in modifications.items()},
        "complete_prefix_modifications": {str(list(k)): v for k, v in prefix_costs.items()},
        "old_hook_modifications": old_hook, "one_part_four_modifications": one_part,
        "round_83_lower_bound": 50,
        "single_path_lower_bound_sum": 32,
        "joint_costs_below_39_excluded": True,
        "joint_minimum": 39, "total_modifications": total,
        "lower_bound_attained": True, "exact_frozen_fourth_layer_minimum": 55,
        "B_4_plus": 44, "gap_over_B_4_plus": 11,
        "all_totals_from_50_through_54_excluded": True,
        "near_top_suffix_cost_not_double_counted": True,
        "general_B_4_plus_sharpness_or_nonsharpness_claimed": False,
    }


def transport_certificate() -> dict:
    rows = {}
    for label, path in _stable_chains().items():
        split = 38 - START_SIZE[label]
        prefix, suffix = path[:split + 1], path[split:]
        actual = sc._actual_path_certificate(ORDER, label, path)
        rows[str(list(label))] = {
            "label": list(label), "entry": list(path[0]), "terminal": list(path[-1]),
            "entry_size": sum(path[0]), "end_size": sum(path[-1]),
            "vertex_count": len(path),
            "formal_parameters": sp.stable_string_parameters(ORDER, label),
            "actions": list(ACTIONS[label]),
            "vertices": [list(p) for p in path],
            "old_defects": [third._simple_defect(ORDER, p) for p in path],
            "truncated_terminal_size_17": list(path[17 - START_SIZE[label]]),
            "truncated_cost_through_size_17": _cost(path[:18 - START_SIZE[label]]),
            "complete_prefix_terminal": list(prefix[-1]),
            "complete_prefix_modifications": _cost(prefix),
            "suffix_modifications_after_shared_join": _cost(suffix[1:]),
            "modification_count": _cost(path), "actual_path": actual,
            "formal_string": f"(qt)^4[N-{13 if label == C else 11}]_q,t",
        }
    return {"n": ORDER, "paths": rows, "total_new_vertices": 112,
            "joint_formal_string": "(qt)^4([N-13]_{q,t}+2[N-11]_{q,t})",
            "complete_stable_chains_constructed": 3, "all_actual_paths_checked": True}


def coverage_certificate() -> dict:
    round_31 = 18 * ORDER**2 - 34 * ORDER + 4
    one_part_length = N + 1 - 16
    require((round_31, one_part_length) == (648, 34), "order-seven baseline")
    new = sum(len(path) for path in _stable_chains().values())
    require(new == 112, new)
    return {"n": ORDER, "round_31_chain_count": 18,
            "round_31_covered_vertices": round_31,
            "round_77_one_part_lengths": {"4": one_part_length},
            "old_formal_chain_count": 19, "old_covered_vertex_count": 682,
            "new_chain_count": 3, "new_covered_vertices": new,
            "current_formal_chain_count": 22, "current_covered_vertex_count": 794,
            "order_seven_coverage_identity": "648+34+112=794",
            "chain_count_formula_remains_segmented": "18,22,24,2n+9 for n=6,7,8,n>=9",
            "n_at_least_nine_formulas_extended_to_order_seven": False}


def build_analysis() -> dict:
    transport = transport_certificate()
    attainment = exact_minimum_certificate()
    return {
        "metadata": {
            "witness_kind": "fourth-layer-order-seven-completion-round87-v1",
            "round": 87, "date": "2026-12-02",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "scope": "fixed frozen model; exact order-seven fourth-layer completion",
            "order_seven_joint_stable_chains_constructed": True,
            "exact_frozen_fourth_layer_minimum_at_order_seven": 55,
            "other_orders_claimed": False,
            "general_B_4_plus_proved_sharp_or_nonsharp": False,
            "all_higher_stable_layers_constructed": False,
            "C002_proved": False, "C002_disproved": False,
            "natural_area_partner_found": False,
            "complete_target_string_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "order": ORDER, "reads_saved_target": False, "calls_solver": False,
            "construction": "three explicit action words from all available entries",
            "proof": "direct action replay, actual path covers, complete frozen avoidance, direct disjointness, reverse-DP remaining costs, and exhaustive synchronous triples with completion bound below 39",
            "finite_layered_search_used_by_formal_proof": True,
            "project_dependencies": [
                "fourth_layer_complete_prefix.py", "fourth_layer_entry_barrier.py",
                "fourth_layer_low_cost_funnel.py", "fourth_layer_stable_completion.py",
                "one_part_stable_transport.py", "stable_partition_defect_bound.py",
                "third_layer_double_transport.py", "triangular_layer_transport.py"],
        },
        "definitions": {
            "labels": [list(label) for label in LABELS],
            "modification_account": "14+14+11+9+7=55",
            "joint_formal_string": "(qt)^4([N-13]+2[N-11])",
            "coverage_account": "648+34+112=794",
            "scope_boundary": "order seven only; fixed frozen model; no other-order or general B_4^+ claim",
        },
        "terminal_barrier": terminal_barrier_certificate(),
        "single_path_bounds": single_path_bound_certificate(),
        "joint_optimality": joint_optimality_certificate(),
        "transport": transport, "frozen_avoidance": frozen_avoidance_certificate(),
        "pairwise_disjointness": pairwise_disjointness_certificate(),
        "attainment": attainment, "coverage": coverage_certificate(),
        "summary": {
            "order": ORDER, "new_actual_stable_chains": 3,
            "new_chain_vertices": 112, "exact_frozen_fourth_layer_minimum": 55,
            "previous_lower_bound": 50, "current_formal_chain_count": 22,
            "current_covered_vertex_count": 794,
            "all_low_order_joint_completions_now_resolved": True,
            "n_at_least_nine_formulas_extended_to_order_seven": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    if args.verify is not None:
        require(args.output is None, "choose --verify or --output, not both")
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    result = build_analysis()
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
