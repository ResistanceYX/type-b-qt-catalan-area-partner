#!/usr/bin/env python3
"""Round 86: exact order-eight fourth-layer completion in the frozen model.

Keep every Round-73/76/77 chain frozen.  Round 83 supplies the C,A prefixes
and the zero-cost beginning of Z.  Round 84's C suffix remains legal.  Its A
suffix is illegal at n=8, while Round 83's Z terminal E_4-e_5 has no unfrozen
legal successor.  The explicit chains below therefore use a nine-action A
suffix and branch Z at size 50.

C,A,Z have 14,15,10 modifications.  Together with the old hook (9) and the
one-part (4) chain (7), they attain 55.  Round 83's value 54 would force the
actual truncated cost T=11 and exactly one charged terminal U=1; the other
two paths would have to use both unfrozen old-defect-four terminals, including
the dead end E_4-e_5.  Hence 54 is impossible and 55 is exact.

The order-eight formal-family baseline is 939+49+45=1033 covered vertices,
not the value obtained by illegally substituting n=8 into the old n>=9 formula.
The three new chains add 157 vertices, giving 24 chains and 1190 covered
vertices.  This finite theorem makes no claim about order seven, general B_4^+,
higher layers, a natural partner, or the original problem.  No saved target or
solver is read or called by construction or verification.
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import itertools
import json
from pathlib import Path

from typeb.rowmotion import fourth_layer_complete_prefix as cp
from typeb.rowmotion import fourth_layer_entry_barrier as barrier
from typeb.rowmotion import fourth_layer_stable_completion as sc
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
VerificationError = cp.VerificationError
require = cp.require
ORDER = 8
N = ORDER * ORDER
C, A, Z = LABELS = cp.LABELS
Z_BRANCH = (11, 10, 9, 7, 6, 4, 2, 1)
Z_PREFIX_ACTIONS = (4, 5, 1)
A_SUFFIX_ACTIONS = (1, 1, 1, 2, 2, 2, 3, 3, 4)
Z_SUFFIX_ACTIONS = (1, 1, 1, 2, 2, 2, 3, 3, 6)
Z_CONTINUATION_ACTIONS = Z_PREFIX_ACTIONS + Z_SUFFIX_ACTIONS
EXPECTED_PREFIX_COSTS = {C: 6, A: 6, Z: 1}
EXPECTED_SUFFIX_COSTS = {C: 8, A: 9, Z: 9}
EXPECTED_MODIFICATIONS = {C: 14, A: 15, Z: 10}
EXPECTED_ENDPOINTS = {
    C: (15, 13, 10, 8, 7, 5, 2, 1),
    A: (15, 13, 11, 9, 7, 4, 3),
    Z: (15, 13, 11, 8, 7, 5, 2, 1),
}


def _apply(start: Partition, actions: tuple[int, ...]) -> tuple[Partition, ...]:
    members = [start]
    for action in actions:
        members.append(third.apply_action(ORDER, members[-1], action))
    return tuple(members)


def _cost(path: tuple[Partition, ...]) -> int:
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
        "round_83_frozen_lower_bound": 54,
        "frozen_fourth_layer_exact_minimum": 55,
        "old_formal_chain_count": 21,
        "current_formal_chain_count": 24,
        "old_covered_vertex_count": 1033,
        "old_coverage_account": "939+49+45=1033",
        "current_covered_vertex_count": 1190,
        "coverage_formula_extended_to_order_eight": False,
        "chain_count_formula_extended_to_order_eight": False,
        "order_seven_claimed": False,
        "general_B_4_plus_exactness_claimed": False,
    }


@functools.lru_cache(maxsize=1)
def _frozen_family() -> frozenset[Partition]:
    return frozenset(barrier._frozen_family(ORDER))


@functools.lru_cache(maxsize=1)
def _complete_prefixes() -> dict[Partition, tuple[Partition, ...]]:
    old = cp.complete_prefixes(ORDER)
    z_initial = tuple(p for p in old[Z] if sum(p) <= 50)
    require(z_initial and z_initial[-1] == Z_BRANCH,
            (z_initial[-1] if z_initial else None, Z_BRANCH))
    require(all(third._simple_defect(ORDER, p) == 4 for p in z_initial),
            "old Z branch prefix is not zero cost")
    z_extension = _apply(Z_BRANCH, Z_PREFIX_ACTIONS)
    require([sum(p) for p in z_extension] == list(range(50, 54)),
            "Z complete-prefix extension sizes")
    require([third._simple_defect(ORDER, p) for p in z_extension] ==
            [4, 4, 4, 3], "Z complete-prefix defects")
    require(z_extension[-1] == (12, 10, 9, 8, 7, 4, 2, 1),
            z_extension[-1])
    result = {C: old[C], A: old[A], Z: z_initial + z_extension[1:]}
    for label, path in result.items():
        require([sum(p) for p in path] ==
                list(range(sum(path[0]), N - 10)),
                (label, "complete prefix sizes"))
        require(_cost(path) == EXPECTED_PREFIX_COSTS[label],
                (label, _cost(path)))
    return result


def complete_prefixes() -> dict[Partition, tuple[Partition, ...]]:
    return dict(_complete_prefixes())


@functools.lru_cache(maxsize=1)
def _stable_suffixes() -> dict[Partition, tuple[Partition, ...]]:
    prefixes = _complete_prefixes()
    actions = {C: sc.CHARGED_SUFFIX_ACTIONS[C],
               A: A_SUFFIX_ACTIONS, Z: Z_SUFFIX_ACTIONS}
    result = {}
    for label in LABELS:
        path = _apply(prefixes[label][-1], actions[label])
        require([sum(p) for p in path] ==
                list(range(N - 11, N - (2 if label == C else 1))),
                (label, "stable suffix sizes"))
        expected_defects = ([4, 3, 2, 1] + [0] * (len(path) - 4)
                            if label == C else [3, 2, 1] + [0] * (len(path) - 3))
        require([third._simple_defect(ORDER, p) for p in path] == expected_defects,
                (label, "stable suffix defects"))
        # The join is charged in the complete prefix.  Never charge it twice.
        require(_cost(path[1:]) == EXPECTED_SUFFIX_COSTS[label],
                (label, "stable suffix cost"))
        result[label] = path
    return result


def stable_suffixes() -> dict[Partition, tuple[Partition, ...]]:
    return dict(_stable_suffixes())


@functools.lru_cache(maxsize=1)
def _stable_chains() -> dict[Partition, tuple[Partition, ...]]:
    prefixes, suffixes = _complete_prefixes(), _stable_suffixes()
    result = {}
    for label in LABELS:
        require(prefixes[label][-1] == suffixes[label][0], (label, "join"))
        path = prefixes[label] + suffixes[label][1:]
        formal = sp.stable_string_parameters(ORDER, label)
        require((sum(path[0]), sum(path[-1]), len(path)) ==
                (formal["entry_size"], formal["end_size"], formal["L"]),
                (label, "formal endpoints"))
        require(path[-1] == EXPECTED_ENDPOINTS[label], (label, path[-1]))
        require([sum(p) for p in path] ==
                list(range(formal["entry_size"], formal["end_size"] + 1)),
                (label, "chain sizes"))
        require(_cost(path) == EXPECTED_MODIFICATIONS[label],
                (label, _cost(path)))
        result[label] = path
    require(sum(len(path) for path in result.values()) == 3 * N - 35,
            "total new vertices")
    return result


def stable_chains() -> dict[Partition, tuple[Partition, ...]]:
    return dict(_stable_chains())


def terminal_barrier_certificate() -> dict:
    """Round 83's equality case at n=8 forces a frozen terminal dead end."""
    extreme = cp.extremal_four(ORDER)
    terminals = {}
    for row in range(5, 9):
        member = list(extreme)
        member[row - 1] -= 1
        partition = tuple(x for x in member if x)
        terminals[row] = partition
        require(sum(partition) == N - 11 and
                third._simple_defect(ORDER, partition) == 4, (row, partition))
    frozen = _frozen_family()
    available = [p for p in terminals.values() if p not in frozen]
    require(available == [terminals[5], terminals[7]], available)
    require(terminals[6] in op.one_part_chain(ORDER, 4), "one-part terminal owner")
    require(terminals[8] in tri.canonical_chain(ORDER, 4), "old-hook terminal owner")

    dead = terminals[5]
    outgoing = []
    for action in range(1, len(dead) + 2):
        try:
            child = third.apply_action(ORDER, dead, action)
        except VerificationError:
            continue
        outgoing.append((action, child))
    require(len(outgoing) == 2 and [a for a, _ in outgoing] == [1, 5], outgoing)
    first = (12, 10, 9, 8, 6, 5, 3, 1)
    fifth = extreme
    require(outgoing == [(1, first), (5, fifth)], outgoing)
    require(first in third.third_layer_chain(ORDER, (3,)), "Round-76 owner")
    require(fifth in tri.canonical_chain(ORDER, 4), "Round-73 owner")
    require(all(child in frozen for _, child in outgoing), "unfrozen successor")

    old = cp.lower_bound_certificate(ORDER)
    require((old["round_82_truncated_minimum"], old["terminal_correction"],
             old["complete_prefix_lower_bound"], old["frozen_fourth_layer_lower_bound"]) ==
            (11, 1, 12, 54), old)
    return {
        "n": ORDER, "terminal_size": N - 11,
        "all_old_defect_four_terminals": {str(row): list(p) for row, p in terminals.items()},
        "frozen_terminal_rows": [6, 8], "unfrozen_terminal_rows": [5, 7],
        "unfrozen_terminals": [list(p) for p in available],
        "three_disjoint_paths_require_charged_terminal": True,
        "charged_terminal_lower_bound_U": 1,
        "dead_terminal": list(dead),
        "legal_successors": [{"action": a, "vertex": list(p),
                              "owner": "Round-76 (3) chain" if a == 1
                              else "Round-73 fourth-layer old hook"}
                             for a, p in outgoing],
        "unfrozen_legal_successor_count": 0,
        "round_83_truncated_minimum": 11, "round_83_terminal_correction": 1,
        "round_83_complete_prefix_lower_bound": 12,
        "round_83_frozen_lower_bound": 54,
        "actual_inequality_used": "P >= T+U >= 11+U, where T is the actual truncated cost and U counts charged terminals",
        "three_paths_and_two_unfrozen_defect_four_terminals_imply_U_at_least_one": True,
        "equality_total_54_forces_P_12_T_11_and_U_1": True,
        "equality_forces_both_unfrozen_old_defect_four_terminals": True,
        "equality_forces_use_of_dead_terminal": True,
        "round_83_value_54_excluded_for_complete_stable_chains": True,
        "other_prefixes_or_frozen_rearrangements_excluded": False,
    }


def frozen_avoidance_certificate() -> dict:
    frozen = _frozen_family()
    require(len(frozen) == 709, len(frozen))
    rows = {}
    for label, path in _stable_chains().items():
        collisions = set(path) & frozen
        require(not collisions, (label, collisions))
        rows[str(list(label))] = {
            "vertices_checked": len(path), "collision_count": 0,
            "complete_frozen_family_checked": True,
        }
    return {"n": ORDER, "frozen_vertex_count": len(frozen), "paths": rows,
            "all_three_avoid_complete_frozen_family": True}


def pairwise_disjointness_certificate() -> dict:
    """Full vertices prove disjointness; signature coincidences are only recorded."""
    paths = _stable_chains()
    rows = []
    expected_signature_sizes = {
        (C, A): [46, 47],
        (C, Z): [31, 32, 38, 57, 58, 59],
        (A, Z): [],
    }
    for left, right in itertools.combinations(LABELS, 2):
        intersection = set(paths[left]) & set(paths[right])
        require(not intersection, (left, right, intersection))
        by_left = {sum(p): p for p in paths[left]}
        by_right = {sum(p): p for p in paths[right]}
        common = sorted(set(by_left) & set(by_right))
        signature_collisions = [size for size in common
                                if sc.odd_last_signature(by_left[size]) ==
                                sc.odd_last_signature(by_right[size])]
        require(signature_collisions == expected_signature_sizes[left, right],
                (left, right, signature_collisions))
        rows.append({"labels": [list(left), list(right)],
                     "common_size_count": len(common),
                     "intersection_count": 0,
                     "signature_collision_sizes": signature_collisions,
                     "signature_collision_count": len(signature_collisions)})
    return {"n": ORDER, "pairs": rows,
            "pairwise_complete_chains_disjoint": True,
            "proof_uses_direct_complete_vertex_comparison": True,
            "full_odd_position_rows_and_last_row_checked": True,
            "signature_alone_does_not_prove_order_eight_disjointness": True}


def exact_minimum_certificate() -> dict:
    paths = _stable_chains()
    modifications = {label: _cost(path) for label, path in paths.items()}
    require(modifications == EXPECTED_MODIFICATIONS, modifications)
    old_hook_cost = _cost(tri.canonical_chain(ORDER, 4))
    one_part_cost = _cost(tuple(op.one_part_chain(ORDER, 4)))
    require((old_hook_cost, one_part_cost) == (9, 7),
            (old_hook_cost, one_part_cost))
    total = sum(modifications.values()) + old_hook_cost + one_part_cost
    barrier_cert = terminal_barrier_certificate()
    require(barrier_cert["round_83_value_54_excluded_for_complete_stable_chains"],
            "54 exclusion")
    require(total == 55 and total == 42 + sum(EXPECTED_PREFIX_COSTS.values()),
            (total, "exact total"))
    return {
        "n": ORDER,
        "complete_prefix_modifications": {str(list(k)): _cost(_complete_prefixes()[k])
                                           for k in LABELS},
        "suffix_modifications_after_shared_join": {str(list(k)): EXPECTED_SUFFIX_COSTS[k]
                                                    for k in LABELS},
        "new_chain_modifications": {str(list(k)): v for k, v in modifications.items()},
        "old_hook_modifications": old_hook_cost,
        "one_part_four_modifications": one_part_cost,
        "round_83_lower_bound": 54,
        "terminal_dead_end_strengthened_lower_bound": 55,
        "total_modifications": total,
        "lower_bound_attained": True,
        "exact_frozen_fourth_layer_minimum": 55,
        "B_4_plus": 43, "gap_over_B_4_plus": 12,
        "general_B_4_plus_sharpness_or_nonsharpness_claimed": False,
    }


def transport_certificate() -> dict:
    rows = {}
    suffix_actions = {C: sc.CHARGED_SUFFIX_ACTIONS[C],
                      A: A_SUFFIX_ACTIONS, Z: Z_SUFFIX_ACTIONS}
    for label, path in _stable_chains().items():
        formal = sp.stable_string_parameters(ORDER, label)
        actual = sc._actual_path_certificate(ORDER, label, path)
        rows[str(list(label))] = {
            "label": list(label), "entry": list(path[0]), "terminal": list(path[-1]),
            "prefix_terminal": list(_complete_prefixes()[label][-1]),
            "entry_size": sum(path[0]), "end_size": sum(path[-1]),
            "vertex_count": len(path), "formal_parameters": formal,
            "prefix_modifications": _cost(_complete_prefixes()[label]),
            "suffix_modifications_after_shared_join": EXPECTED_SUFFIX_COSTS[label],
            "modification_count": _cost(path),
            "suffix_actions": list(suffix_actions[label]),
            "vertices": [list(p) for p in path],
            "old_defects": [third._simple_defect(ORDER, p) for p in path],
            "actual_path": actual,
            "formal_string": f"(qt)^4[N-{13 if label == C else 11}]_q,t",
        }
    return {
        "n": ORDER, "paths": rows,
        "z_branch": list(Z_BRANCH), "z_branch_size": 50,
        "z_continuation_actions": list(Z_CONTINUATION_ACTIONS),
        "z_zero_cost_actions_before_charge": [4, 5],
        "z_charged_vertex_count": 10,
        "total_new_vertices": sum(len(p) for p in _stable_chains().values()),
        "joint_formal_string": "(qt)^4([N-13]_{q,t}+2[N-11]_{q,t})",
        "complete_stable_chains_constructed": 3,
        "all_actual_paths_checked": True,
    }


def coverage_certificate() -> dict:
    """Use the actual order-eight finite baseline, not the n>=9 formula."""
    old_round_31 = 19 * ORDER**2 - 36 * ORDER + 11
    one_part_lengths = {r: N + 1 - 4 * r for r in (4, 5)}
    old_total = old_round_31 + sum(one_part_lengths.values())
    new_total = sum(len(path) for path in _stable_chains().values())
    require((old_round_31, one_part_lengths, old_total, new_total) ==
            (939, {4: 49, 5: 45}, 1033, 157), "order-eight coverage account")
    inapplicable_old_formula = 2 * ORDER**3 + 3 * ORDER**2 - 17 * ORDER + 10
    inapplicable_new_formula = 2 * ORDER**3 + 6 * ORDER**2 - 17 * ORDER - 25
    require((inapplicable_old_formula, inapplicable_new_formula) == (1090, 1247),
            "document the rejected substitutions")
    return {
        "n": ORDER, "round_31_chain_count": 19,
        "round_31_covered_vertices": old_round_31,
        "round_77_one_part_lengths": {str(r): length for r, length in one_part_lengths.items()},
        "old_formal_chain_count": 21, "old_covered_vertex_count": old_total,
        "new_chain_count": 3, "new_covered_vertices": new_total,
        "current_formal_chain_count": 24,
        "current_covered_vertex_count": old_total + new_total,
        "order_eight_coverage_identity": "939+49+45+157=1190",
        "old_n_at_least_nine_formula_substitution_rejected": inapplicable_old_formula,
        "new_n_at_least_nine_formula_substitution_rejected": inapplicable_new_formula,
        "chain_count_formula_remains_segmented": "18,19,24,2n+9 for n=6,7,8,n>=9",
        "coverage_formula_remains_segmented": True,
        "n_at_least_nine_formulas_extended_to_order_eight": False,
    }


def build_analysis() -> dict:
    transport = transport_certificate()
    attainment = exact_minimum_certificate()
    coverage = coverage_certificate()
    return {
        "metadata": {
            "witness_kind": "fourth-layer-order-eight-completion-round86-v1",
            "round": 86, "date": "2026-12-02",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "scope": "fixed frozen model; exact order-eight fourth-layer completion",
            "order_eight_joint_stable_chains_constructed": True,
            "exact_frozen_fourth_layer_minimum_at_order_eight": 55,
            "order_seven_joint_completion_claimed": False,
            "general_B_4_plus_proved_sharp_or_nonsharp": False,
            "all_higher_stable_layers_constructed": False,
            "C002_proved": False, "C002_disproved": False,
            "natural_area_partner_found": False,
            "complete_target_string_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "order": ORDER, "reads_saved_target": False, "calls_solver": False,
            "construction": "Round-83 prefixes and C suffix; explicit nine-action A suffix; Z branches at size 50 and uses a twelve-action continuation",
            "proof": "direct action replay, complete finite frozen-family avoidance, direct full-vertex disjointness, actual path covers, and Round-83 equality conditions",
            "finite_layered_search_used_by_formal_proof": False,
            "project_dependencies": [
                "fourth_layer_complete_prefix.py", "fourth_layer_entry_barrier.py",
                "fourth_layer_stable_completion.py", "one_part_stable_transport.py",
                "stable_partition_defect_bound.py", "third_layer_double_transport.py",
                "triangular_layer_transport.py"],
        },
        "definitions": {
            "labels": [list(label) for label in LABELS],
            "z_branch_size": 50,
            "z_continuation": "4,5,1 | 1,1,1,2,2,2,3,3,6",
            "A_suffix": "1,1,1,2,2,2,3,3,4",
            "charged_Z_vertices": 10,
            "modification_account": "14+15+10+9+7=55",
            "joint_formal_string": "(qt)^4([N-13]+2[N-11])",
            "coverage_account": "939+49+45+157=1190",
            "scope_boundary": "order eight only; fixed frozen model; no order-seven or general B_4^+ claim",
        },
        "terminal_barrier": terminal_barrier_certificate(),
        "transport": transport,
        "frozen_avoidance": frozen_avoidance_certificate(),
        "pairwise_disjointness": pairwise_disjointness_certificate(),
        "attainment": attainment,
        "coverage": coverage,
        "summary": {
            "order": ORDER, "new_actual_stable_chains": 3,
            "new_chain_vertices": 3 * N - 35,
            "exact_frozen_fourth_layer_minimum": 55,
            "previous_lower_bound": 54,
            "current_formal_chain_count": 24,
            "current_covered_vertex_count": 1190,
            "n_at_least_nine_formulas_extended_to_order_eight": False,
            "order_seven_resolved": False,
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
