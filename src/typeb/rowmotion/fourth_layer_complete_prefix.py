#!/usr/bin/env python3
"""Round 83: complete fourth-layer prefixes through size n^2-11.

Extend Round 82's three entry--continuation paths to size N-11.  The terminal
census raises the lower bound to 8,12,4n-21 at n=7,8,n>=9.  Explicit paths
attain it for every n>=8; order seven remains a lower bound only.  At n>=9 all
three suffixes have old defect four.  Their frozen avoidance is proved by an
exact old-defect-four census: compare the fourth-layer hook and one-part (4)
prefixes at every size, then compare H_r and H'_r at their two distinct sizes.
Only four full-row comparisons remain, all explicit one-cell transfers.

The complete odd-position row sequence together with the last row separates
the three n>=9 suffixes at every common size.  Order eight is checked directly.
No saved target or solver is used.  These are complete prefixes, not complete
stable chains; no whole-layer exact minimum or new actual stable chain is claimed.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import fourth_layer_continuation_sharpness as cs
from typeb.rowmotion import fourth_layer_entry_barrier as barrier
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import post_extremal_census as pec
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
VerificationError = cs.VerificationError
require = cs.require
LABELS = cs.LABELS
C, A, Z = LABELS

ORDER_EIGHT_SUFFIX_ACTIONS = {
    C: (2, 2, 4, 2, 2, 3, 3, 4, 3, 5, 4, 3, 4, 5, 4, 6, 5,
        5, 3, 3, 6, 7, 4, 3, 5, 6, 6, 4, 5, 4, 6, 7, 8, 5),
    A: (2, 2, 3, 3, 3, 3, 3, 4, 3, 3, 2, 4, 5, 3, 4, 4, 4,
        5, 4, 5, 4, 6, 5, 4, 6, 7, 5, 6, 7, 5, 5, 6, 7, 1),
    Z: (3, 4, 2, 2, 2, 2, 5, 3, 3, 3, 4, 4, 4, 3, 4, 5, 5,
        5, 6, 6, 6, 2, 7, 5, 6, 7, 8, 3, 3, 4, 5, 6, 7, 4),
}


def validate_order(n: int) -> None:
    cs.validate_order(n)


def validate_construction_order(n: int) -> None:
    validate_order(n)
    require(n >= 8, (n, "complete-prefix construction starts at order eight"))


def parameters(n: int) -> dict[str, int | bool]:
    validate_order(n)
    N, X, L = n * n, 2 * n - 5, 2 * n - 11
    truncated = 2 * L + int(n >= 8)
    correction = max(0, 9 - n)
    total = truncated + correction
    return {
        "n": n, "N": N, "X": X, "L": L, "start_size": 2 * n + 3,
        "end_size": N - 11, "truncated_minimum": truncated,
        "terminal_correction": correction, "complete_prefix_lower_bound": total,
        "complete_prefix_minimum_is_sharp": n >= 8,
        "frozen_fourth_layer_lower_bound": 42 + total,
    }


def extremal_four(n: int) -> Partition:
    validate_order(n)
    return dtt.extremal_partition(n, 4)


def expected_terminal(n: int, label: Partition) -> Partition:
    validate_construction_order(n)
    require(label in LABELS, (n, label))
    if n == 8 and label == A:
        return (12, 10, 9, 8, 7, 4, 3)
    k = {C: 8 if n >= 9 else 7, A: 7, Z: 5}[label]
    row = list(extremal_four(n))
    row[k - 1] -= 1
    result = tuple(part for part in row if part)
    third._validate_fitted(n, result)
    require(sum(result) == n * n - 11, (n, label, result))
    return result


def _repeat(action: int, count: int) -> list[int]:
    require(type(action) is int and type(count) is int and count >= 0,
            (action, count))
    return [action] * count


def _blocks_A(n: int) -> list[tuple[str, list[int]]]:
    blocks = [
        ("second_row_fill", _repeat(2, 2 * n - 14)),
        ("third_row_initial_fill", _repeat(3, 2 * n - 9)),
        ("fourth_row_entry", [4, 2]),
        ("fourth_row_fill", _repeat(4, 2 * n - 10)),
        ("fifth_row_entry", [5, 3]),
        ("fifth_row_fill", _repeat(5, 2 * n - 11)),
        ("sixth_row_entry", [6, 4]),
        ("sixth_row_fill", _repeat(6, 2 * n - 12)),
        ("seventh_row_fill", _repeat(7, 2 * n - 14)),
        ("eighth_row_entry", [8, 5]),
        ("eighth_row_fill", _repeat(8, 2 * n - 16)),
    ]
    blocks += [(f"row_{j}_fill", _repeat(j, 2 * n + 1 - 2 * j))
               for j in range(9, n + 1)]
    return blocks


def _blocks_Z(n: int) -> list[tuple[str, list[int]]]:
    blocks = [
        ("third_row_entry", [3, 3]),
        ("second_row_fill", _repeat(2, 2 * n - 11)),
        ("third_row_fill", _repeat(3, 2 * n - 13)),
        ("fourth_row_fill", _repeat(4, 2 * n - 11)),
        ("fifth_row_entry", [5, 3, 3]),
        ("fifth_row_fill", _repeat(5, 2 * n - 12)),
        ("sixth_row_entry", [6, 4, 4]),
        ("sixth_row_fill", _repeat(6, 2 * n - 13)),
        ("seventh_row_entry", [7, 5]),
        ("seventh_row_fill", _repeat(7, 2 * n - 14)),
        ("sixth_row_single", [6]),
        ("eighth_row_fill", _repeat(8, 2 * n - 15)),
    ]
    blocks += [(f"row_{j}_fill", _repeat(j, 2 * n + 1 - 2 * j))
               for j in range(9, n + 1)]
    return blocks


def _blocks_C(n: int) -> list[tuple[str, list[int]]]:
    blocks = [("initial_ten_actions", [4, 3, 4, 5, 3, 4, 5, 3, 4, 5])]
    blocks += [(f"ascending_block_{j}", [2, j, j] + list(range(3, j + 1)))
               for j in range(6, n - 1)]
    j = n - 1
    blocks.append(("penultimate_block", [2, j, 3, j] + list(range(4, j))))
    final = ([2, 3, n, 4, 5, 6] + [2, 7, 3, 4, 5, 6] + [2, 3, 4, 5])
    if n == 9:
        blocks.append(("order_nine_final", final))
    elif n == 10:
        blocks.append(("order_ten_final", [9] + list(range(2, 8)) + final))
    else:
        tail = [n - 1] + list(range(2, n - 1))
        for m in range(n - 3, 8, -1):
            tail += list(range(2, m + 1))
        tail += list(range(2, 8)) + final
        blocks.append(("general_final", tail))
    return blocks


def suffix_action_blocks(n: int, label: Partition) -> tuple[tuple[str, tuple[int, ...]], ...]:
    validate_construction_order(n)
    require(label in LABELS, (n, label))
    if n == 8:
        return (("order_eight_explicit", list(ORDER_EIGHT_SUFFIX_ACTIONS[label])),)
    blocks = {C: _blocks_C, A: _blocks_A, Z: _blocks_Z}[label](n)
    return tuple((name, tuple(actions)) for name, actions in blocks)


def suffix_actions(n: int, label: Partition) -> tuple[int, ...]:
    return tuple(action for _, block in suffix_action_blocks(n, label)
                 for action in block)


def suffix_paths(n: int) -> dict[Partition, tuple[Partition, ...]]:
    """Closed paths from the three Round-82 terminals to size N-11."""
    validate_construction_order(n)
    early = cs.continuation_paths(n)
    result = {}
    for label in LABELS:
        member = early[label][-1]
        members = [member]
        for action in suffix_actions(n, label):
            member = third.apply_action(n, member, action)
            members.append(member)
        path = tuple(members)
        par = parameters(n)
        require(len(path) == par["N"] - 2 * n - 13, (n, label, len(path)))
        require([sum(p) for p in path] ==
                list(range(par["start_size"], par["end_size"] + 1)),
                (n, label, "sizes"))
        require(member == expected_terminal(n, label), (n, label, member))
        defects = [third._simple_defect(n, p) for p in path]
        if n >= 9:
            require(set(defects) == {4}, (n, label, set(defects)))
        else:
            expected = [3] if label == A else []
            charged = [p for p, defect in zip(path, defects) if defect != 4]
            expected_vertices = [path[-1]] if label == A else []
            require(charged == expected_vertices,
                    (n, label, "order-eight suffix defects"))
            require([defect for defect in defects if defect != 4] == expected,
                    (n, label, defects))
        result[label] = path
    return result


def complete_prefixes(n: int) -> dict[Partition, tuple[Partition, ...]]:
    paths = {}
    for label, suffix in suffix_paths(n).items():
        early = cs.continuation_paths(n)[label]
        require(early[-1] == suffix[0], (n, label, "join"))
        path = tuple(early) + tuple(suffix[1:])
        require([sum(p) for p in path] ==
                list(range(sum(path[0]), n * n - 10)), (n, label, "prefix sizes"))
        paths[label] = path
    sets = {label: set(path) for label, path in paths.items()}
    for left, right in itertools.combinations(LABELS, 2):
        require(not (sets[left] & sets[right]), (n, left, right, "prefix collision"))
    return paths


def block_certificate(n: int, label: Partition) -> dict:
    """Replay every named closed block and retain its exact boundary state."""
    member = cs.continuation_paths(n)[label][-1]
    records = []
    for name, actions in suffix_action_blocks(n, label):
        start = member
        for action in actions:
            member = third.apply_action(n, member, action)
        records.append({
            "name": name, "action_count": len(actions),
            "start_size": sum(start), "end_size": sum(member),
            "start": list(start), "terminal": list(member),
            "actions": list(actions),
        })
    require(member == expected_terminal(n, label), (n, label, member))
    return {
        "label": list(label), "block_count": len(records),
        "action_count": sum(row["action_count"] for row in records),
        "entry": list(cs.continuation_paths(n)[label][-1]),
        "terminal": list(member), "blocks": records,
    }


def odd_last_signature(partition: Partition) -> tuple[tuple[int, ...], int]:
    """Complete odd-position rows, then the last nonzero row."""
    require(bool(partition), partition)
    return partition[::2], partition[-1]


def pairwise_disjointness_certificate(n: int, detailed: bool = False) -> dict:
    """Exact common-size comparisons; n>=9 uses the odd-rows/last-row lemma."""
    validate_construction_order(n)
    paths = suffix_paths(n)
    by_size = {label: {sum(p): p for p in path} for label, path in paths.items()}
    rows = []
    for left, right in itertools.combinations(LABELS, 2):
        common = sorted(set(by_size[left]) & set(by_size[right]))
        require(common == list(range(2 * n + 3, n * n - 10)),
                (n, left, right, "common sizes"))
        odd_only = last_needed = 0
        last_sizes = []
        for size in common:
            p, q = by_size[left][size], by_size[right][size]
            require(p != q, (n, left, right, size, "equal vertices"))
            if n >= 9:
                require(odd_last_signature(p) != odd_last_signature(q),
                        (n, left, right, size, p, q))
                if p[::2] == q[::2]:
                    require(p[-1] != q[-1], (n, left, right, size))
                    last_needed += 1
                    last_sizes.append(size)
                else:
                    odd_only += 1
        rows.append({
            "labels": [list(left), list(right)], "common_size_count": len(common),
            "odd_position_rows_alone_separate": odd_only,
            "last_row_additionally_required": last_needed if n >= 9 else None,
            "last_row_sizes": last_sizes if detailed or n >= 9 else [],
            "direct_full_vertex_comparison": n == 8,
        })
    return {
        "n": n, "pairs": rows, "pairwise_suffixes_disjoint": True,
        "signature": "(p_1,p_3,p_5,...), p_last" if n >= 9 else None,
        "short_first_four_rows_signature_used": False,
    }


def higher_boundary_vertices(n: int, r: int) -> tuple[Partition, Partition]:
    """The unique old-defect-four canonical and one-part boundary vertices."""
    validate_order(n)
    require(type(r) is int and 5 <= r <= n - 3, (n, r))
    H = list(dtt.extremal_partition(n, r))
    H[0] += r - 4
    canonical = tuple(H)
    H[r + 1] -= 1
    one_part = tuple(part for part in H if part)
    for vertex in (canonical, one_part):
        third._validate_fitted(n, vertex)
        require(third._simple_defect(n, vertex) == 4 and len(vertex) == n,
                (n, r, vertex))
    require(sum(one_part) == sum(canonical) - 1, (n, r, "boundary sizes"))
    require(sum(canonical) == n * n - dtt.triangular(r) + r - 4,
            (n, r, sum(canonical)))
    return canonical, one_part


def higher_boundary_certificate(n: int, detailed: bool = False) -> dict:
    """Compare both boundary sizes; only C at r=5,6 has n rows."""
    validate_construction_order(n)
    require(n >= 9, (n, "closed higher-boundary formula"))
    by_size = {label: {sum(p): p for p in path}
               for label, path in suffix_paths(n).items()}
    records = []
    row_count_exclusions = explicit = 0
    for r in range(5, n - 2):
        H, Hp = higher_boundary_vertices(n, r)
        for name, frozen in (("H", H), ("H_prime", Hp)):
            for label in LABELS:
                member = by_size[label][sum(frozen)]
                row = {"old_layer": r, "candidate": name, "label": list(label),
                       "size": sum(frozen), "new_row_count": len(member)}
                if len(member) < n:
                    row["reason"] = "strictly fewer than n rows"
                    row_count_exclusions += 1
                else:
                    require(label == C and r in (5, 6), (n, r, name, label, member))
                    if name == "H":
                        expected = tuple(frozen[i] + (1 if i == 1 else -1 if i == 7 else 0)
                                         for i in range(n))
                        relation = "C=H_r+e_2-e_8"
                    elif r == 5:
                        expected = tuple(frozen[i] + (1 if i == 6 else -1 if i == 7 else 0)
                                         for i in range(n))
                        relation = "C=H'_5+e_7-e_8"
                    else:
                        expected = tuple(frozen[i] + (1 if i == 1 else -1 if i == 6 else 0)
                                         for i in range(n))
                        relation = "C=H'_6+e_2-e_7"
                    require(member == expected and member != frozen,
                            (n, r, name, member, expected))
                    row["reason"] = relation
                    explicit += 1
                if detailed or row["reason"].startswith("C="):
                    row["new"] = list(member)
                    row["frozen"] = list(frozen)
                records.append(row)
    require(explicit == 4 and row_count_exclusions == 6 * (n - 7) - 4,
            (n, explicit, row_count_exclusions))
    return {
        "n": n, "old_layers": [5, n - 3], "comparison_count": len(records),
        "row_count_exclusions": row_count_exclusions,
        "explicit_one_cell_transfer_comparisons": explicit,
        "H_size": "N-T_r+r-4", "H_prime_size": "N-T_r+r-5",
        "records": records, "all_higher_boundary_candidates_avoided": True,
    }


def low_layer_avoidance_certificate(n: int, detailed: bool = False) -> dict:
    """Exhaust the two remaining low frozen families at every common size."""
    validate_construction_order(n)
    require(n >= 9, n)
    paths = suffix_paths(n)
    by_size = {label: {sum(p): p for p in path} for label, path in paths.items()}
    records = []
    for family, frozen_path in (
        ("canonical_fourth_layer_interior", tri.canonical_interior(n, 4)),
        ("round_77_one_part_four_prefix", op.one_part_prefix(n, 4)),
    ):
        for label in LABELS:
            count = 0
            examples = []
            for frozen in frozen_path:
                member = by_size[label].get(sum(frozen))
                if member is None:
                    continue
                require(member != frozen, (n, family, label, member))
                difference = [i + 1 for i, (a, b) in enumerate(
                    zip(third._padded(n, member), third._padded(n, frozen))) if a != b]
                require(difference, (n, family, label, sum(frozen)))
                count += 1
                if detailed and len(examples) < 3:
                    examples.append({"size": sum(frozen), "new": list(member),
                                     "frozen": list(frozen),
                                     "different_rows": difference})
            records.append({"family": family, "label": list(label),
                            "common_size_comparisons": count,
                            "all_vertices_distinct": True, "examples": examples})
    require(all(row["common_size_comparisons"] == n * n - 2 * n - 13
                for row in records), (n, records))
    return {
        "n": n, "families": records,
        "other_low_layers_excluded_by_old_defect_not_four": True,
        "third_layer_chains_excluded_by_old_defect_not_four": True,
        "canonical_boundary_layers_at_most_four_have_no_new_old_defect_four": True,
        "one_part_suffixes_for_r_at_least_five_have_unique_H_prime": True,
        "all_low_old_defect_four_candidates_avoided": True,
    }


def frozen_avoidance_certificate(n: int, detailed: bool = False) -> dict:
    validate_construction_order(n)
    if n == 8:
        paths = complete_prefixes(n)
        frozen = barrier._frozen_family(n)
        require(not (set().union(*(set(p) for p in paths.values())) & frozen),
                (n, "order-eight frozen collision"))
        return {"n": n, "complete_frozen_set_checked": True,
                "finite_order_eight_direct_check": True,
                "all_complete_prefixes_avoid_frozen_family": True}
    low = low_layer_avoidance_certificate(n, detailed)
    high = higher_boundary_certificate(n, detailed)
    if detailed:
        paths = complete_prefixes(n)
        frozen = barrier._frozen_family(n)
        require(not (set().union(*(set(p) for p in paths.values())) & frozen),
                (n, "detailed frozen collision"))
    return {
        "n": n, "low_layers": low, "higher_boundaries": high,
        "classification": "old defect four leaves only canonical interior 4, one-part prefix 4, H_r, H'_r",
        "complete_frozen_set_checked": detailed,
        "all_complete_prefixes_avoid_frozen_family": True,
    }


def terminal_occupancy_certificate(n: int) -> dict:
    """Round-75 census minus the two already frozen old-defect-four terminals."""
    validate_order(n)
    vertices = pec.post_extremal_vertices(n, 4)
    require(len(vertices) == n - 4, (n, len(vertices)))
    hook = vertices[-1]
    one_part = op.post_extremal_target(n, 4)
    require(hook in tri.canonical_chain(n, 4), (n, "old hook terminal"))
    require(one_part in op.one_part_chain(n, 4), (n, "one-part terminal"))
    require(hook != one_part, (n, hook, one_part))
    available = n - 6
    correction = max(0, 3 - available)
    require(correction == max(0, 9 - n), (n, correction))
    result = {
        "n": n, "post_extremal_old_defect_four_count": n - 4,
        "frozen_old_defect_four_terminals": [list(hook), list(one_part)],
        "unfrozen_old_defect_four_terminal_count": available,
        "new_path_count": 3, "required_non_old_defect_four_terminals": correction,
        "terminal_size": n * n - 11,
        "terminal_charge_is_after_round_82_truncation": True,
    }
    if n >= 8:
        terminals = [expected_terminal(n, label) for label in LABELS]
        require(len(set(terminals)) == 3, (n, terminals))
        modified = [p for p in terminals if third._simple_defect(n, p) != 4]
        require(len(modified) == correction, (n, modified, correction))
        old = [p for p in terminals if third._simple_defect(n, p) == 4]
        require(not (set(old) & {hook, one_part}), (n, "occupied terminal"))
        result["constructed_terminals"] = [list(p) for p in terminals]
        result["constructed_non_old_defect_four_count"] = len(modified)
    return result


def direct_charged_suffix_obstruction(n: int) -> dict:
    """The immediate all-charged continuation from E_4-e_5 is frozen."""
    validate_construction_order(n)
    terminal = expected_terminal(n, Z)
    require(third._simple_defect(n, terminal) == 4 and terminal[0] == 2 * n - 5,
            (n, terminal))
    hit = third.apply_action(n, terminal, 1)
    require(hit in third.third_layer_chain(n, (3,)), (n, hit))
    return {
        "n": n, "label": list(Z), "terminal": list(terminal),
        "only_immediately_charged_action": 1, "frozen_hit": list(hit),
        "owner": "Round-76 third-layer (3) chain",
        "direct_all_charged_suffix_from_this_terminal_possible": False,
        "other_zero_cost_beginnings_or_rearrangements_excluded": False,
    }


def lower_bound_certificate(n: int) -> dict:
    par = parameters(n)
    old = cs.lower_bound_certificate(n)
    census = terminal_occupancy_certificate(n)
    base = sp.layer_bound(4)["layer_modification_lower_bound"]
    B_plus = pec.strengthened_layer_bound(n, 4)["B_r_plus"]
    require(base == 42 and B_plus == max(42, 51 - n), (n, base, B_plus))
    total = old["minimum_additional_prefix_cost_sum"] + census[
        "required_non_old_defect_four_terminals"]
    require(total == par["complete_prefix_lower_bound"], (n, total))
    expected = 8 if n == 7 else 12 if n == 8 else 4 * n - 21
    require(total == expected, (n, total, expected))
    frozen = base + total
    require(frozen == (50 if n == 7 else 54 if n == 8 else 4 * n + 21),
            (n, frozen))
    return {
        "n": n, "B_4": base, "B_4_plus": B_plus,
        "round_82_truncated_minimum": old["minimum_additional_prefix_cost_sum"],
        "terminal_correction": census["required_non_old_defect_four_terminals"],
        "complete_prefix_lower_bound": total,
        "complete_prefix_minimum_is_sharp": n >= 8,
        "order_seven_sharpness_claimed": False,
        "frozen_fourth_layer_lower_bound": frozen,
        "improvement_over_round_82_frozen_lower_bound": 2 if n == 7 else 1 if n == 8 else 0,
        "gap_over_B_4_plus": frozen - B_plus,
        "exact_frozen_minimum_claimed": False,
        "general_B_4_plus_nonsharpness_claimed": False,
    }


def transport_certificate(n: int, detailed: bool = False) -> dict:
    validate_construction_order(n)
    paths = complete_prefixes(n)
    suffix = suffix_paths(n)
    rows = {}
    L = 2 * n - 11
    expected_costs = {C: 6 if n == 8 else L + 1,
                      A: 6 if n == 8 else L, Z: 0}
    for label in LABELS:
        path = paths[label]
        cost = cs.path_cost(n, path)
        require(cost == expected_costs[label], (n, label, cost))
        row = {
            "label": list(label), "entry": list(path[0]),
            "round_82_terminal": list(suffix[label][0]),
            "terminal": list(path[-1]), "terminal_size": sum(path[-1]),
            "vertex_count": len(path), "complete_prefix_cost": cost,
            "suffix_cost": cost - cs.path_cost(n, cs.continuation_paths(n)[label]),
            "suffix_vertex_count": len(suffix[label]),
            "suffix_actions": list(suffix_actions(n, label)),
            "blocks": block_certificate(n, label),
        }
        if detailed:
            row["vertices"] = [list(p) for p in path]
            row["old_defects"] = [third._simple_defect(n, p) for p in path]
        rows[str(list(label))] = row
    total = sum(row["complete_prefix_cost"] for row in rows.values())
    require(total == parameters(n)["complete_prefix_lower_bound"], (n, total))
    return {
        "n": n, "paths": rows, "total_complete_prefix_cost": total,
        "pairwise_disjointness": pairwise_disjointness_certificate(n, detailed),
        "frozen_avoidance": frozen_avoidance_certificate(n, detailed),
        "complete_prefix_minimum_attained": True,
        "complete_prefixes_constructed": 3,
        "complete_stable_chains_constructed": 0,
        "direct_charged_suffix_obstruction": direct_charged_suffix_obstruction(n),
    }


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 7 <= n <= 16, n)
    return {"n": n, "lower_bound": lower_bound_certificate(n),
            "transport": transport_certificate(n, detailed=True) if n >= 8 else None}


def formula_order_certificate(n: int) -> dict:
    validate_order(n)
    return {"n": n, "lower_bound": lower_bound_certificate(n),
            "transport": transport_certificate(n, detailed=False) if n >= 8 else None}


def build_analysis(max_n: int = 12, formula_max_n: int = 60) -> dict:
    require(type(max_n) is int and 7 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 100,
            (max_n, formula_max_n))
    detailed = [detailed_order_certificate(n) for n in range(7, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(7, formula_max_n + 1)]
    for left, right in zip(detailed, formulas):
        require(left["lower_bound"] == right["lower_bound"],
                (left["n"], "lower-bound mismatch"))
        if left["n"] >= 8:
            a, b = left["transport"], right["transport"]
            require(a["total_complete_prefix_cost"] == b["total_complete_prefix_cost"],
                    (left["n"], "cost mismatch"))
            for label in LABELS:
                key = str(list(label))
                require(a["paths"][key]["terminal"] == b["paths"][key]["terminal"] and
                        a["paths"][key]["suffix_actions"] == b["paths"][key]["suffix_actions"],
                        (left["n"], label, "construction mismatch"))
    return {
        "metadata": {
            "witness_kind": "fourth-layer-complete-prefix-round83-v1",
            "round": 83, "date": "2026-12-02",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "scope": "n>=7 lower bound; complete frozen-avoiding prefixes for n>=8",
            "complete_prefix_formula": "8 at n=7 (lower bound only); 12 at n=8; 4n-21 at n>=9",
            "frozen_fourth_layer_lower_bound_formula": "50 at n=7; 54 at n=8; 4n+21 at n>=9",
            "order_seven_minimum_proved_sharp": False,
            "order_eight_and_above_minimum_proved_sharp": True,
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
            "construction": "Round-82 paths joined to closed row-action suffixes; order eight explicit",
            "arbitrary_order_proof": "exact old-defect-four census, H_r/H'_r comparisons, and odd-position-rows/last-row signature",
            "project_dependencies": [
                "defect_top_depth_threshold.py", "fourth_layer_continuation_sharpness.py",
                "fourth_layer_entry_barrier.py", "one_part_stable_transport.py",
                "post_extremal_census.py", "stable_partition_defect_bound.py",
                "third_layer_double_transport.py", "triangular_layer_transport.py"],
        },
        "definitions": {
            "labels": [list(label) for label in LABELS],
            "X": "2n-5", "L": "2n-11", "end_size": "N-11",
            "prefix_cost": "visited vertices whose old simple defect is not four",
            "terminal_census": "E_{n,4}-e_k, k=5,...,n; old hook occupies k=n and one-part (4) occupies k=6",
            "H_r": "E_{n,r}+(r-4)e_1 at size N-T_r+r-4",
            "H_prime_r": "H_r-e_{r+2} at size N-T_r+r-5",
            "disjointness_signature": "complete odd-position rows followed by last nonzero row",
            "scope_boundary": "complete prefixes only; no stable suffix or whole fourth layer",
        },
        "detailed_orders": detailed, "formula_orders": formulas,
        "summary": {
            "detailed_order_count": len(detailed), "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n, "maximum_formula_order": formula_max_n,
            "order_seven_complete_prefix_lower_bound": 8,
            "order_eight_complete_prefix_minimum": 12,
            "order_at_least_nine_complete_prefix_minimum_formula": "4n-21",
            "order_seven_frozen_lower_bound": 50,
            "order_eight_frozen_lower_bound": 54,
            "order_at_least_nine_frozen_lower_bound_formula": "4n+21",
            "new_complete_prefixes": 3, "new_actual_stable_chains": 0,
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
