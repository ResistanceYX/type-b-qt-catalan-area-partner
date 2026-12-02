#!/usr/bin/env python3
"""Round 84: joint completion of the three fourth-layer stable chains.

For n>=10, keep the Round-73 augmented family, both Round-76 chains, and every
Round-77 one-part chain frozen.  Preserve Round 83's C and A complete prefixes,
but redirect Z from E_4-e_5 to E_4-e_9: delete its last row-nine action and put
one row-five action at the very end.  The new Z prefix still has cost zero.
The three short charged suffixes are 1^4,2^3,3 and 1^4,2^3,3,3 (twice).

The resulting chains are pairwise disjoint, avoid the complete frozen family,
and realize (qt)^4([N-13]+2[N-11]).  Their modification counts are
2n-2,2n-2,9.  Together with the old hook's nine and the one-part (4) chain's
seven modifications, this attains Round 83's lower bound 4n+21, hence proves
the exact fourth-layer minimum in this fixed frozen model for every n>=10.
At n=9 the redirected Z terminal E_4-e_9 is the old-hook terminal, so order
nine is deliberately excluded.  No general B_4^+ claim, higher-layer claim,
natural partner, complete target decomposition, or original-problem solution
is made.  No saved target or solver is used by construction or verification.
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import itertools
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import five_string_boundary_transport as fs
from typeb.rowmotion import fourth_layer_complete_prefix as cp
from typeb.rowmotion import fourth_layer_entry_barrier as barrier
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
VerificationError = cp.VerificationError
require = cp.require
LABELS = cp.LABELS
C, A, Z = LABELS
TERMINAL_ROW = {C: 8, A: 7, Z: 9}
CHARGED_SUFFIX_ACTIONS = {
    C: (1, 1, 1, 1, 2, 2, 2, 3),
    A: (1, 1, 1, 1, 2, 2, 2, 3, 3),
    Z: (1, 1, 1, 1, 2, 2, 2, 3, 3),
}


def validate_order(n: int) -> None:
    cp.validate_order(n)
    require(type(n) is int and n >= 10, (n, "joint stable completion starts at order ten"))


def validate_redirect_order(n: int) -> None:
    cp.validate_order(n)
    require(type(n) is int and n >= 9, (n, "redirected Z suffix starts at order nine"))


def parameters(n: int) -> dict[str, int | bool]:
    validate_order(n)
    N, L = n * n, 2 * n - 11
    return {
        "n": n, "N": N, "L": L, "prefix_end_size": N - 11,
        "C_entry_size": 11, "A_Z_entry_size": 10,
        "C_end_size": N - 3, "A_Z_end_size": N - 2,
        "C_length": N - 13, "A_Z_length": N - 11,
        "new_chain_vertex_count": 3 * N - 35,
        "new_chain_modification_total": 4 * n + 5,
        "frozen_old_hook_and_one_part_modifications": 16,
        "frozen_fourth_layer_exact_minimum": 4 * n + 21,
        "current_formal_chain_count": 2 * n + 9,
        "current_covered_vertex_count": 2 * n**3 + 6 * n**2 - 17 * n - 25,
        "order_nine_covered_by_this_construction": False,
        "general_B_4_plus_exactness_claimed": False,
    }


def expected_terminal(n: int, label: Partition) -> Partition:
    validate_order(n)
    require(label in LABELS, (n, label))
    row = list(cp.extremal_four(n))
    row[TERMINAL_ROW[label] - 1] -= 1
    result = tuple(part for part in row if part)
    third._validate_fitted(n, result)
    require(sum(result) == n * n - 11 and
            third._simple_defect(n, result) == 4, (n, label, result))
    return result


def redirected_z_action_blocks(n: int) -> tuple[tuple[str, tuple[int, ...]], ...]:
    """Round-83 Z blocks, with the final row-nine action moved to row five."""
    validate_redirect_order(n)
    blocks = []
    found = False
    for name, actions in cp.suffix_action_blocks(n, Z):
        word = list(actions)
        if name == "row_9_fill":
            require(word and word[-1] == 9 and len(word) == 2 * n - 17,
                    (n, name, word))
            word = word[:-1]
            require(len(word) == 2 * n - 18, (n, len(word)))
            found = True
        blocks.append((name, tuple(word)))
    require(found, (n, "missing row_9_fill"))
    blocks.append(("late_fifth_row_completion", (5,)))
    return tuple(blocks)


def redirected_z_actions(n: int) -> tuple[int, ...]:
    return tuple(action for _, word in redirected_z_action_blocks(n)
                 for action in word)


@functools.lru_cache(maxsize=None)
def _redirected_z_suffix_path(n: int) -> tuple[Partition, ...]:
    validate_redirect_order(n)
    member = cp.cs.continuation_paths(n)[Z][-1]
    members = [member]
    for _, word in redirected_z_action_blocks(n):
        for action in word:
            member = third.apply_action(n, member, action)
            members.append(member)
    path = tuple(members)
    require(len(redirected_z_actions(n)) == len(cp.suffix_actions(n, Z)),
            (n, "redirect changed the action count"))
    require([sum(p) for p in path] == list(range(2 * n + 3, n * n - 10)),
            (n, "redirected Z sizes"))
    require(all(third._simple_defect(n, p) == 4 for p in path),
            (n, "redirected Z defects"))
    row = list(cp.extremal_four(n))
    row[8] -= 1
    require(member == tuple(part for part in row if part),
            (n, member, "redirected Z terminal"))
    return path


def redirected_z_suffix_path(n: int) -> tuple[Partition, ...]:
    validate_redirect_order(n)
    return _redirected_z_suffix_path(n)


@functools.lru_cache(maxsize=None)
def _complete_prefixes(n: int) -> dict[Partition, tuple[Partition, ...]]:
    validate_order(n)
    old = cp.complete_prefixes(n)
    early = cp.cs.continuation_paths(n)[Z]
    suffix = _redirected_z_suffix_path(n)
    require(early[-1] == suffix[0], (n, "redirected Z join"))
    redirected = tuple(early) + tuple(suffix[1:])
    result = {C: old[C], A: old[A], Z: redirected}
    for label, path in result.items():
        require(path[-1] == expected_terminal(n, label), (n, label, path[-1]))
        require([sum(p) for p in path] ==
                list(range(sum(path[0]), n * n - 10)), (n, label, "prefix sizes"))
    expected_cost = {C: 2 * n - 10, A: 2 * n - 11, Z: 0}
    for label, path in result.items():
        require(cp.cs.path_cost(n, path) == expected_cost[label],
                (n, label, cp.cs.path_cost(n, path)))
    return result


def complete_prefixes(n: int) -> dict[Partition, tuple[Partition, ...]]:
    validate_order(n)
    return dict(_complete_prefixes(n))


@functools.lru_cache(maxsize=None)
def _charged_suffixes(n: int) -> dict[Partition, tuple[Partition, ...]]:
    """Include the old-defect-four prefix terminal, then every charged vertex."""
    validate_order(n)
    prefixes = _complete_prefixes(n)
    result = {}
    for label in LABELS:
        members = [prefixes[label][-1]]
        for action in CHARGED_SUFFIX_ACTIONS[label]:
            members.append(third.apply_action(n, members[-1], action))
        path = tuple(members)
        require(len(path) == (9 if label == C else 10), (n, label, len(path)))
        require([sum(p) for p in path] ==
                list(range(n * n - 11, n * n - (2 if label == C else 1))),
                (n, label, "charged suffix sizes"))
        defects = [third._simple_defect(n, p) for p in path]
        require(defects == [4, 3, 2, 1] + [0] * (len(path) - 4),
                (n, label, defects))
        result[label] = path
    return result


def charged_suffixes(n: int) -> dict[Partition, tuple[Partition, ...]]:
    validate_order(n)
    return dict(_charged_suffixes(n))


@functools.lru_cache(maxsize=None)
def _stable_chains(n: int) -> dict[Partition, tuple[Partition, ...]]:
    validate_order(n)
    prefixes, suffixes = _complete_prefixes(n), _charged_suffixes(n)
    result = {}
    for label in LABELS:
        require(prefixes[label][-1] == suffixes[label][0], (n, label, "suffix join"))
        path = tuple(prefixes[label]) + tuple(suffixes[label][1:])
        formal = sp.stable_string_parameters(n, label)
        require((sum(path[0]), sum(path[-1]), len(path)) ==
                (formal["entry_size"], formal["end_size"], formal["L"]),
                (n, label, "formal endpoints"))
        require([sum(p) for p in path] ==
                list(range(formal["entry_size"], formal["end_size"] + 1)),
                (n, label, "chain sizes"))
        result[label] = path
    return result


def stable_chains(n: int) -> dict[Partition, tuple[Partition, ...]]:
    validate_order(n)
    return dict(_stable_chains(n))


def deficiencies(n: int, partition: Partition) -> tuple[int, ...]:
    validate_order(n)
    third._validate_fitted(n, partition)
    delta = tuple(2 * n + 1 - 2 * i for i in range(1, n + 1))
    padded = third._padded(n, partition)
    return tuple(a - b for a, b in zip(delta, padded))


def expected_suffix_deficiency(n: int, label: Partition, area: int) -> tuple[int, ...]:
    validate_order(n)
    require(label in LABELS and type(area) is int, (n, label, area))
    maximum = 3 if label == C else 2
    require(maximum <= area <= 11, (n, label, area))
    row = [0] * n
    if 7 <= area <= 11:
        row[:4] = [area - 7, 3, 2, 1]
    elif 4 <= area <= 7:
        row[:4] = [0, area - 4, 2, 1]
    elif area == 3:
        row[:4] = [0, 0, 1, 1]
    else:
        row[:4] = [0, 0, 0, 1]
    row[TERMINAL_ROW[label] - 1] += 1
    return tuple(row)


def suffix_deficiency_certificate(n: int, label: Partition) -> dict:
    suffix = _charged_suffixes(n)[label]
    records = []
    for member in suffix:
        area = n * n - sum(member)
        expected = expected_suffix_deficiency(n, label, area)
        actual = deficiencies(n, member)
        require(actual == expected and sum(actual) == area,
                (n, label, area, actual, expected))
        records.append({"area": area, "size": sum(member),
                        "old_defect": third._simple_defect(n, member),
                        "deficiencies": list(actual)})
    return {"label": list(label), "terminal_extra_row": TERMINAL_ROW[label],
            "records": records,
            "formula": "(j-7,3,2,1)+e_k for 7<=j<=11; (0,j-4,2,1)+e_k for 4<=j<=7; then row-three actions",
            "all_vertices_after_prefix_terminal_are_charged": True}


def redirected_z_block_certificate(n: int) -> dict:
    validate_redirect_order(n)
    member = cp.cs.continuation_paths(n)[Z][-1]
    records = []
    for name, word in redirected_z_action_blocks(n):
        start = member
        for action in word:
            member = third.apply_action(n, member, action)
        records.append({
            "name": name, "actions": list(word), "action_count": len(word),
            "start_size": sum(start), "end_size": sum(member),
            "start": list(start), "terminal": list(member),
        })
    require(member == _redirected_z_suffix_path(n)[-1], (n, "block terminal"))
    return {
        "n": n, "entry": list(_redirected_z_suffix_path(n)[0]),
        "terminal": list(member), "blocks": records,
        "action_count": sum(row["action_count"] for row in records),
        "row_9_fill_count": 2 * n - 18,
        "late_fifth_row_completion_count": 1,
        "old_defect_four_throughout": True,
        "early_fifth_row_completion_used": False,
    }


def redirected_z_frozen_avoidance_certificate(n: int, detailed: bool = False) -> dict:
    """Old-defect-four census for the redirected zero-cost Z suffix."""
    validate_order(n)
    path = _redirected_z_suffix_path(n)
    by_size = {sum(p): p for p in path}
    low_records = []
    for family, frozen_path in (
        ("canonical_fourth_layer_interior", tri.canonical_interior(n, 4)),
        ("round_77_one_part_four_prefix", op.one_part_prefix(n, 4)),
    ):
        comparisons = 0
        examples = []
        for frozen in frozen_path:
            member = by_size.get(sum(frozen))
            if member is None:
                continue
            require(member != frozen, (n, family, member, frozen))
            difference = [i + 1 for i, (a, b) in enumerate(
                zip(third._padded(n, member), third._padded(n, frozen))) if a != b]
            require(difference, (n, family, sum(frozen)))
            comparisons += 1
            if detailed and len(examples) < 3:
                examples.append({"size": sum(frozen), "new": list(member),
                                 "frozen": list(frozen), "different_rows": difference})
        require(comparisons == n * n - 2 * n - 13, (n, family, comparisons))
        low_records.append({"family": family, "common_size_comparisons": comparisons,
                            "all_vertices_distinct": True, "examples": examples})
    high_records = []
    for r in range(5, n - 2):
        for name, frozen in zip(("H", "H_prime"), cp.higher_boundary_vertices(n, r)):
            member = by_size[sum(frozen)]
            require(len(member) < n and member != frozen,
                    (n, r, name, member, frozen))
            row = {"old_layer": r, "candidate": name, "size": sum(frozen),
                   "reason": "redirected Z has strictly fewer than n rows"}
            if detailed:
                row["new"] = list(member)
                row["frozen"] = list(frozen)
            high_records.append(row)
    require(len(high_records) == 2 * (n - 7), (n, len(high_records)))
    if detailed:
        frozen = barrier._frozen_family(n)
        require(not (set(path) & frozen), (n, "redirected Z full frozen collision"))
    return {
        "n": n, "low_families": low_records, "higher_boundaries": high_records,
        "higher_boundary_comparison_count": len(high_records),
        "H_size": "N-T_r+r-4", "H_prime_size": "N-T_r+r-5=|H_r|-1",
        "all_higher_comparisons_use_strict_row_count": True,
        "other_old_defect_four_candidates": "none, by the Round-83 frozen census",
        "complete_frozen_set_checked": detailed,
        "redirected_z_suffix_avoids_frozen_family": True,
    }


def _frozen_family_names(n: int) -> list[str]:
    validate_order(n)
    return (["principal_zero"] + [f"canonical_{d}" for d in range(1, n)] +
            ["alternate_defect_two"] +
            [f"third_layer_{label}" for label in third.LABELS] +
            [f"one_part_{r}" for r in range(4, n - 2)])


@functools.lru_cache(maxsize=None)
def _principal_zero_near_top(n: int) -> tuple[Partition, ...]:
    """Areas 10,...,2 of the row-filling principal zero-defect chain."""
    validate_order(n)
    result = []
    for area in range(10, 1, -1):
        row = list(gsp.staircase(n))
        if area == 2:
            row[-2], row[-1] = 2, 0
        elif area == 3:
            row[-2], row[-1] = 1, 0
        elif area == 4:
            row[-2], row[-1] = 0, 0
        elif 5 <= area <= 9:
            row[-3] = 9 - area
            row[-2] = row[-1] = 0
        else:
            row[-4] = 6
            row[-3:] = [0, 0, 0]
        member = tuple(part for part in row if part)
        third._validate_fitted(n, member)
        require(sum(member) == n * n - area and
                third._simple_defect(n, member) == 0, (n, area, member))
        result.append(member)
    return tuple(result)


@functools.lru_cache(maxsize=None)
def _one_part_suffix(n: int, r: int) -> tuple[Partition, ...]:
    """Only the triangular suffix; do not replay the long stable prefix."""
    validate_order(n)
    op.validate_scope(n, r)
    member = op.post_extremal_target(n, r)
    members = [member]
    for action in op.suffix_actions(n, r):
        member = third.apply_action(n, member, action)
        members.append(member)
    return tuple(members)


@functools.lru_cache(maxsize=None)
def _alternate_two_near_top(n: int) -> tuple[Partition, ...]:
    """Closed alternate-defect-two interior replay without unrelated regressions."""
    validate_order(n)
    b = fs.bt.row_bounds(n)
    prefix = [3, 2, 1]
    members = [tuple(prefix)]
    for part in range(4, b[0] + 1):
        prefix[0] = part
        members.append(tuple(prefix))
    for part in range(3, b[1]):
        prefix[1] = part
        members.append(tuple(prefix))
    for part in range(2, b[2]):
        prefix[2] = part
        members.append(tuple(prefix))
    prefix.append(1)
    members.append(tuple(prefix))
    prefix[1] = b[1]
    members.append(tuple(prefix))
    for row in range(3, n):
        for part in range(2 if row == 3 else 1, b[row] + 1):
            if len(prefix) == row:
                prefix.append(part)
            else:
                require(len(prefix) == row + 1, (n, row, prefix))
                prefix[row] = part
            members.append(tuple(prefix))
    expected_last = (b[0], b[1], b[2] - 1) + b[3:]
    require(members[-1] == expected_last and sum(members[-1]) == n * n - 4,
            (n, members[-1]))
    near = [p for p in members if n * n - 10 <= sum(p) <= n * n - 4]
    near.extend(fs.alternate_defect_two_boundary(n))
    require([sum(p) for p in near] == list(range(n * n - 10, n * n - 1)),
            (n, "alternate near-top sizes"))
    for member in near:
        third._validate_fitted(n, member)
    return tuple(near)


@functools.lru_cache(maxsize=None)
def _canonical_near_top(n: int) -> tuple[tuple[str, Partition], ...]:
    """Canonical vertices at areas 2,...,10 without replaying whole chains."""
    validate_order(n)
    N = n * n
    result = []
    for d in range(1, n):
        T = d * (d + 1) // 2
        for area in range(2, 11):
            if area < T:
                # Boundary action number T-area: complete whole row blocks at
                # once instead of materializing all T-1 boundary vertices.
                row = list(cp.dtt.extremal_partition(n, d))
                remaining = T - area
                for i in range(d - 1):
                    count = min(remaining, d - i)
                    row[i] += count
                    remaining -= count
                    if remaining == 0:
                        break
                require(remaining == 0, (n, d, area, remaining))
                member = tuple(row)
            elif area == T:
                member = cp.dtt.extremal_partition(n, d)
            else:
                # T_d<area<=10 forces d<=3.
                require(d <= 3, (n, d, area))
                member = next(p for p in tri.canonical_interior(n, d)
                              if sum(p) == N - area)
            third._validate_fitted(n, member)
            require(sum(member) == N - area, (n, d, area, member))
            result.append((f"canonical_{d}", member))
    return tuple(result)


@functools.lru_cache(maxsize=None)
def _near_top_frozen_census(n: int) -> dict[int, tuple[tuple[str, Partition], ...]]:
    """All frozen vertices of sizes N-10,...,N-2, by closed formula."""
    validate_order(n)
    N = n * n
    by_size: dict[int, list[tuple[str, Partition]]] = {}

    def add(name: str, members) -> None:
        for member in members:
            if N - 10 <= sum(member) <= N - 2:
                by_size.setdefault(sum(member), []).append((name, member))

    add("principal_zero", _principal_zero_near_top(n))
    for name, member in _canonical_near_top(n):
        add(name, (member,))
    add("alternate_defect_two", _alternate_two_near_top(n))
    for label in third.LABELS:
        add(f"third_layer_{label}", third.third_layer_chain(n, label))
    for r in range(4, n - 2):
        add(f"one_part_{r}", _one_part_suffix(n, r))
    result = {}
    for size, rows in by_size.items():
        vertices = [member for _, member in rows]
        require(len(vertices) == len(set(vertices)), (n, size, "frozen duplicate"))
        result[size] = tuple(rows)
    require(set(result) == set(range(N - 10, N - 1)),
            (n, "incomplete near-top size census"))
    return result


def near_top_avoidance_certificate(n: int, detailed: bool = False) -> dict:
    """Compare every charged-suffix vertex with every same-size frozen vertex."""
    validate_order(n)
    census = _near_top_frozen_census(n)
    suffixes = _charged_suffixes(n)
    rows = {}
    for label in LABELS:
        comparisons = 0
        per_area = []
        examples = []
        for member in suffixes[label]:
            area = n * n - sum(member)
            if area == 11:
                # This old-defect-four terminal is covered by the prefix census.
                if detailed:
                    require(member not in barrier._frozen_family(n),
                            (n, label, "charged-suffix entry collision"))
                continue
            candidates = census[sum(member)]
            for name, frozen in candidates:
                require(member != frozen, (n, label, area, name, member, frozen))
                difference = [i + 1 for i, (a, b) in enumerate(
                    zip(third._padded(n, member), third._padded(n, frozen))) if a != b]
                require(difference, (n, label, area, name))
                comparisons += 1
                if detailed and len(examples) < 4:
                    examples.append({"area": area, "frozen_family": name,
                                     "different_rows": difference})
            per_area.append({"area": area, "frozen_candidate_count": len(candidates),
                             "all_distinct": True})
        expected_areas = list(range(10, (2 if label == C else 1), -1))
        require([row["area"] for row in per_area] == expected_areas,
                (n, label, per_area))
        rows[str(list(label))] = {
            "label": list(label), "comparison_count": comparisons,
            "areas": per_area, "examples": examples,
            "all_same_size_frozen_vertices_distinct": True,
        }
    return {
        "n": n, "paths": rows,
        "frozen_size_interval": [n * n - 10, n * n - 2],
        "closed_formula_families": _frozen_family_names(n),
        "includes_principal_zero_canonical_boundaries_alternate_two_third_and_one_part": True,
        "finite_fitted_partition_enumeration_used": False,
        "complete_frozen_set_checked": detailed,
        "all_charged_suffixes_avoid_frozen_family": True,
    }


def frozen_avoidance_certificate(n: int, detailed: bool = False) -> dict:
    validate_order(n)
    # Round 83 proves the early segments and the unchanged C/A prefixes.  Its
    # old Z check is harmless extra regression; redirected Z is proved below.
    legacy = cp.frozen_avoidance_certificate(n, detailed)
    redirected = redirected_z_frozen_avoidance_certificate(n, detailed)
    near_top = near_top_avoidance_certificate(n, detailed)
    if detailed:
        frozen = barrier._frozen_family(n)
        paths = _stable_chains(n)
        require(not (set().union(*(set(path) for path in paths.values())) & frozen),
                (n, "complete stable-chain frozen collision"))
    return {
        "n": n, "round_83_legacy_prefixes": legacy,
        "redirected_z_prefix": redirected, "charged_suffixes": near_top,
        "complete_new_stable_chains_checked": detailed,
        "all_three_complete_chains_avoid_frozen_family": True,
    }


def odd_last_signature(partition: Partition) -> tuple[tuple[int, ...], int]:
    require(bool(partition), partition)
    return partition[::2], partition[-1]


def pairwise_disjointness_certificate(n: int, detailed: bool = False) -> dict:
    """Use the complete odd-position-rows/last-row signature on full chains."""
    validate_order(n)
    paths = _stable_chains(n)
    by_size = {label: {sum(p): p for p in path} for label, path in paths.items()}
    rows = []
    for left, right in itertools.combinations(LABELS, 2):
        common = sorted(set(by_size[left]) & set(by_size[right]))
        first = 11 if C in (left, right) else 10
        last = n * n - (3 if C in (left, right) else 2)
        require(common == list(range(first, last + 1)),
                (n, left, right, common[:2], common[-2:]))
        odd_only = last_needed = 0
        last_sizes = []
        for size in common:
            p, q = by_size[left][size], by_size[right][size]
            require(p != q and odd_last_signature(p) != odd_last_signature(q),
                    (n, left, right, size, p, q))
            if p[::2] == q[::2]:
                require(p[-1] != q[-1], (n, left, right, size))
                last_needed += 1
                last_sizes.append(size)
            else:
                odd_only += 1
        if detailed:
            require(not (set(paths[left]) & set(paths[right])),
                    (n, left, right, "direct full-chain collision"))
        rows.append({
            "labels": [list(left), list(right)],
            "common_size_interval": [first, last], "common_size_count": len(common),
            "odd_position_rows_alone_separate": odd_only,
            "last_row_additionally_required": last_needed,
            "last_row_sizes": last_sizes if detailed else [],
            "all_common_size_signatures_distinct": True,
        })
    return {"n": n, "pairs": rows, "signature": "(p_1,p_3,p_5,...),p_last",
            "covers_early_prefix_redirected_prefix_and_charged_suffix": True,
            "pairwise_complete_chains_disjoint": True}


def order_nine_obstruction() -> dict:
    """The sole redirected-Z prefix collision at n=9 is the old-hook terminal."""
    n = 9
    path = _redirected_z_suffix_path(n)
    frozen = barrier._frozen_family(n)
    collisions = set(path) & frozen
    terminal = path[-1]
    old_hook_terminal = next(p for p in tri.canonical_chain(n, 4)
                             if sum(p) == n * n - 11)
    require(terminal == old_hook_terminal and collisions == {terminal},
            (n, collisions, terminal, old_hook_terminal))
    row = list(cp.extremal_four(n))
    row[8] -= 1
    require(terminal == tuple(part for part in row if part), (n, terminal))
    return {
        "n": 9, "redirected_terminal": list(terminal),
        "owner": "Round-73 fourth-layer old hook",
        "collision_count": len(collisions), "sole_collision_is_terminal": True,
        "joint_stable_completion_constructed_at_order_nine": False,
        "other_order_nine_constructions_excluded": False,
    }


def _digest_json(value: object) -> str:
    packed = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(packed.encode()).hexdigest()


def _actual_path_certificate(n: int, label: Partition,
                             path: tuple[Partition, ...]) -> dict:
    words = [gsp.path_from_partition(n, p) for p in path]
    for k, (parent, child) in enumerate(zip(path, path[1:])):
        require(words[k] in research.local_covers(words[k + 1]),
                (n, label, k, "not an actual path cover"))
        before, after = research.path_cells(words[k]), research.path_cells(words[k + 1])
        require(after < before and len(before - after) == 1,
                (n, label, k, "actual path saturation"))
    require(all(research.area(word) == n * n - sum(p)
                for word, p in zip(words, path)), (n, label, "actual areas"))
    string = dpr.string_defect_certificate(n, list(path), [4] * len(path))
    formal = sp.stable_string_parameters(n, label)
    require(string["target_string_compatible"] and
            (string["entry_size_v"], string["end_size_e"], string["length"]) ==
            (formal["entry_size"], formal["end_size"], formal["L"]),
            (n, label, string, formal))
    return {
        "actual_path_edges_checked": len(path) - 1,
        "actual_areas_checked": len(path),
        "actual_path_digest_sha256": _digest_json(words),
        "formal_string_compatible": True,
        "actual_area_statistic_terms_checked": len(path),
    }


def lower_bound_attainment_certificate(n: int) -> dict:
    validate_order(n)
    old = cp.lower_bound_certificate(n)
    require(old["frozen_fourth_layer_lower_bound"] == 4 * n + 21,
            (n, old["frozen_fourth_layer_lower_bound"]))
    paths = _stable_chains(n)
    prefix_costs = {label: cp.cs.path_cost(n, _complete_prefixes(n)[label])
                    for label in LABELS}
    suffix_costs = {label: sum(third._simple_defect(n, p) != 4
                               for p in _charged_suffixes(n)[label])
                    for label in LABELS}
    require(prefix_costs == {C: 2 * n - 10, A: 2 * n - 11, Z: 0},
            (n, prefix_costs))
    require(suffix_costs == {C: 8, A: 9, Z: 9}, (n, suffix_costs))
    modifications = {label: cp.cs.path_cost(n, paths[label]) for label in LABELS}
    require(modifications == {C: 2 * n - 2, A: 2 * n - 2, Z: 9},
            (n, modifications))
    # Independently identify the two already-frozen fourth-layer accounts.
    old_hook = tri.canonical_chain(n, 4)
    one_part = op.one_part_chain(n, 4)
    old_hook_cost = sum(third._simple_defect(n, p) != 4 for p in old_hook)
    one_part_cost = sum(third._simple_defect(n, p) != 4 for p in one_part)
    require((old_hook_cost, one_part_cost) == (9, 7),
            (n, old_hook_cost, one_part_cost))
    total = sum(modifications.values()) + old_hook_cost + one_part_cost
    require(total == 4 * n + 21 == old["frozen_fourth_layer_lower_bound"],
            (n, total))
    return {
        "n": n, "prefix_costs": {str(list(k)): v for k, v in prefix_costs.items()},
        "suffix_costs": {str(list(k)): v for k, v in suffix_costs.items()},
        "new_chain_modifications": {str(list(k)): v for k, v in modifications.items()},
        "old_hook_modifications": old_hook_cost,
        "one_part_four_modifications": one_part_cost,
        "total_modifications": total,
        "round_83_lower_bound": old["frozen_fourth_layer_lower_bound"],
        "lower_bound_attained": True,
        "exact_frozen_fourth_layer_minimum": total,
        "B_4_plus": old["B_4_plus"], "gap_over_B_4_plus": total - old["B_4_plus"],
        "general_B_4_plus_sharpness_or_nonsharpness_claimed": False,
    }


def transport_certificate(n: int, detailed: bool = False) -> dict:
    validate_order(n)
    paths = _stable_chains(n)
    rows = {}
    for label in LABELS:
        path = paths[label]
        formal = sp.stable_string_parameters(n, label)
        prefix_cost = cp.cs.path_cost(n, _complete_prefixes(n)[label])
        suffix_cost = sum(third._simple_defect(n, p) != 4
                          for p in _charged_suffixes(n)[label])
        total = cp.cs.path_cost(n, path)
        # The shared join has old defect four, so including it in both segments
        # does not change the charged-vertex sum.
        require(third._simple_defect(n, _complete_prefixes(n)[label][-1]) == 4,
                (n, label, "charged join"))
        require(total == prefix_cost + suffix_cost,
                (n, label, total, prefix_cost, suffix_cost))
        row = {
            "label": list(label), "entry": list(path[0]), "terminal": list(path[-1]),
            "prefix_terminal": list(_complete_prefixes(n)[label][-1]),
            "prefix_terminal_row_deleted": TERMINAL_ROW[label],
            "entry_size": sum(path[0]), "end_size": sum(path[-1]),
            "vertex_count": len(path), "formal_parameters": formal,
            "prefix_modifications": prefix_cost, "suffix_modifications": suffix_cost,
            "modification_count": total,
            "charged_suffix_actions": list(CHARGED_SUFFIX_ACTIONS[label]),
            "suffix_deficiencies": suffix_deficiency_certificate(n, label),
            "formal_string": f"(qt)^4[N-{13 if label == C else 11}]_q,t",
        }
        if detailed:
            row["vertices"] = [list(p) for p in path]
            row["old_defects"] = [third._simple_defect(n, p) for p in path]
            row["actual_path"] = _actual_path_certificate(n, label, path)
        rows[str(list(label))] = row
    total_vertices = sum(row["vertex_count"] for row in rows.values())
    require(total_vertices == 3 * n * n - 35, (n, total_vertices))
    attainment = lower_bound_attainment_certificate(n)
    return {
        "n": n, "paths": rows, "total_new_vertices": total_vertices,
        "attainment": attainment,
        "pairwise_disjointness": pairwise_disjointness_certificate(n, detailed),
        "frozen_avoidance": frozen_avoidance_certificate(n, detailed),
        "redirected_z_blocks": redirected_z_block_certificate(n),
        "joint_formal_string": "(qt)^4([N-13]_{q,t}+2[N-11]_{q,t})",
        "complete_stable_chains_constructed": 3,
        "current_formal_chain_count": 2 * n + 9,
        "current_covered_vertex_count": 2 * n**3 + 6 * n**2 - 17 * n - 25,
        "order_nine_formula_applied": False,
        "all_actual_paths_checked": detailed,
    }


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 10 <= n <= 16, n)
    return {"n": n, "transport": transport_certificate(n, detailed=True)}


def formula_order_certificate(n: int) -> dict:
    validate_order(n)
    return {"n": n, "transport": transport_certificate(n, detailed=False)}


def build_analysis(max_n: int = 12, formula_max_n: int = 60) -> dict:
    require(type(max_n) is int and 10 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 100,
            (max_n, formula_max_n))
    detailed = [detailed_order_certificate(n) for n in range(10, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(10, formula_max_n + 1)]
    for left, right in zip(detailed, formulas):
        a, b = left["transport"], right["transport"]
        require(a["total_new_vertices"] == b["total_new_vertices"] and
                a["attainment"] == b["attainment"] and
                a["current_formal_chain_count"] == b["current_formal_chain_count"] and
                a["current_covered_vertex_count"] == b["current_covered_vertex_count"],
                (left["n"], "detail/formula summary mismatch"))
        for label in LABELS:
            key = str(list(label))
            x, y = a["paths"][key].copy(), b["paths"][key].copy()
            for extra in ("vertices", "old_defects", "actual_path"):
                x.pop(extra)
            require(x == y, (left["n"], label, "detail/formula path mismatch"))
    nine = order_nine_obstruction()
    return {
        "metadata": {
            "witness_kind": "fourth-layer-stable-completion-round84-v1",
            "round": 84, "date": "2026-12-02",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "scope": "fixed frozen model; three remaining fourth-layer stable chains for n>=10",
            "joint_stable_chains_constructed_for_n_at_least_ten": True,
            "exact_frozen_fourth_layer_minimum_formula": "4n+21 for n>=10",
            "order_nine_constructed_by_this_method": False,
            "orders_seven_eight_nine_joint_completion_claimed": False,
            "general_B_4_plus_proved_sharp_or_nonsharp": False,
            "all_higher_stable_layers_constructed": False,
            "C002_proved": False, "C002_disproved": False,
            "natural_area_partner_found": False,
            "complete_target_string_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "detailed_orders": [10, max_n], "formula_orders": [10, formula_max_n],
            "reads_saved_target": False, "calls_solver": False,
            "construction": "Round-83 C/A prefixes; redirected zero-cost Z; short charged suffixes",
            "arbitrary_order_proof": "closed action replay, old-defect-four census, complete near-top frozen-family comparisons, and full odd-position-rows/last-row signatures",
            "project_dependencies": [
                "defect_preserving_rewiring.py", "five_string_boundary_transport.py",
                "fourth_layer_complete_prefix.py", "fourth_layer_entry_barrier.py",
                "global_strict_partition.py", "one_part_stable_transport.py",
                "stable_partition_defect_bound.py", "third_layer_double_transport.py",
                "triangular_layer_transport.py"],
        },
        "definitions": {
            "labels": [list(label) for label in LABELS],
            "terminal_rows_deleted": {str(list(k)): TERMINAL_ROW[k] for k in LABELS},
            "redirected_Z": "delete one final action 9 from row_9_fill; append action 5 after the whole suffix",
            "charged_suffix_C": "1^4,2^3,3",
            "charged_suffix_A_Z": "1^4,2^3,3,3",
            "modification_account": "(2n-2)+(2n-2)+9+9+7=4n+21",
            "joint_formal_string": "(qt)^4([N-13]+2[N-11])",
            "disjointness_signature": "complete odd-position rows followed by last nonzero row",
            "scope_boundary": "fixed frozen model only; n=9 is not completed by this construction",
        },
        "order_nine_obstruction": nine,
        "detailed_orders": detailed, "formula_orders": formulas,
        "summary": {
            "detailed_order_count": len(detailed), "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n, "maximum_formula_order": formula_max_n,
            "new_actual_stable_chains_per_order": 3,
            "new_chain_vertex_formula": "3n^2-35",
            "exact_frozen_fourth_layer_minimum_formula": "4n+21 for n>=10",
            "current_formal_chain_count_formula": "2n+9 for n>=10",
            "current_covered_vertex_count_formula": "2n^3+6n^2-17n-25 for n>=10",
            "order_nine_formal_chain_count_remains": 24,
            "order_nine_uses_old_coverage_formula": True,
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
