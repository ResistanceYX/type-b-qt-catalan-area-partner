#!/usr/bin/env python3
"""Round 88: near-hook two-part stable chains and low-order exact minima.

For r>=5 and n>=r+5, closed row actions construct the (r-1,1) chain from
F_r=(r+1,r-1,r-2,1) to size n^2-r+1.  The prefix has constant simple defect r
and ends at E_{n,r}-e_{n-1}; the suffix is the first T_{r-1}+2 triangular
boundary actions.  Each chain has exactly T_{r-1}+2 modifications and realizes
(qt)^(r-1)[n^2-4r+3].  The new chains are pairwise disjoint and avoid every
Round-73/76/77 chain and every completed fourth-layer chain.

At orders eight and nine, complete single-label layered enumeration proves that
the fifth-layer (4,1) chain needs at least 13 modifications; explicit paths
attain 13.  These are single-label frozen-model minima, not a joint fifth-layer
minimum.  No saved target or solver is read or called.  No whole fifth layer,
general B_r^+ sharpness, natural partner, or original-problem solution is
claimed.
"""

from __future__ import annotations

import argparse
from collections import Counter
import functools
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import fourth_layer_order_eight_completion as eight
from typeb.rowmotion import fourth_layer_order_nine_completion as nine
from typeb.rowmotion import fourth_layer_stable_completion as fourth
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
VerificationError = dpr.VerificationError
require = dpr.require


def validate_scope(n: int, r: int) -> None:
    sp.validate_order(n)
    require(type(r) is int and r >= 5 and n >= r + 5, (n, r))


def label(r: int) -> Partition:
    require(type(r) is int and r >= 5, r)
    return (r - 1, 1)


def entry(r: int) -> Partition:
    require(type(r) is int and r >= 5, r)
    return (r + 1, r - 1, r - 2, 1)


def post_extremal_target(n: int, r: int) -> Partition:
    validate_scope(n, r)
    row = list(dtt.extremal_partition(n, r))
    row[n - 2] -= 1
    result = tuple(row)
    third._validate_fitted(n, result)
    require(sum(result) == n * n - dtt.triangular(r) - 1 and
            third._simple_defect(n, result) == r, (n, r, result))
    return result


def suffix_actions(n: int, r: int) -> tuple[int, ...]:
    validate_scope(n, r)
    length = dtt.triangular(r - 1) + 2
    return op.triangular_actions(r)[:length]


def prefix_action_blocks(n: int, r: int) -> tuple[tuple[str, tuple[int, ...]], ...]:
    """Closed blocks from F_r to E_{n,r}-e_{n-1}."""
    validate_scope(n, r)
    E = dtt.extremal_partition(n, r)
    F = entry(r)
    blocks: list[tuple[str, tuple[int, ...]]] = []

    def fill(name: str, row: int, count: int) -> None:
        require(type(count) is int and count > 0, (n, r, name, count))
        blocks.append((name, (row,) * count))

    fill("first_row", 1, E[0] - F[0])
    fill("second_row", 2, E[1] - F[1])
    fill("third_row_short_one", 3, E[2] - 1 - F[2])
    fill("fourth_row_short_one", 4, E[3] - 2)
    for k in range(5, r + 3):
        blocks.append((f"append_{k}", (k,)))
        blocks.append((f"correct_{k-2}", (k - 2,)))
        target = E[k - 1] - int(k <= r + 1)
        fill(f"fill_{k}", k, target - 1)
    for k in range(r + 3, n - 1):
        fill(f"full_tail_{k}", k, E[k - 1])
    fill("penultimate_gap", n - 1, E[n - 2] - 1)
    blocks.append(("append_last", (n,)))
    blocks.append(("late_correction", (r + 1,)))
    expected = n * n - dtt.triangular(r) - 1 - sum(F)
    require(sum(len(word) for _, word in blocks) == expected,
            (n, r, "prefix action count"))
    return tuple(blocks)


def prefix_actions(n: int, r: int) -> tuple[int, ...]:
    return tuple(a for _, word in prefix_action_blocks(n, r) for a in word)


@functools.lru_cache(maxsize=None)
def _two_part_prefix(n: int, r: int) -> tuple[Partition, ...]:
    validate_scope(n, r)
    member = entry(r)
    members = [member]
    for _, word in prefix_action_blocks(n, r):
        for action in word:
            member = third.apply_action(n, member, action)
            members.append(member)
    require(member == post_extremal_target(n, r), (n, r, member))
    require(len(members) == n * n - dtt.triangular(r) - 3 * r + 1 and
            all(third._simple_defect(n, p) == r for p in members),
            (n, r, "prefix length or defect"))
    return tuple(members)


def two_part_prefix(n: int, r: int) -> list[Partition]:
    return list(_two_part_prefix(n, r))


@functools.lru_cache(maxsize=None)
def _two_part_chain(n: int, r: int) -> tuple[Partition, ...]:
    members = list(_two_part_prefix(n, r))
    member = members[-1]
    for action in suffix_actions(n, r):
        member = third.apply_action(n, member, action)
        members.append(member)
    require(len(members) == n * n - 4 * r + 3 and
            sum(members[-1]) == n * n - r + 1, (n, r, "full chain"))
    return tuple(members)


def two_part_chain(n: int, r: int) -> list[Partition]:
    return list(_two_part_chain(n, r))


def _padded(n: int, p: Partition) -> tuple[int, ...]:
    return third._padded(n, p)


def deficiencies(n: int, p: Partition) -> tuple[int, ...]:
    delta = tuple(2 * n + 1 - 2 * i for i in range(1, n + 1))
    return tuple(a - b for a, b in zip(delta, _padded(n, p)))


def _by_size(path: tuple[Partition, ...] | list[Partition]) -> dict[int, Partition]:
    return {sum(p): p for p in path}


def block_certificate(n: int, r: int) -> dict:
    validate_scope(n, r)
    member = entry(r)
    records = []
    for name, word in prefix_action_blocks(n, r):
        start = member
        for action in word:
            member = third.apply_action(n, member, action)
        records.append({"name": name, "actions": list(word), "start": list(start),
                        "end": list(member), "start_size": sum(start),
                        "end_size": sum(member)})
    require(member == post_extremal_target(n, r), (n, r, "block terminal"))
    suffix = _two_part_chain(n, r)[len(_two_part_prefix(n, r)) - 1:]
    defects = [third._simple_defect(n, p) for p in suffix]
    require(defects == [r] + list(range(r - 1, -1, -1)) +
            [0] * (len(suffix) - r - 1), (n, r, defects))
    require(all(deficiencies(n, p)[-3:] == (0, 1, 0) for p in suffix),
            (n, r, "terminal tail signature"))
    return {"n": n, "r": r, "entry": list(entry(r)),
            "target": list(member), "blocks": records,
            "prefix_old_defect_constant": True,
            "suffix_old_defects": defects,
            "terminal_tail_signature": [0, 1, 0]}


@functools.lru_cache(maxsize=None)
def _old_family(n: int) -> tuple[tuple[str, tuple[Partition, ...]], ...]:
    """The complete family before Round 88, with stable semantic names."""
    require(type(n) is int and n >= 8, n)
    chains = tri.augmented_chains(n)
    result = [(f"round73_{i}", tuple(chain)) for i, chain in enumerate(chains)]
    for lab in third.LABELS:
        result.append((f"round76_{lab}", tuple(third.third_layer_chain(n, lab))))
    for r in range(4, n - 2):
        result.append((f"round77_{r}", tuple(op.one_part_chain(n, r))))
    if n == 8:
        completed = eight.stable_chains()
    elif n == 9:
        completed = nine.stable_chains()
    else:
        completed = fourth.stable_chains(n)
    for lab, chain in completed.items():
        result.append((f"fourth_{lab}", tuple(chain)))
    return tuple(result)


@functools.lru_cache(maxsize=None)
def _frozen_family(n: int) -> frozenset[Partition]:
    return frozenset(p for _, chain in _old_family(n) for p in chain)


@functools.lru_cache(maxsize=None)
def _old_tail_candidates(n: int) -> tuple[tuple[str, Partition], ...]:
    """Compute the old tail-signature census once per order, not once per layer."""
    return tuple((name, p) for name, chain in _old_family(n) for p in chain
                 if deficiencies(n, p)[-3:] == (0, 1, 0))


@functools.lru_cache(maxsize=None)
def _one_part_defect_census(n: int, s: int) -> dict[int, tuple[Partition, ...]]:
    result: dict[int, list[Partition]] = {}
    for p in op.one_part_chain(n, s):
        result.setdefault(third._simple_defect(n, p), []).append(p)
    return {d: tuple(rows) for d, rows in result.items()}


def _fourth_early_candidates(n: int, r: int) -> list[Partition]:
    result = []
    for name, chain in _old_family(n):
        if not name.startswith("fourth_"):
            continue
        for p in chain:
            if third._simple_defect(n, p) == r:
                result.append(p)
    return result


def prefix_old_avoidance_certificate(n: int, r: int, detailed: bool = False) -> dict:
    validate_scope(n, r)
    prefix = _two_part_prefix(n, r)
    by_size = _by_size(prefix)
    same = {}
    for name, chain in (("canonical", tri.canonical_chain(n, r)),
                        ("one_part", op.one_part_prefix(n, r))):
        old = _by_size(chain)
        common = sorted(set(by_size) & set(old))
        require(all(by_size[s] != old[s] for s in common), (n, r, name, "collision"))
        same[name] = {"common_sizes": len(common), "all_different": True}
    higher_hooks = []
    for d in range(r + 1, n):
        row = list(dtt.extremal_partition(n, d))
        row[0] += d - r
        old = tuple(row)
        member = by_size[sum(old)]
        require(third._simple_defect(n, old) == r and len(old) == n and
                len(member) < n, (n, r, d, "higher hook row count"))
        higher_hooks.append({"old_layer": d, "size": sum(old),
                             "new_row_count": len(member)})
    higher_one_part = []
    for s in range(r + 1, n - 2):
        candidates = list(_one_part_defect_census(n, s).get(r, ()))
        require(len(candidates) == 1, (n, r, s, candidates))
        member = by_size[sum(candidates[0])]
        require(len(candidates[0]) == n and len(member) < n,
                (n, r, s, "higher one-part row count"))
        higher_one_part.append({"old_layer": s, "size": sum(candidates[0]),
                                "new_row_count": len(member)})
    fourth_comparisons = 0
    if r <= 6:
        for old in _fourth_early_candidates(n, r):
            member = by_size.get(sum(old))
            if member is not None:
                require(len(member) == 4 and len(old) == 3,
                        (n, r, "fourth early row-count certificate"))
                fourth_comparisons += 1
    if detailed:
        require(not (set(prefix) & _frozen_family(n)), (n, r, "direct prefix collision"))
    return {"same_layer": same, "higher_hook_comparisons": higher_hooks,
            "higher_one_part_comparisons": higher_one_part,
            "higher_candidates_use_strict_row_count": True,
            "fourth_early_common_size_comparisons": fourth_comparisons,
            "fourth_layers_have_no_old_defect_at_least_seven": True,
            "complete_frozen_set_checked": detailed}


def suffix_old_avoidance_certificate(n: int, r: int, detailed: bool = False) -> dict:
    """Tail-signature screening plus closed one-part and low-hook identities."""
    validate_scope(n, r)
    prefix = _two_part_prefix(n, r)
    suffix = _two_part_chain(n, r)[len(prefix) - 1:]
    by_size = _by_size(suffix)
    tail_hits = 0
    comparisons = 0
    allowed_names = {f"round73_{n-1}", f"round77_{n-3}"}
    if n == 10:
        allowed_names.add("fourth_(2, 1, 1)")
    require({name for name, _ in _old_tail_candidates(n)} <= allowed_names,
            (n, "unexpected old tail-signature family"))
    for name, old in _old_tail_candidates(n):
        tail_hits += 1
        member = by_size.get(sum(old))
        if member is not None:
            if name == f"round77_{n-3}":
                require(deficiencies(n, old)[n - 4] == 1 and
                        deficiencies(n, member)[n - 4] == 0,
                        (n, r, "highest one-part row n-3 separation"))
            elif name == f"round73_{n-1}":
                require(sum(old) == n * n - 1, (n, r, "highest hook exception"))
            else:
                require(n == 10 and name == "fourth_(2, 1, 1)" and member != old,
                        (n, r, name, "order-ten fourth-layer exception"))
            comparisons += 1
    one_part_records = []
    for s in range(4, n - 2):
        if s < r:
            old_prefix = _by_size(op.one_part_prefix(n, s))
            size = n * n - dtt.triangular(r) - 1 + r - s
            new = by_size[size]
            old = old_prefix[size]
            expected = tuple(a - b for a, b in zip(_padded(n, new), _padded(n, old)))
            difference = [0] * n
            difference[r] = 1
            difference[n - 2] = -1
            require(list(expected) == difference, (n, r, s, "low one-part identity"))
            one_part_records.append({"old_layer": s, "kind": "lower_prefix",
                                     "difference": f"e_{r+1}-e_{n-1}"})
        elif s == r:
            require(post_extremal_target(n, r) != op.post_extremal_target(n, r),
                    (n, r, "same one-part target"))
            one_part_records.append({"old_layer": s, "kind": "same_layer_gap"})
        else:
            one_part_records.append({"old_layer": s, "kind": "size_or_row_s_separation"})
        # Every old one-part vertex is already in the common tail census above;
        # the three records distinguish the analytic reasons for separation.
    if detailed:
        require(not (set(suffix) & _frozen_family(n)), (n, r, "direct suffix collision"))
    return {"tail_signature": [0, 1, 0], "old_tail_hit_vertices": tail_hits,
            "common_size_tail_comparisons": comparisons,
            "one_part_records": one_part_records,
            "highest_hook_tail_hit_is_at_size_N_minus_1": True,
            "complete_frozen_set_checked": detailed}


def new_pair_certificate(n: int, r: int, s: int, detailed: bool = False) -> dict:
    validate_scope(n, r)
    validate_scope(n, s)
    require(r < s, (n, r, s))
    left, right = _two_part_chain(n, r), _two_part_chain(n, s)
    lp = len(_two_part_prefix(n, r))
    rp = len(_two_part_prefix(n, s))
    require(r + 1 not in suffix_actions(n, r) and r not in suffix_actions(n, r),
            (n, r, "last rows are unused by the truncated triangular word"))
    # Prefix/prefix is separated by old defects r and s.  Prefix_s/suffix_r is
    # separated by defect s>r.  The sole possible cross comparison is the unique
    # suffix_s vertex of old defect r.  It has n rows, while the same-size
    # prefix_r vertex occurs strictly before append_last and has fewer rows.
    size = n * n - dtt.triangular(s) - 1 + s - r
    prefix_member = _by_size(left[:lp])[size]
    suffix_member = _by_size(right[rp - 1:])[size]
    require(third._simple_defect(n, suffix_member) == r and
            len(suffix_member) == n and len(prefix_member) < n and
            size < sum(left[lp - 2]), (n, r, s, "cross row-count separation"))
    if detailed:
        require(not (set(left) & set(right)), (n, r, s, "direct new collision"))
    return {"layers": [r, s], "cross_size": size,
            "prefix_row_count": len(prefix_member), "suffix_row_count": len(suffix_member),
            "prefix_separation": "distinct constant old defects",
            "cross_separation": "strict row count at the unique common-old-defect size",
            "suffix_separation": "row r is not completed before row r+1 in the triangular word",
            "complete_pair_checked": detailed}


def _chain_certificate(n: int, r: int, detailed: bool) -> dict:
    members = _two_part_chain(n, r)
    old_defects = [third._simple_defect(n, p) for p in members]
    modified = [p for p, defect in zip(members, old_defects) if defect != r]
    expected = dtt.triangular(r - 1) + 2
    require(len(modified) == expected, (n, r, len(modified)))
    formal = sp.stable_string_parameters(n, label(r))
    N = n * n
    terms = [[N - sum(p), sum(p) - 2 * r] for p in members]
    require((sum(members[0]), sum(members[-1]), len(members)) ==
            (formal["entry_size"], formal["end_size"], formal["L"]),
            (n, r, "formal endpoints"))
    require(terms == [[N - formal["entry_size"] - k,
                       formal["entry_size"] - 2 * r + k]
                      for k in range(len(members))], (n, r, "formal terms"))
    if detailed:
        words = [gsp.path_from_partition(n, p) for p in members]
        for parent, child, pw, cw in zip(members, members[1:], words, words[1:]):
            require(pw in research.local_covers(cw), (n, r, "actual path cover"))
            require(research.area(pw) == N - sum(parent), (n, r, "actual area"))
    return {"r": r, "label": list(label(r)), "length": len(members),
            "entry": list(members[0]), "target": list(post_extremal_target(n, r)),
            "end": list(members[-1]), "vertices": [list(p) for p in members],
            "old_defects": old_defects,
            "modification_count": len(modified),
            "modified_vertices": [list(p) for p in modified],
            "formal_parameters": formal, "terms": terms,
            "single_label_frozen_lower_bound": expected,
            "single_label_minimum_attained": True,
            "actual_paths_checked": detailed,
            "blocks": block_certificate(n, r),
            "prefix_old_avoidance": prefix_old_avoidance_certificate(n, r, detailed),
            "suffix_old_avoidance": suffix_old_avoidance_certificate(n, r, detailed)}


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 10 <= n <= 16, n)
    layers = list(range(5, n - 4))
    rows = [_chain_certificate(n, r, True) for r in layers]
    occupied = set()
    for r in layers:
        current = set(_two_part_chain(n, r))
        require(not (current & occupied), (n, r, "new family collision"))
        require(not (current & _frozen_family(n)), (n, r, "old family collision"))
        occupied.update(current)
    pairs = [new_pair_certificate(n, r, s, True)
             for i, r in enumerate(layers) for s in layers[i + 1:]]
    return {"n": n, "layers": layers, "chains": {str(r): row for r, row in zip(layers, rows)},
            "new_chain_count": len(layers), "total_vertices": sum(row["length"] for row in rows),
            "total_modifications": sum(row["modification_count"] for row in rows),
            "pair_certificates": pairs, "complete_old_family_vertex_count": len(_frozen_family(n)),
            "all_actual_paths_and_direct_avoidance_checked": True}


def formula_order_certificate(n: int) -> dict:
    require(type(n) is int and 10 <= n <= 60, n)
    layers = list(range(5, n - 4))
    rows = [_chain_certificate(n, r, False) for r in layers]
    pairs = [new_pair_certificate(n, r, s, False)
             for i, r in enumerate(layers) for s in layers[i + 1:]]
    expected_vertices = (n - 9) * (n * n - 2 * n + 3)
    require(sum(row["length"] for row in rows) == expected_vertices,
            (n, "new vertex formula"))
    return {"n": n, "layers": layers, "new_chain_count": len(layers),
            "lengths": {str(r): row["length"] for r, row in zip(layers, rows)},
            "modifications": {str(r): row["modification_count"] for r, row in zip(layers, rows)},
            "total_vertices": expected_vertices,
            "total_modifications": sum(row["modification_count"] for row in rows),
            "pair_certificate_count": len(pairs),
            "prefix_old_avoidance_replayed": True, "suffix_old_avoidance_replayed": True,
            "direct_complete_set_intersections_used": False}


LOW_WORDS = {
    8: (1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4,
        5, 3, 5, 5, 5, 5, 6, 4, 6, 6, 6, 7, 5, 7, 7, 1, 2,
        1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4),
    9: (1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3,
        4, 4, 4, 4, 4, 4, 4, 5, 3, 5, 5, 5, 5, 5, 5, 6, 4, 6,
        6, 6, 6, 6, 7, 5, 7, 7, 7, 7, 8, 8, 8, 1, 2, 1, 1,
        1, 1, 2, 2, 2, 3, 3, 3, 4),
}


def low_order_chain(n: int) -> tuple[Partition, ...]:
    require(n in LOW_WORDS, n)
    member = (6, 4, 3, 1)
    members = [member]
    for action in LOW_WORDS[n]:
        member = third.apply_action(n, member, action)
        members.append(member)
    formal = sp.stable_string_parameters(n, (4, 1))
    require((sum(members[0]), sum(members[-1]), len(members)) ==
            (formal["entry_size"], formal["end_size"], formal["L"]), (n, "low endpoints"))
    require(sum(third._simple_defect(n, p) != 5 for p in members) == 13,
            (n, "low modification count"))
    require(not (set(members) & _frozen_family(n)), (n, "low frozen collision"))
    return tuple(members)


def low_order_optimality_certificate(n: int) -> dict:
    """Complete forward/reverse enumeration for one (4,1) chain at n=8,9."""
    require(n in LOW_WORDS, n)
    start, end, frozen = 14, n * n - 4, _frozen_family(n)
    fitted = gsp.fitted_strict_partitions(n)
    layers = {start: {p for p in fitted if sum(p) == start and p not in frozen}}
    adjacency = {}
    for size in range(start, end):
        following = set()
        for p in layers[size]:
            children = []
            for action in range(1, len(p) + 2):
                try:
                    child = third.apply_action(n, p, action)
                except VerificationError:
                    continue
                if child not in frozen:
                    children.append(child)
                    following.add(child)
            adjacency[p] = tuple(children)
        layers[size + 1] = following
    remaining = {p: 0 for p in layers[end]}
    for size in range(end - 1, start - 1, -1):
        for p in layers[size]:
            values = [int(third._simple_defect(n, child) != 5) + remaining[child]
                      for child in adjacency.get(p, ()) if child in remaining]
            if values:
                remaining[p] = min(values)
    entries = []
    for p in sorted(layers[start]):
        if p in remaining:
            cost = int(third._simple_defect(n, p) != 5) + remaining[p]
            entries.append({"entry": list(p), "minimum_cost": cost})
    require(entries and min(row["minimum_cost"] for row in entries) == 13,
            (n, "complete minimum"))
    return {"n": n, "label": [4, 1], "entry_size": start, "end_size": end,
            "complete_frozen_vertex_count": len(frozen),
            "reachable_layer_counts": {str(s): len(layers[s]) for s in sorted(layers)},
            "reachable_terminal_count": len(layers[end]), "entries": entries,
            "single_label_exact_minimum": 13,
            "explicit_chain": [list(p) for p in low_order_chain(n)],
            "explicit_actions": list(LOW_WORDS[n]),
            "all_costs_below_13_excluded": True,
            "joint_fifth_layer_minimum_claimed": False,
            "finite_complete_search_no_timeout_or_solver": True}


def coverage_certificate(n: int) -> dict:
    require(type(n) is int and n >= 8, n)
    N = n * n
    if n == 8:
        old_chains, old_covered, new_chains, new_vertices = 24, 1190, 1, N - 17
    elif n == 9:
        old_chains, old_covered, new_chains, new_vertices = 27, 1410, 1, N - 17
    else:
        old_chains, old_covered = 2 * n + 9, 2 * n**3 - 11 * n + 51
        new_chains = n - 9
        new_vertices = (n - 9) * (n * n - 2 * n + 3)
    total_chains = old_chains + new_chains
    total_covered = old_covered + new_vertices
    if n >= 10:
        require(total_chains == 3 * n and
                total_covered == 3 * n**3 - 11 * n**2 + 10 * n + 24,
                (n, "current formulas"))
    return {"n": n, "old_formal_chain_count": old_chains,
            "new_formal_chain_count": new_chains,
            "current_formal_chain_count": total_chains,
            "old_covered_vertex_count": old_covered,
            "new_covered_vertex_count": new_vertices,
            "current_covered_vertex_count": total_covered,
            "pairwise_disjointness_used_in_sum": True}


def build_analysis(max_n: int = 13, formula_max_n: int = 40) -> dict:
    require(type(max_n) is int and 10 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 60,
            formula_max_n)
    detailed = [detailed_order_certificate(n) for n in range(10, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(10, formula_max_n + 1)]
    low = [low_order_optimality_certificate(n) for n in (8, 9)]
    coverage = [coverage_certificate(n) for n in range(8, formula_max_n + 1)]
    return {
        "metadata": {
            "witness_kind": "two-part-stable-transport-round88-v1",
            "round": 88, "date": "2026-12-02",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/近钩两部分稳定链运输.md",
            "general_two_part_chains_constructed": True,
            "whole_fifth_layer_constructed": False,
            "joint_fifth_layer_sharpness_proved": False,
            "general_B_r_plus_proved_sharp": False,
            "all_stable_layers_constructed": False,
            "C002_proved": False, "C002_disproved": False,
            "natural_area_partner_found": False,
            "complete_target_string_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "detailed_orders": [10, max_n], "formula_orders": [10, formula_max_n],
            "complete_low_order_enumeration": [8, 9],
            "construction": "closed row actions; low orders use explicit complete-DP witnesses",
            "reads_saved_target": False, "calls_solver": False,
        },
        "definitions": {
            "label": "(r-1,1), r>=5, n>=r+5",
            "entry": "(r+1,r-1,r-2,1)",
            "target": "E_{n,r}-e_{n-1}",
            "suffix": "first T_(r-1)+2 triangular boundary actions",
            "formal_string": "(qt)^(r-1)[n^2-4r+3]_(q,t)",
            "modifications": "T_(r-1)+2",
            "current_chains": "25,28,3n for n=8,9,n>=10",
            "current_coverage_n_at_least_10": "3n^3-11n^2+10n+24",
        },
        "low_orders": low, "detailed_orders": detailed,
        "formula_orders": formulas, "coverage": coverage,
        "summary": {
            "detailed_order_count": len(detailed), "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n, "maximum_formula_order": formula_max_n,
            "general_chain_count_at_maximum_formula_order": formulas[-1]["new_chain_count"],
            "general_formula_vertex_count_at_maximum_formula_order": formulas[-1]["total_vertices"],
            "low_order_single_label_minima": {"8": 13, "9": 13},
            "general_single_label_modifications": "T_(r-1)+2",
            "current_formal_chain_counts": {"8": 25, "9": 28, "n>=10": "3n"},
            "current_covered_vertices": {"8": 1237, "9": 1474,
                                         "n>=10": "3n^3-11n^2+10n+24"},
            "whole_fifth_layer_or_joint_sharpness_claimed": False,
            "original_problem_solved": False,
        },
    }


def _packed(value: object) -> str:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("detailed_orders", [None, None])[1]
    formula_maximum = generation.get("formula_orders", [None, None])[1]
    rebuilt = build_analysis(maximum, formula_maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=13)
    parser.add_argument("--formula-max-n", type=int, default=40)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify is not None:
        require(args.output is None, "choose --verify or --output, not both")
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    result = build_analysis(args.max_n, args.formula_max_n)
    packed = _packed(result)
    if args.output is not None:
        if args.output.exists() and not args.force:
            raise VerificationError("refusing to overwrite an existing output without --force")
        args.output.write_text(packed, encoding="utf-8")
    print(json.dumps({"sha256": hashlib.sha256(packed.encode()).hexdigest(),
                      "bytes": len(packed.encode()), "summary": result["summary"]},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
