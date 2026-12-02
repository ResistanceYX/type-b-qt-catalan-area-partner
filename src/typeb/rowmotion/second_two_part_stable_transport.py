#!/usr/bin/env python3
"""Round 89: second-part-two stable chains and complete low-order minima.

For r>=5 and n>=r+6, closed row actions construct the (r-2,2) chain from
F'_r=(r+1,r-1,r-3,1) to size n^2-r+2.  A three-action paid transposition and a
double-backfill prefix end at E_{n,r}-e_{r+4}; the suffix is the first
T_{r-1}+3 triangular boundary actions.  Each chain has T_{r-1}+6 modifications,
which is three above the single-label frozen lower bound, and realizes
(qt)^(r-2)[n^2-4r+5].  The new chains are pairwise disjoint and avoid the
complete Round-73--88 frozen family.  General single-label sharpness is not
claimed.

Complete layered enumeration at orders 8,9,10,11 proves that the fifth-layer
(3,2) single-label minima are 18,17,17,16, respectively.  Attaining chains are
generated directly from the reverse cost recursion, never hand-transcribed.
No saved target or solver is read or called.  No joint fifth-layer minimum,
general B_r^+ sharpness, natural partner, or original-problem solution is
claimed.
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import fourth_layer_stable_completion as fourth
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri
from typeb.rowmotion import two_part_stable_transport as tp

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
VerificationError = dpr.VerificationError
require = dpr.require
LOW_MINIMA = {8: 18, 9: 17, 10: 17, 11: 16}


def validate_scope(n: int, r: int) -> None:
    sp.validate_order(n)
    require(type(r) is int and r >= 5 and n >= r + 6, (n, r))


def label(r: int) -> Partition:
    require(type(r) is int and r >= 5, r)
    return (r - 2, 2)


def entry(r: int) -> Partition:
    require(type(r) is int and r >= 5, r)
    return (r + 1, r - 1, r - 3, 1)


def post_extremal_target(n: int, r: int) -> Partition:
    validate_scope(n, r)
    row = list(dtt.extremal_partition(n, r))
    row[r + 3] -= 1
    result = tuple(row)
    third._validate_fitted(n, result)
    require(sum(result) == n * n - dtt.triangular(r) - 1 and
            third._simple_defect(n, result) == r, (n, r, result))
    return result


def suffix_actions(n: int, r: int) -> tuple[int, ...]:
    validate_scope(n, r)
    return op.triangular_actions(r)[:dtt.triangular(r - 1) + 3]


def prefix_action_blocks(n: int, r: int) -> tuple[tuple[str, tuple[int, ...]], ...]:
    """Closed blocks from F'_r to E_{n,r}-e_{r+4}."""
    validate_scope(n, r)
    E = dtt.extremal_partition(n, r)
    F = entry(r)
    X = 2 * n - r - 1
    blocks: list[tuple[str, tuple[int, ...]]] = []

    def fill(name: str, row: int, count: int) -> None:
        require(type(count) is int and count > 0, (n, r, name, count))
        blocks.append((name, (row,) * count))

    fill("first_row_short_one", 1, X - 1 - F[0])
    blocks.append(("paid_transposition", (2, 3, 4, 1)))
    fill("second_row", 2, E[1] - r)
    fill("third_row_short_two", 3, E[2] - 2 - (r - 2))
    fill("fourth_row_short_two", 4, E[3] - 2 - 2)
    for k in range(5, r + 4):
        blocks.append((f"append_{k}", (k,)))
        blocks.append((f"double_backfill_{k-2}", (k - 2, k - 2)))
        target = E[k - 1] - (2 if k <= r + 1 else 1 if k == r + 2 else 0)
        fill(f"fill_{k}", k, target - 1)
    for k in range(r + 4, n):
        blocks.append((f"append_{k}", (k,)))
        if k == r + 5:
            blocks.append(("single_backfill_r_plus_2", (r + 2,)))
        target = E[k - 1] - int(k == r + 4)
        fill(f"fill_{k}", k, target - 1)
    blocks.append(("append_last", (n,)))
    expected = n * n - dtt.triangular(r) - 1 - sum(F)
    require(sum(len(word) for _, word in blocks) == expected,
            (n, r, "prefix action count"))
    return tuple(blocks)


def prefix_actions(n: int, r: int) -> tuple[int, ...]:
    return tuple(a for _, word in prefix_action_blocks(n, r) for a in word)


@functools.lru_cache(maxsize=96)
def _second_two_part_prefix(n: int, r: int) -> tuple[Partition, ...]:
    validate_scope(n, r)
    member = entry(r)
    members = [member]
    for _, word in prefix_action_blocks(n, r):
        for action in word:
            member = third.apply_action(n, member, action)
            members.append(member)
    require(member == post_extremal_target(n, r), (n, r, member))
    defects = [third._simple_defect(n, p) for p in members]
    require(len(members) == n * n - dtt.triangular(r) - 3 * r + 2 and
            defects.count(r + 1) == 3 and
            all(d == r for d in defects if d != r + 1),
            (n, r, "prefix length or defects"))
    return tuple(members)


def second_two_part_prefix(n: int, r: int) -> list[Partition]:
    return list(_second_two_part_prefix(n, r))


@functools.lru_cache(maxsize=96)
def _second_two_part_chain(n: int, r: int) -> tuple[Partition, ...]:
    members = list(_second_two_part_prefix(n, r))
    member = members[-1]
    for action in suffix_actions(n, r):
        member = third.apply_action(n, member, action)
        members.append(member)
    require(len(members) == n * n - 4 * r + 5 and
            sum(members[-1]) == n * n - r + 2, (n, r, "full chain"))
    return tuple(members)


def second_two_part_chain(n: int, r: int) -> list[Partition]:
    return list(_second_two_part_chain(n, r))


def _padded(n: int, p: Partition) -> tuple[int, ...]:
    return third._padded(n, p)


def deficiencies(n: int, p: Partition) -> tuple[int, ...]:
    return tp.deficiencies(n, p)


def _by_size(path: tuple[Partition, ...] | list[Partition]) -> dict[int, Partition]:
    result = {sum(p): p for p in path}
    require(len(result) == len(path), "sizes within a chain must be unique")
    return result


def _difference(n: int, left: Partition, right: Partition) -> tuple[int, ...]:
    return tuple(a - b for a, b in zip(_padded(n, left), _padded(n, right)))


def _has_suffix_signature(n: int, r: int, p: Partition) -> bool:
    c = deficiencies(n, p)
    return c[r + 2] == 0 and c[r + 3] == 1 and not any(c[r + 4:])


@functools.lru_cache(maxsize=None)
def _old_family(n: int) -> tuple[tuple[str, tuple[Partition, ...]], ...]:
    """Complete frozen family through Round 88, with stable semantic names."""
    require(type(n) is int and n >= 8, n)
    result = list(tp._old_family(n))
    for r in range(5, n - 4):
        result.append((f"round88_{r}", tuple(tp.two_part_chain(n, r))))
    if n in (8, 9):
        result.append(("round88_low_(4,1)", tuple(tp.low_order_chain(n))))
    return tuple(result)


@functools.lru_cache(maxsize=None)
def _frozen_family(n: int) -> frozenset[Partition]:
    return frozenset(p for _, chain in _old_family(n) for p in chain)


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
    prefix = _second_two_part_prefix(n, r)
    charged = [p for p in prefix if third._simple_defect(n, p) == r + 1]
    require([sum(p) for p in charged] == [2 * n + r - 4, 2 * n + r - 3,
                                          2 * n + r - 2], (n, r, charged))
    suffix = _second_two_part_chain(n, r)[len(prefix) - 1:]
    defects = [third._simple_defect(n, p) for p in suffix]
    require(defects == [r] + list(range(r - 1, -1, -1)) +
            [0] * (len(suffix) - r - 1), (n, r, defects))
    require(all(_has_suffix_signature(n, r, p) for p in suffix),
            (n, r, "suffix signature"))
    return {"n": n, "r": r, "entry": list(entry(r)),
            "target": list(member), "blocks": records,
            "charged_prefix_vertices": [list(p) for p in charged],
            "prefix_other_vertices_old_defect_r": True,
            "suffix_old_defects": defects,
            "terminal_signature": f"c_(r+3)=0,c_(r+4)=1,c_j=0 for j>r+4"}


def prefix_old_avoidance_certificate(n: int, r: int, detailed: bool = False) -> dict:
    """Closed same-size comparisons for the normal and charged prefix pieces."""
    validate_scope(n, r)
    prefix = _second_two_part_prefix(n, r)
    by_size = _by_size(prefix)
    same = {}
    for name, chain in (("canonical", tri.canonical_chain(n, r)),
                        ("one_part", op.one_part_chain(n, r)),
                        ("round88", tp.two_part_chain(n, r))):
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
        # Replay locally instead of retaining a permanent census for every (n,s).
        candidates = [p for p in op.one_part_chain(n, s)
                      if third._simple_defect(n, p) == r]
        require(len(candidates) == 1, (n, r, s, candidates))
        member = by_size[sum(candidates[0])]
        require(len(candidates[0]) == n and len(member) < n,
                (n, r, s, "higher one-part row count"))
        higher_one_part.append({"old_layer": s, "size": sum(candidates[0]),
                                "new_row_count": len(member)})

    higher_round88 = []
    for s in range(r + 1, n - 4):
        old_chain = tp.two_part_chain(n, s)
        old_suffix = old_chain[len(tp.two_part_prefix(n, s)) - 1:]
        for old in old_suffix:
            if third._simple_defect(n, old) not in (r, r + 1):
                continue
            member = by_size[sum(old)]
            require(len(old) == n and len(member) < n,
                    (n, r, s, "higher Round-88 row count"))
            higher_round88.append({"old_layer": s,
                                   "old_defect": third._simple_defect(n, old),
                                   "size": sum(old), "new_row_count": len(member)})

    fourth_comparisons = 0
    if r <= 6:
        for old in tp._fourth_early_candidates(n, r):
            member = by_size.get(sum(old))
            if member is not None:
                require(len(member) == 4 and len(old) == 3,
                        (n, r, "fourth early row-count certificate"))
                fourth_comparisons += 1

    charged = [p for p in prefix if third._simple_defect(n, p) == r + 1]
    extra_records = []
    for name, chain in (("round73", tri.canonical_chain(n, r + 1)),
                        ("round77", op.one_part_chain(n, r + 1)),
                        ("round88", tp.two_part_chain(n, r + 1))):
        old = _by_size(chain)
        for member in charged:
            other = old[sum(member)]
            if name in ("round73", "round77"):
                require(len(member) == 4 and len(other) < 4,
                        (n, r, name, "charged prefix row count"))
                reason = "new has four rows; old candidate has fewer"
            else:
                require(member[2] < r - 1 and other[2] == r - 1,
                        (n, r, name, "charged prefix third row"))
                reason = "third rows differ"
            extra_records.append({"family": name, "size": sum(member), "reason": reason})
    if r == 5:
        old = _by_size(fourth.stable_chains(n)[(3, 1)])
        other = old[sum(charged[0])]
        require(len(charged[0]) == 4 and len(other) == 3,
                (n, r, "fourth charged-prefix exception"))
        extra_records.append({"family": "fourth_(3,1)", "size": sum(charged[0]),
                              "reason": "new has four rows; old candidate has three"})
    if detailed:
        require(not (set(prefix) & _frozen_family(n)), (n, r, "direct prefix collision"))
    return {"same_layer": same, "higher_hook_comparisons": higher_hooks,
            "higher_one_part_comparisons": higher_one_part,
            "higher_round88_comparisons": higher_round88,
            "higher_candidates_use_strict_row_count": True,
            "fourth_early_common_size_comparisons": fourth_comparisons,
            "charged_prefix_comparisons": extra_records,
            "charged_prefix_candidate_classification_closed": True,
            "complete_frozen_set_checked": detailed}


def suffix_old_avoidance_certificate(n: int, r: int, detailed: bool = False) -> dict:
    """Tail-signature classification followed by exact same-size identities."""
    validate_scope(n, r)
    prefix = _second_two_part_prefix(n, r)
    suffix = _second_two_part_chain(n, r)[len(prefix) - 1:]
    by_size = _by_size(suffix)
    require(all(_has_suffix_signature(n, r, p) for p in suffix), (n, r, "signature"))

    one_part_records = []
    for old in op.one_part_chain(n, r + 2):
        member = by_size.get(sum(old))
        if member is not None and _has_suffix_signature(n, r, old):
            difference = _difference(n, member, old)
            require(difference[r + 1] == 1,
                    (n, r, "one-part suffix row r+2 separation"))
            one_part_records.append({"size": sum(old),
                                     "new_minus_old_at_row_r_plus_2": 1})
    require(one_part_records, (n, r, "expected one-part comparisons"))

    # The only canonical-hook vertex with the signature is the terminal of
    # layer r+4, at size N-1, strictly beyond every new suffix size.
    hook = tri.canonical_chain(n, r + 4)[-1]
    require(sum(hook) == n * n - 1 and _has_suffix_signature(n, r, hook) and
            sum(suffix[-1]) == n * n - r + 2 < sum(hook),
            (n, r, "canonical terminal size exclusion"))

    fourth_records = []
    if r == 5:
        for old in fourth.stable_chains(n)[(2, 1, 1)]:
            member = by_size.get(sum(old))
            if member is None or not _has_suffix_signature(n, r, old):
                continue
            difference = _difference(n, member, old)
            require(difference[3] == -1 or
                    (sum(old) == n * n - 3 and difference[4] == -1),
                    (n, r, "fourth Z separation", member, old, difference))
            fourth_records.append({"size": sum(old),
                                   "new_minus_old_rows_four_and_five":
                                       [difference[3], difference[4]]})
        require(fourth_records, (n, r, "expected fourth-layer comparisons"))
    if detailed:
        require(not (set(suffix) & _frozen_family(n)), (n, r, "direct suffix collision"))
    return {"terminal_signature": f"c_(r+3)=0,c_(r+4)=1,c_j=0 for j>r+4",
            "one_part_layer": r + 2, "one_part_common_size_comparisons": one_part_records,
            "canonical_hook_exception": {"layer": r + 4, "size": n * n - 1,
                                          "outside_new_size_range": True},
            "fourth_Z_comparisons": fourth_records,
            "other_families_excluded_by_closed_tail_classification": True,
            "complete_frozen_set_checked": detailed}


def new_pair_certificate(n: int, r: int, s: int, detailed: bool = False) -> dict:
    validate_scope(n, r)
    validate_scope(n, s)
    require(r < s, (n, r, s))
    left, right = _second_two_part_chain(n, r), _second_two_part_chain(n, s)
    left_prefix = _second_two_part_prefix(n, r)
    right_prefix = _second_two_part_prefix(n, s)
    left_suffix = left[len(left_prefix) - 1:]
    right_suffix = right[len(right_prefix) - 1:]

    adjacent = None
    if s == r + 1:
        charged = [p for p in left_prefix if third._simple_defect(n, p) == r + 1]
        other = _by_size(right_prefix)[sum(charged[0])]
        require(third._simple_defect(n, other) == s and
                charged[0][0] != other[0] and charged[0][2] != other[2],
                (n, r, s, "adjacent charged-prefix separation"))
        adjacent = {"size": sum(charged[0]),
                    "different_rows_one_based": [1, 3]}

    cross = []
    for d in (r, r + 1):
        size = n * n - dtt.triangular(s) - 1 + s - d
        member = _by_size(left_prefix)[size]
        old = _by_size(right_suffix)[size]
        gap = sum(left_prefix[-1]) - size
        expected = sum(j - 1 for j in range(r + 1, s + 1)) + d - r
        require(third._simple_defect(n, old) == d and len(old) == n and
                len(member) < n and gap == expected >= 4,
                (n, r, s, d, "cross row-count separation"))
        cross.append({"old_defect": d, "size": size, "terminal_size_gap": gap,
                      "prefix_row_count": len(member), "suffix_row_count": n})
    if detailed:
        require(not (set(left) & set(right)), (n, r, s, "direct new collision"))
    return {"layers": [r, s], "adjacent_charged_prefix": adjacent,
            "cross_certificates": cross,
            "normal_prefixes_separated_by_old_defect": True,
            "prefix_s_suffix_r_separated_by_old_defect": True,
            "suffix_separation": "row r completion would force a different row r+1 deficiency",
            "complete_pair_checked": detailed}


def _chain_certificate(n: int, r: int, detailed: bool) -> dict:
    members = _second_two_part_chain(n, r)
    old_defects = [third._simple_defect(n, p) for p in members]
    modified = [p for p, defect in zip(members, old_defects) if defect != r]
    expected = dtt.triangular(r - 1) + 6
    lower = dtt.triangular(r - 1) + 3
    require(len(modified) == expected, (n, r, len(modified), expected))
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
            "single_label_frozen_lower_bound": lower,
            "gap_above_lower_bound": 3,
            "attains_lower_bound": False,
            "general_single_label_exact_minimum_claimed": False,
            "actual_paths_checked": detailed,
            "blocks": block_certificate(n, r),
            "prefix_old_avoidance": prefix_old_avoidance_certificate(n, r, detailed),
            "suffix_old_avoidance": suffix_old_avoidance_certificate(n, r, detailed)}


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 11 <= n <= 16, n)
    layers = list(range(5, n - 5))
    rows = [_chain_certificate(n, r, True) for r in layers]
    occupied = set()
    for r in layers:
        current = set(_second_two_part_chain(n, r))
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


def _release_old_order_caches() -> None:
    """Bound memory during long formula replay; no mathematical data is discarded."""
    cached = (
        tri._canonical_interior, tri._canonical_boundary, tri._canonical_chains,
        tp._two_part_prefix, tp._two_part_chain, tp._old_family,
        tp._frozen_family, tp._old_tail_candidates, tp._one_part_defect_census,
        fourth._redirected_z_suffix_path, fourth._complete_prefixes,
        fourth._charged_suffixes, fourth._stable_chains,
        fourth._principal_zero_near_top, fourth._one_part_suffix,
        fourth._alternate_two_near_top, fourth._canonical_near_top,
        fourth._near_top_frozen_census,
    )
    for function in cached:
        function.cache_clear()


def formula_order_certificate(n: int) -> dict:
    require(type(n) is int and 11 <= n <= 40, n)
    layers = list(range(5, n - 5))
    rows = [_chain_certificate(n, r, False) for r in layers]
    pairs = [new_pair_certificate(n, r, s, False)
             for i, r in enumerate(layers) for s in layers[i + 1:]]
    expected_vertices = (n - 10) * (n * n - 2 * n + 7)
    require(sum(row["length"] for row in rows) == expected_vertices,
            (n, "new vertex formula"))
    result = {"n": n, "layers": layers, "new_chain_count": len(layers),
              "lengths": {str(r): row["length"] for r, row in zip(layers, rows)},
              "modifications": {str(r): row["modification_count"] for r, row in zip(layers, rows)},
              "total_vertices": expected_vertices,
              "total_modifications": sum(row["modification_count"] for row in rows),
              "pair_certificate_count": len(pairs),
              "closed_old_avoidance_replayed": True,
              "direct_complete_set_intersections_used": False}
    _release_old_order_caches()
    return result


@functools.lru_cache(maxsize=None)
def _low_order_dp(n: int) -> dict:
    """Complete forward layers, reverse costs, and deterministic attaining path."""
    require(n in LOW_MINIMA, n)
    start, end, frozen = 13, n * n - 3, _frozen_family(n)
    fitted = gsp.fitted_strict_partitions(n)
    layers = {start: {p for p in fitted if sum(p) == start and p not in frozen}}
    adjacency: dict[Partition, tuple[tuple[int, Partition], ...]] = {}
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
                    children.append((action, child))
                    following.add(child)
            adjacency[p] = tuple(children)
        layers[size + 1] = following
    remaining = {p: 0 for p in layers[end]}
    for size in range(end - 1, start - 1, -1):
        for p in layers[size]:
            values = [int(third._simple_defect(n, child) != 5) + remaining[child]
                      for _, child in adjacency.get(p, ()) if child in remaining]
            if values:
                remaining[p] = min(values)
    entries = []
    for p in sorted(layers[start]):
        if p in remaining:
            cost = int(third._simple_defect(n, p) != 5) + remaining[p]
            entries.append({"entry": list(p), "minimum_cost": cost})
    require(entries and min(row["minimum_cost"] for row in entries) == LOW_MINIMA[n],
            (n, "complete minimum"))
    member = (6, 4, 2, 1)
    require(member in remaining and remaining[member] == LOW_MINIMA[n],
            (n, "designated attaining entry"))
    path = [member]
    actions = []
    while sum(member) < end:
        values = [(int(third._simple_defect(n, child) != 5) + remaining[child],
                   action, child)
                  for action, child in adjacency[member] if child in remaining]
        value, action, child = min(values, key=lambda row: (row[0], row[1], row[2]))
        require(value == remaining[member], (n, member, "optimal successor"))
        actions.append(action)
        path.append(child)
        member = child
    require(len(path) == n * n - 15 and
            sum(third._simple_defect(n, p) != 5 for p in path) == LOW_MINIMA[n] and
            not (set(path) & frozen), (n, "attaining chain"))
    return {"n": n, "label": [3, 2], "entry_size": start, "end_size": end,
            "complete_frozen_vertex_count": len(frozen),
            "reachable_layer_counts": {str(s): len(layers[s]) for s in sorted(layers)},
            "reachable_terminal_count": len(layers[end]),
            "finite_remaining_state_count": len(remaining), "entries": entries,
            "single_label_exact_minimum": LOW_MINIMA[n],
            "explicit_chain": [list(p) for p in path],
            "explicit_actions": actions,
            "all_costs_below_the_minimum_excluded": True,
            "joint_fifth_layer_minimum_claimed": False,
            "finite_complete_search_no_timeout_or_solver": True}


def low_order_chain(n: int) -> tuple[Partition, ...]:
    """Return the DP-generated chain; no hand-copied action constant is stored."""
    return tuple(tuple(p) for p in _low_order_dp(n)["explicit_chain"])


def low_order_optimality_certificate(n: int) -> dict:
    return _low_order_dp(n)


def coverage_certificate(n: int) -> dict:
    require(type(n) is int and 8 <= n <= 40, n)
    old = tp.coverage_certificate(n)
    if n in (8, 9, 10):
        new_chains = 1
        new_vertices = n * n - 15
    else:
        new_chains = n - 10
        new_vertices = (n - 10) * (n * n - 2 * n + 7)
    total_chains = old["current_formal_chain_count"] + new_chains
    total_covered = old["current_covered_vertex_count"] + new_vertices
    if n >= 11:
        require(total_chains == 4 * n - 10 and
                total_covered == 4 * n**3 - 23 * n**2 + 37 * n - 46,
                (n, "current formulas"))
    return {"n": n, "previous_formal_chain_count": old["current_formal_chain_count"],
            "new_formal_chain_count": new_chains,
            "current_formal_chain_count": total_chains,
            "previous_covered_vertex_count": old["current_covered_vertex_count"],
            "new_covered_vertex_count": new_vertices,
            "current_covered_vertex_count": total_covered,
            "pairwise_disjointness_used_in_sum": True}


def build_analysis(max_n: int = 13, formula_max_n: int = 30) -> dict:
    require(type(max_n) is int and 11 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 40,
            formula_max_n)
    detailed = [detailed_order_certificate(n) for n in range(11, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(11, formula_max_n + 1)]
    low = [low_order_optimality_certificate(n) for n in range(8, 12)]
    coverage = [coverage_certificate(n) for n in range(8, formula_max_n + 1)]
    return {
        "metadata": {
            "witness_kind": "second-two-part-stable-transport-round89-v1",
            "round": 89, "date": "2026-12-02",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/双回补两部分稳定链运输.md",
            "general_second_two_part_chains_constructed": True,
            "general_single_label_sharpness_proved": False,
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
            "detailed_orders": [11, max_n], "formula_orders": [11, formula_max_n],
            "complete_low_order_enumeration": [8, 11],
            "construction": "closed row actions; low orders use complete layered DP",
            "low_order_actions": "extracted deterministically from optimal remaining costs",
            "reads_saved_target": False, "calls_solver": False,
        },
        "definitions": {
            "label": "(r-2,2), r>=5, n>=r+6",
            "entry": "(r+1,r-1,r-3,1)",
            "paid_transposition": "2,3,4,1; the first three vertices are charged",
            "target": "E_{n,r}-e_{r+4}",
            "suffix": "first T_(r-1)+3 triangular boundary actions",
            "formal_string": "(qt)^(r-2)[n^2-4r+5]_(q,t)",
            "single_label_lower_bound": "T_(r-1)+3",
            "constructed_modifications": "T_(r-1)+6 = lower bound + 3",
            "terminal_signature": "c_(r+3)=0,c_(r+4)=1,c_j=0 for j>r+4",
            "current_chains": "26,29,31,4n-10 for n=8,9,10,n>=11",
            "current_coverage_n_at_least_11": "4n^3-23n^2+37n-46",
        },
        "low_orders": low, "detailed_orders": detailed,
        "formula_orders": formulas, "coverage": coverage,
        "summary": {
            "detailed_order_count": len(detailed), "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n, "maximum_formula_order": formula_max_n,
            "general_chain_count_at_maximum_formula_order": formulas[-1]["new_chain_count"],
            "general_formula_vertex_count_at_maximum_formula_order": formulas[-1]["total_vertices"],
            "low_order_single_label_minima": {str(n): LOW_MINIMA[n] for n in range(8, 12)},
            "general_single_label_modifications": "T_(r-1)+6",
            "general_gap_above_single_label_lower_bound": 3,
            "general_single_label_exactness_claimed": False,
            "current_formal_chain_counts": {"8": 26, "9": 29, "10": 31,
                                             "n>=11": "4n-10"},
            "current_covered_vertices": {"8": 1286, "9": 1540, "10": 2109,
                                         "n>=11": "4n^3-23n^2+37n-46"},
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
    parser.add_argument("--formula-max-n", type=int, default=30)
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
