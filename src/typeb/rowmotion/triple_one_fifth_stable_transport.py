#!/usr/bin/env python3
"""Round 92: a fifth-layer stable chain for the label (2,1,1,1).

For every n>=11, closed row actions construct a chain from (5,4,3) to size
n^2-2.  Its prefix ends at E_{n,5}-e_7-e_n and its suffix is the complete W_5
word.  The chain has 2n+6 modifications, which is 2n-8 above the frozen
single-label lower bound 14, and realizes (qt)^2[n^2-13].  It avoids the
complete Round-73--91 frozen family, including the distinct (2,2,1) chain.

Complete layered enumeration at orders 8,9,10,11 proves respective exact
single-label minima 22,24,25,28 after the Round-91 chain is also frozen.
The only unfrozen entry at each order is (5,4,3).  The closed order-11 chain
is exactly the attaining chain extracted from reverse remaining costs.  The
pure hook (1^5), joint fifth-layer sharpness, a natural partner, and the
original problem are not solved here.  No saved target or solver is used.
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
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri
from typeb.rowmotion import two_part_stable_transport as tp
from typeb.rowmotion import two_two_one_fifth_stable_transport as d91

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
VerificationError = dpr.VerificationError
require = dpr.require
LOW_MINIMA = {8: 22, 9: 24, 10: 25, 11: 28}
R = 5


def validate_order(n: int) -> None:
    sp.validate_order(n)
    require(type(n) is int and n >= 11, n)


def label() -> Partition:
    return (2, 1, 1, 1)


def entry() -> Partition:
    return (5, 4, 3)


def post_extremal_target(n: int) -> Partition:
    validate_order(n)
    row = list(dtt.extremal_partition(n, R))
    row[6] -= 1
    row[-1] -= 1
    result = tuple(part for part in row if part)
    third._validate_fitted(n, result)
    require(sum(result) == n * n - 17 and
            third._simple_defect(n, result) == R and
            len(result) == n - 1, (n, result))
    return result


def prefix_action_blocks(n: int) -> tuple[tuple[str, tuple[int, ...]], ...]:
    """Closed blocks from (5,4,3) to E_{n,5}-e_7-e_n."""
    validate_order(n)
    E = dtt.extremal_partition(n, R)
    blocks: list[tuple[str, tuple[int, ...]]] = [
        ("opening", (1, 2, 1, 2, 1, 2))]

    def fill(name: str, row: int, count: int) -> None:
        require(type(count) is int and count > 0, (n, name, count))
        blocks.append((name, (row,) * count))

    fill("first_row_short_one", 1, E[0] - 9)
    blocks.append(("third_row_open", (3,)))
    blocks.append(("first_row_final", (1,)))
    fill("second_row_short_two", 2, E[1] - 9)
    fill("third_row_short_two", 3, E[2] - 6)
    blocks.append(("append_fourth", (4,)))
    blocks.append(("backfill_second", (2,)))
    fill("fourth_row_short_two", 4, E[3] - 3)
    for k in range(5, 9):
        blocks.append((f"append_{k}", (k,)))
        blocks.append((f"backfill_{k-2}", (k - 2,)))
        blocks.append((f"second_action_{k}", (k,)))
        blocks.append((f"backfill_{k-3}", (k - 3,)))
        short = 2 if k in (5, 6) else 1 if k == 7 else 0
        target = E[k - 1] - short
        fill(f"fill_{k}_short_{short}", k, target - 2)
    fill("ninth_row", 9, E[8])
    blocks.append(("final_sixth_backfill", (6,)))
    for k in range(10, n):
        fill(f"append_fill_{k}", k, E[k - 1])
    expected = n * n - 17 - sum(entry())
    require(sum(len(word) for _, word in blocks) == expected,
            (n, "prefix action count"))
    return tuple(blocks)


def prefix_actions(n: int) -> tuple[int, ...]:
    return tuple(a for _, word in prefix_action_blocks(n) for a in word)


def suffix_actions(n: int) -> tuple[int, ...]:
    validate_order(n)
    result = op.triangular_actions(R)
    require(result == (1,) * 5 + (2,) * 4 + (3,) * 3 + (4,) * 2 + (5,) and
            len(result) == 15, (n, result))
    return result


def _charged_prefix_coordinates(n: int) -> list[Partition]:
    return ([(5, 4, 3), (6, 4, 3), (7, 6, 3), (8, 6, 3), (8, 7, 3)] +
            [(x, 7, 3) for x in range(9, 2 * n - 6)] +
            [(2 * n - 7, 7, 4)])


@functools.lru_cache(maxsize=48)
def _triple_one_prefix(n: int) -> tuple[Partition, ...]:
    validate_order(n)
    member = entry()
    members = [member]
    for _, word in prefix_action_blocks(n):
        for action in word:
            member = third.apply_action(n, member, action)
            members.append(member)
    require(member == post_extremal_target(n), (n, member))
    defects = [third._simple_defect(n, p) for p in members]
    charged = [p for p, d in zip(members, defects) if d != R]
    require(len(members) == n * n - 28 and
            charged == _charged_prefix_coordinates(n) and
            len(charged) == 2 * n - 9, (n, "prefix defects"))
    return tuple(members)


def triple_one_prefix(n: int) -> list[Partition]:
    return list(_triple_one_prefix(n))


@functools.lru_cache(maxsize=48)
def _triple_one_chain(n: int) -> tuple[Partition, ...]:
    members = list(_triple_one_prefix(n))
    member = members[-1]
    for action in suffix_actions(n):
        member = third.apply_action(n, member, action)
        members.append(member)
    require(len(members) == n * n - 13 and
            sum(members[-1]) == n * n - 2, (n, "full chain"))
    return tuple(members)


def triple_one_chain(n: int) -> list[Partition]:
    return list(_triple_one_chain(n))


def _padded(n: int, p: Partition) -> tuple[int, ...]:
    return third._padded(n, p)


def _difference(n: int, left: Partition, right: Partition) -> tuple[int, ...]:
    return tuple(a - b for a, b in zip(_padded(n, left), _padded(n, right)))


def _by_size(path: tuple[Partition, ...] | list[Partition]) -> dict[int, Partition]:
    result = {sum(p): p for p in path}
    require(len(result) == len(path), "sizes within a chain must be unique")
    return result


def _has_suffix_signature(n: int, p: Partition) -> bool:
    c = tp.deficiencies(n, p)
    return c[6] == 1 and c[-1] == 1 and not any(c[7:-1])


@functools.lru_cache(maxsize=None)
def _old_family(n: int) -> tuple[tuple[str, tuple[Partition, ...]], ...]:
    """Complete frozen family through Round 91, with stable semantic names."""
    require(type(n) is int and n >= 8, n)
    result = list(d91._old_family(n))
    chain = d91.low_order_chain(n) if n <= 9 else d91.two_two_one_chain(n)
    result.append(("round91_(2,2,1)", tuple(chain)))
    return tuple(result)


@functools.lru_cache(maxsize=None)
def _frozen_family(n: int) -> frozenset[Partition]:
    return frozenset(p for _, chain in _old_family(n) for p in chain)


_FIXED_OLD_CHARGED: dict[int, set[Partition]] = {
    12: {(12,), (11, 1), (10, 2), (9, 3), (8, 4), (9, 2, 1),
         (7, 3, 2), (8, 3, 1), (7, 4, 1), (6, 4, 2), (6, 3, 2, 1)},
    13: {(13,), (12, 1), (11, 2), (10, 3), (9, 4), (7, 6),
         (10, 2, 1), (8, 3, 2), (9, 3, 1), (7, 4, 2),
         (7, 3, 2, 1), (8, 4, 1)},
    16: {(16,), (15, 1), (14, 2), (13, 3), (12, 4), (10, 6), (9, 7),
         (13, 2, 1), (11, 3, 2), (12, 3, 1), (9, 4, 3),
         (8, 6, 2), (10, 3, 2, 1), (7, 4, 3, 2)},
    17: {(17,), (16, 1), (15, 2), (14, 3), (13, 4), (11, 6),
         (10, 7), (9, 8), (14, 2, 1), (12, 3, 2), (13, 3, 1),
         (10, 4, 3), (9, 6, 2), (11, 3, 2, 1), (7, 5, 4, 1),
         (8, 4, 3, 2)},
    18: {(18,), (17, 1), (16, 2), (15, 3), (14, 4), (12, 6),
         (11, 7), (10, 8), (15, 2, 1), (13, 3, 2), (14, 3, 1),
         (11, 4, 3), (10, 6, 2), (12, 3, 2, 1), (9, 6, 3),
         (8, 5, 4, 1), (9, 4, 3, 2)},
}
_LATE_FIXED_ADDITIONS = {
    16: (7, 5, 3, 1), 17: (8, 5, 3, 1), 18: (9, 5, 3, 1)}


def block_certificate(n: int) -> dict:
    validate_order(n)
    member = entry()
    records = []
    for name, word in prefix_action_blocks(n):
        start = member
        for action in word:
            member = third.apply_action(n, member, action)
        records.append({"name": name, "actions": list(word), "start": list(start),
                        "end": list(member), "start_size": sum(start),
                        "end_size": sum(member)})
    require(member == post_extremal_target(n), (n, "block terminal"))
    suffix = _triple_one_chain(n)[len(_triple_one_prefix(n)) - 1:]
    defects = [third._simple_defect(n, p) for p in suffix]
    require(defects == [5, 4, 3, 2, 1] + [0] * 11, (n, defects))
    require(all(_has_suffix_signature(n, p) for p in suffix),
            (n, "suffix signature"))
    return {"n": n, "entry": list(entry()), "target": list(member),
            "blocks": records,
            "charged_prefix_coordinates":
                "(5,4,3),(6,4,3),(7,6,3),(8,6,3),(8,7,3); "
                "(x,7,3), 9<=x<=2n-7; (2n-7,7,4)",
            "charged_prefix_count": 2 * n - 9,
            "all_other_prefix_vertices_old_defect_five": True,
            "suffix_old_defects": defects,
            "terminal_signature": "c_7=1,c_n=1,c_j=0 for 7<j<n"}


def charged_prefix_avoidance_certificate(n: int, detailed: bool = False) -> dict:
    """Fixed-size censuses and closed three-row coordinate exclusion."""
    validate_order(n)
    charged = _charged_prefix_coordinates(n)
    fixed_sizes = {12: 0, 13: 1, 16: 2, 17: 3, 18: 4}
    fixed_records = []
    for size, index in fixed_sizes.items():
        expected = set(_FIXED_OLD_CHARGED[size])
        if n >= 12 and size in _LATE_FIXED_ADDITIONS:
            expected.add(_LATE_FIXED_ADDITIONS[size])
        candidates = {p for _, chain in _old_family(n) for p in chain
                      if sum(p) == size and third._simple_defect(n, p) != R}
        require(candidates == expected, (n, size, candidates ^ expected))
        require(charged[index] not in candidates, (n, size, "fixed collision"))
        fixed_records.append({"size": size, "new": list(charged[index]),
                              "old_candidate_count": len(candidates),
                              "old_candidates": [list(p) for p in sorted(candidates)]})

    moving = charged[5:-1]
    require([sum(p) for p in moving] == list(range(19, 2 * n + 4)),
            (n, "moving charged sizes"))
    moving_old = [(p, sum(p)) for _, chain in _old_family(n) for p in chain
                  if 19 <= sum(p) <= 2 * n + 3 and
                  third._simple_defect(n, p) != R]
    require(all(not (len(p) == 3 and p[1] == 7 and p[2] == 3)
                for p, _ in moving_old),
            (n, "three-row (x,7,3) old candidate"))
    terminal_size = 2 * n + 4
    terminal_old = {p for _, chain in _old_family(n) for p in chain
                    if sum(p) == terminal_size and
                    third._simple_defect(n, p) != R}
    require(all(not (len(p) == 3 and p[1] == 7 and p[2] == 4)
                for p in terminal_old),
            (n, "terminal charged row rule"))
    require(charged[-1] == (2 * n - 7, 7, 4) and
            sum(charged[-1]) == terminal_size, (n, "terminal charged point"))
    if detailed:
        require(not (set(charged) & _frozen_family(n)), (n, "direct charged prefix"))
    return {"fixed_size_classification": fixed_records,
            "fixed_candidate_sets_depend_only_on_n_equal_11_or_n_at_least_12": True,
            "moving_size_interval": [19, 2 * n + 3],
            "moving_new_coordinates": "(x,7,3), 9<=x<=2n-7",
            "old_three_row_second_seven_third_three_excluded": True,
            "terminal_size": terminal_size,
            "terminal_new": list(charged[-1]),
            "terminal_old_candidate_count": len(terminal_old),
            "old_three_row_second_seven_third_four_at_terminal_size_excluded": True,
            "complete_frozen_set_checked": detailed}


def normal_prefix_avoidance_certificate(n: int, detailed: bool = False) -> dict:
    """Same-layer affine differences; higher-layer candidates have one more row."""
    validate_order(n)
    prefix = [p for p in _triple_one_prefix(n)
              if third._simple_defect(n, p) == R]
    by_size = _by_size(prefix)
    old_lookup = dict(_old_family(n))
    same = {}
    for name in ("round73_5", "round77_5", "round88_5", "round89_5",
                 "round90_(3,1,1)", "round91_(2,2,1)"):
        old = _by_size([p for p in old_lookup[name]
                        if third._simple_defect(n, p) == R])
        common = sorted(set(by_size) & set(old))
        require(all(by_size[s] != old[s] for s in common),
                (n, name, "normal-prefix collision"))
        same[name] = {"common_sizes": len(common),
                      "all_affine_block_differences_nonzero": True}

    higher = {}
    families = (("round73", range(6, n), tri.canonical_chain),
                ("round77", range(6, n - 2), op.one_part_chain),
                ("round88", range(6, n - 4), tp.two_part_chain),
                ("round89", range(6, n - 5), d91.d90.st.second_two_part_chain))
    for name, layers, constructor in families:
        records = []
        for s in layers:
            candidates = [p for p in constructor(n, s)
                          if third._simple_defect(n, p) == R]
            require(len(candidates) == 1, (n, name, s, candidates))
            old = candidates[0]
            member = by_size[sum(old)]
            require(len(old) == n and len(member) < n,
                    (n, name, s, "higher row count"))
            records.append({"old_layer": s, "size": sum(old),
                            "new_row_count": len(member)})
        higher[name] = records
    if detailed:
        require(not (set(prefix) & _frozen_family(n)), (n, "direct normal prefix"))
    return {"same_layer": same, "higher_suffix_candidates": higher,
            "lower_layers_and_fourth_layer_excluded_by_old_defect": True,
            "new_prefix_has_at_most_n_minus_1_rows": True,
            "complete_frozen_set_checked": detailed}


def suffix_old_avoidance_certificate(n: int, detailed: bool = False) -> dict:
    """Size separation below N-17 and one fixed difference at N-12."""
    validate_order(n)
    prefix = _triple_one_prefix(n)
    suffix = _triple_one_chain(n)[len(prefix) - 1:]
    tail_hits = [(name, p) for name, chain in _old_family(n) for p in chain
                 if _has_suffix_signature(n, p)]
    require({name for name, _ in tail_hits} ==
            {"round73_7", "round76_(2, 1)", "fourth_(2, 2)"},
            (n, "unexpected tail-signature family"))
    N = n * n
    hook = [p for name, p in tail_hits if name == "round73_7"]
    third_hits = [p for name, p in tail_hits if name == "round76_(2, 1)"]
    fourth_hits = [p for name, p in tail_hits if name == "fourth_(2, 2)"]
    require(len(hook) == 1 and sum(hook[0]) == N - 29, (n, "seventh hook"))
    require(len(third_hits) == 6 and
            [sum(p) for p in third_hits] == list(range(N - 25, N - 19)),
            (n, "third-layer tail sizes"))
    require(len(fourth_hits) == 1 and sum(fourth_hits[0]) == N - 12,
            (n, "fourth-layer tail size"))
    require(N - 20 < sum(suffix[0]) == N - 17, (n, "lower tail separation"))
    member = _by_size(suffix)[N - 12]
    difference = _difference(n, member, fourth_hits[0])
    require(difference == (4, -1, -1, -1, -1) + (0,) * (n - 5),
            (n, "N-12 difference", difference))
    if detailed:
        require(not (set(suffix) & _frozen_family(n)), (n, "direct suffix"))
    return {"tail_signature": "c_7=1,c_n=1,c_j=0 for 7<j<n",
            "old_tail_hit_count": len(tail_hits),
            "seventh_hook_size_N_minus": 29,
            "third_layer_size_interval_N_minus": [25, 20],
            "all_lower_signature_vertices_below_new_suffix": True,
            "fourth_layer_common_size_N_minus": 12,
            "new_minus_old_at_common_size": list(difference),
            "complete_frozen_set_checked": detailed}


def _chain_certificate(n: int, detailed: bool) -> dict:
    members = _triple_one_chain(n)
    old_defects = [third._simple_defect(n, p) for p in members]
    modified = [p for p, defect in zip(members, old_defects) if defect != R]
    require(len(modified) == 2 * n + 6, (n, len(modified)))
    formal = sp.stable_string_parameters(n, label())
    N = n * n
    terms = [[N - sum(p), sum(p) - 2 * R] for p in members]
    require((sum(members[0]), sum(members[-1]), len(members)) ==
            (formal["entry_size"], formal["end_size"], formal["L"]),
            (n, "formal endpoints"))
    require(terms == [[N - 12 - k, 2 + k] for k in range(len(members))],
            (n, "formal terms"))
    if detailed:
        words = [gsp.path_from_partition(n, p) for p in members]
        for parent, child, pw, cw in zip(members, members[1:], words, words[1:]):
            require(pw in research.local_covers(cw), (n, "actual path cover"))
            require(research.area(pw) == N - sum(parent), (n, "actual area"))
    return {"label": list(label()), "length": len(members),
            "entry": list(members[0]), "target": list(post_extremal_target(n)),
            "end": list(members[-1]), "vertices": [list(p) for p in members],
            "old_defects": old_defects, "modification_count": len(modified),
            "modified_vertices": [list(p) for p in modified],
            "formal_parameters": formal, "terms": terms,
            "single_label_frozen_lower_bound": 14,
            "gap_above_lower_bound": 2 * n - 8,
            "attains_lower_bound": False,
            "general_single_label_exact_minimum_claimed": False,
            "actual_paths_checked": detailed, "blocks": block_certificate(n),
            "charged_prefix_old_avoidance": charged_prefix_avoidance_certificate(n, detailed),
            "normal_prefix_old_avoidance": normal_prefix_avoidance_certificate(n, detailed),
            "suffix_old_avoidance": suffix_old_avoidance_certificate(n, detailed)}


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 11 <= n <= 16, n)
    row = _chain_certificate(n, True)
    current = set(_triple_one_chain(n))
    require(not (current & _frozen_family(n)), (n, "complete old collision"))
    return {"n": n, "chain": row, "new_chain_count": 1,
            "total_vertices": len(current), "total_modifications": 2 * n + 6,
            "complete_old_family_vertex_count": len(_frozen_family(n)),
            "all_actual_paths_and_direct_avoidance_checked": True}


def _release_old_order_caches() -> None:
    """Bound memory during formula replay; mathematical data is not deleted."""
    d91._release_old_order_caches()
    for function in (_triple_one_prefix, _triple_one_chain,
                     _old_family, _frozen_family):
        function.cache_clear()


def formula_order_certificate(n: int) -> dict:
    require(type(n) is int and 11 <= n <= 40, n)
    row = _chain_certificate(n, False)
    require(row["length"] == n * n - 13 and
            row["modification_count"] == 2 * n + 6, (n, "formula totals"))
    result = {"n": n, "new_chain_count": 1, "length": row["length"],
              "modifications": row["modification_count"],
              "gap_above_lower_bound": 2 * n - 8,
              "total_vertices": row["length"],
              "charged_prefix_closed_classification_replayed": True,
              "same_layer_affine_differences_replayed": True,
              "higher_suffix_row_count_certificates_replayed": True,
              "closed_suffix_tail_classification_replayed": True,
              "direct_complete_set_intersections_used": False}
    _release_old_order_caches()
    return result


@functools.lru_cache(maxsize=None)
def _low_order_dp(n: int) -> dict:
    """Complete forward layers, reverse costs, and deterministic attaining path."""
    require(n in LOW_MINIMA, n)
    start, end, frozen = 12, n * n - 2, _frozen_family(n)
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
            values = [int(third._simple_defect(n, child) != R) + remaining[child]
                      for _, child in adjacency.get(p, ()) if child in remaining]
            if values:
                remaining[p] = min(values)
    entries = []
    for p in sorted(layers[start]):
        if p in remaining:
            cost = int(third._simple_defect(n, p) != R) + remaining[p]
            entries.append({"entry": list(p), "minimum_cost": cost})
    require(entries and min(row["minimum_cost"] for row in entries) == LOW_MINIMA[n],
            (n, "complete minimum"))
    member = entry()
    require(member in remaining and remaining[member] + 1 == LOW_MINIMA[n],
            (n, "designated attaining entry"))
    path = [member]
    actions = []
    while sum(member) < end:
        values = [(int(third._simple_defect(n, child) != R) + remaining[child],
                   action, child)
                  for action, child in adjacency[member] if child in remaining]
        value, action, child = min(values, key=lambda row: (row[0], row[1], row[2]))
        require(value == remaining[member], (n, member, "optimal successor"))
        actions.append(action)
        path.append(child)
        member = child
    require(len(path) == n * n - 13 and
            sum(third._simple_defect(n, p) != R for p in path) == LOW_MINIMA[n] and
            not (set(path) & frozen), (n, "attaining chain"))
    if n == 11:
        require(tuple(path) == _triple_one_chain(n), (n, "closed/DP chain identity"))
    return {"n": n, "label": [2, 1, 1, 1], "entry_size": start, "end_size": end,
            "complete_frozen_vertex_count": len(frozen),
            "reachable_layer_counts": {str(s): len(layers[s]) for s in sorted(layers)},
            "reachable_terminal_count": len(layers[end]),
            "finite_remaining_state_count": len(remaining), "entries": entries,
            "single_label_exact_minimum": LOW_MINIMA[n],
            "explicit_chain": [list(p) for p in path], "explicit_actions": actions,
            "all_costs_below_the_minimum_excluded": True,
            "joint_fifth_layer_minimum_claimed": False,
            "finite_complete_search_no_timeout_or_solver": True}


def low_order_chain(n: int) -> tuple[Partition, ...]:
    """Return the DP-generated chain; no hand-copied action constant is stored."""
    return tuple(tuple(p) for p in _low_order_dp(n)["explicit_chain"])


def low_order_optimality_certificate(n: int) -> dict:
    return _low_order_dp(n)


@functools.lru_cache(maxsize=None)
def pure_hook_low_order_entry_certificate(n: int) -> dict:
    """At n=8..11 every size-11 entry of (1^5) remains frozen."""
    require(type(n) is int and 8 <= n <= 11, n)
    frozen = _frozen_family(n)
    entries = [p for p in gsp.fitted_strict_partitions(n) if sum(p) == 11]
    require(len(entries) == 12 and all(p in frozen for p in entries),
            (n, "not every pure-hook entry is frozen"))
    return {"n": n, "label": [1, 1, 1, 1, 1], "entry_size": 11,
            "end_size": n * n - 1, "entry_count": len(entries),
            "entries": [list(p) for p in entries],
            "all_entries_frozen": True, "unfrozen_entry_count": 0,
            "complete_chain_in_this_frozen_model": False,
            "general_nonexistence_or_other_frozen_model_claimed": False}


def coverage_certificate(n: int) -> dict:
    """Direct census of the actual frozen implementation through Round 92."""
    require(type(n) is int and 8 <= n <= 40, n)
    old_chains = _old_family(n)
    old_length_sum = sum(len(chain) for _, chain in old_chains)
    old_covered = len(_frozen_family(n))
    require(old_length_sum == old_covered, (n, "old chains are not disjoint"))
    old_chain_count = len(old_chains)
    if n == 8:
        require((old_chain_count, old_covered) == (20, 1062), n)
    elif n == 9:
        require((old_chain_count, old_covered) == (22, 1524), n)
    elif n == 10:
        require((old_chain_count, old_covered) == (24, 2096), n)
    else:
        require(old_chain_count == 4 * n - 17 and
                old_covered == 4 * n**3 - 24 * n**2 + 59 * n - 179,
                (n, "actual Round-91 frozen census"))
    new_vertices = n * n - 13
    total_chains = old_chain_count + 1
    total_covered = old_covered + new_vertices
    if n >= 11:
        require(total_chains == 4 * n - 16 and
                total_covered == 4 * n**3 - 23 * n**2 + 59 * n - 192,
                (n, "actual current frozen formulas"))
    return {
        "n": n,
        "previous_frozen_chain_count": old_chain_count,
        "new_frozen_chain_count": 1,
        "current_frozen_chain_count": total_chains,
        "previous_frozen_covered_vertex_count": old_covered,
        "new_covered_vertex_count": new_vertices,
        "current_frozen_covered_vertex_count": total_covered,
        "old_chain_length_sum_equals_distinct_vertex_count": True,
        "single_new_chain_per_order_disjoint_from_old_family": True,
        "legacy_mixed_account_used_for_current_coverage": False,
        "historical_accounting_correction":
            "Round-31 census and Round-73--92 frozen implementation remain distinct",
    }


def build_analysis(max_n: int = 13, formula_max_n: int = 30) -> dict:
    require(type(max_n) is int and 11 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 40,
            formula_max_n)
    detailed = [detailed_order_certificate(n) for n in range(11, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(11, formula_max_n + 1)]
    low = [low_order_optimality_certificate(n) for n in range(8, 12)]
    pure_hooks = [pure_hook_low_order_entry_certificate(n) for n in range(8, 12)]
    coverage = [coverage_certificate(n) for n in range(8, formula_max_n + 1)]
    coverage_by_order = {row["n"]: row for row in coverage}
    return {
        "metadata": {
            "witness_kind": "triple-one-fifth-stable-transport-round92-v1",
            "round": 92, "date": "2026-12-02",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/三一单部第五层稳定链运输.md",
            "general_order_family_for_(2,1,1,1)_constructed": True,
            "same_parameter_(2,2,1)_chain_constructed_in_round91": True,
            "pure_hook_(1^5)_chain_constructed": False,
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
            "construction": "closed row actions for n>=11; low orders use complete layered DP",
            "low_order_actions": "extracted deterministically from optimal remaining costs",
            "reads_saved_target": False, "calls_solver": False,
        },
        "definitions": {
            "label": "(2,1,1,1), n>=11 for the closed construction",
            "entry": "(5,4,3)", "opening": "1,2,1,2,1,2",
            "charged_prefix":
                "five fixed vertices; (x,7,3), 9<=x<=2n-7; (2n-7,7,4)",
            "target": "E_{n,5}-e_7-e_n", "suffix": "complete W_5",
            "formal_string": "(qt)^2[n^2-13]_(q,t)",
            "single_label_lower_bound": 14,
            "constructed_modifications": "2n+6",
            "terminal_signature": "c_7=1,c_n=1,c_j=0 for 7<j<n",
            "current_frozen_chains": "21,23,25,4n-16 for n=8,9,10,n>=11",
            "current_frozen_coverage_n_at_least_11": "4n^3-23n^2+59n-192",
            "legacy_mixed_coverage_account_used": False,
        },
        "low_orders": low, "pure_hook_low_order_entries": pure_hooks,
        "detailed_orders": detailed,
        "formula_orders": formulas, "coverage": coverage,
        "summary": {
            "detailed_order_count": len(detailed), "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n, "maximum_formula_order": formula_max_n,
            "general_chain_count_at_maximum_formula_order": 1,
            "general_formula_vertex_count_at_maximum_formula_order": formulas[-1]["total_vertices"],
            "general_formula_modifications_at_maximum_formula_order": formulas[-1]["modifications"],
            "low_order_single_label_minima": {str(n): LOW_MINIMA[n] for n in range(8, 12)},
            "low_order_only_unfrozen_entry": "(5,4,3)",
            "general_single_label_modifications": "2n+6",
            "general_gap_above_single_label_lower_bound": "2n-8",
            "general_single_label_exactness_claimed": False,
            "pure_hook_chain_claimed": False,
            "pure_hook_low_orders_with_every_entry_frozen": [8, 9, 10, 11],
            "pure_hook_general_nonexistence_claimed": False,
            "remaining_fifth_layer_label": "(1^5)",
            "current_frozen_chain_counts": {
                "8": coverage_by_order[8]["current_frozen_chain_count"],
                "9": coverage_by_order[9]["current_frozen_chain_count"],
                "10": coverage_by_order[10]["current_frozen_chain_count"],
                "n>=11": "4n-16"},
            "current_frozen_covered_vertices": {
                "8": coverage_by_order[8]["current_frozen_covered_vertex_count"],
                "9": coverage_by_order[9]["current_frozen_covered_vertex_count"],
                "10": coverage_by_order[10]["current_frozen_covered_vertex_count"],
                "n>=11": "4n^3-23n^2+59n-192"},
            "legacy_mixed_account_corrected_not_reused": True,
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
