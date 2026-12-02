#!/usr/bin/env python3
"""Round 90: a second fifth-layer string for the label (3,1,1).

For every n>=11, closed row actions construct a (3,1,1) chain from (8,4,1)
to size n^2-3.  Its prefix ends at E_{n,5}-e_6-e_n.  The suffix is the first
T_4+4 triangular boundary actions, with the first action 2 moved immediately
after the first action 1.  The chain has 17 modifications, four above the
frozen single-label lower bound 13, and realizes (qt)^3[n^2-15].  It avoids
the complete Round-73--89 frozen family.  Only one chain is added at each
order, so no new pairwise-family claim is needed.

Complete layered enumeration at orders 8,9,10,11 proves respective exact
single-label minima 18,17,17,17 after the Round-89 chain is also frozen.
Attaining chains are extracted from the reverse cost recursion.  The closed
order-11 chain is exactly the extracted attaining chain.  No extension to
(r-2,1,1), joint fifth-layer sharpness, natural partner, or original-problem
solution is claimed.  No saved target or solver is read or called.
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
from typeb.rowmotion import second_two_part_stable_transport as st
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri
from typeb.rowmotion import two_part_stable_transport as tp

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
VerificationError = dpr.VerificationError
require = dpr.require
LOW_MINIMA = {8: 18, 9: 17, 10: 17, 11: 17}
R = 5


def validate_order(n: int) -> None:
    sp.validate_order(n)
    require(type(n) is int and n >= 11, n)


def label() -> Partition:
    return (3, 1, 1)


def entry() -> Partition:
    return (8, 4, 1)


def post_extremal_target(n: int) -> Partition:
    validate_order(n)
    row = list(dtt.extremal_partition(n, R))
    row[5] -= 1
    row[-1] -= 1
    result = tuple(part for part in row if part)
    third._validate_fitted(n, result)
    require(sum(result) == n * n - 17 and
            third._simple_defect(n, result) == R and
            len(result) == n - 1, (n, result))
    return result


def prefix_action_blocks(n: int) -> tuple[tuple[str, tuple[int, ...]], ...]:
    """Closed blocks from (8,4,1) to E_{n,5}-e_6-e_n."""
    validate_order(n)
    E = dtt.extremal_partition(n, R)
    blocks: list[tuple[str, tuple[int, ...]]] = [("charged_opening", (1, 3, 2))]

    def fill(name: str, row: int, count: int) -> None:
        require(type(count) is int and count > 0, (n, name, count))
        blocks.append((name, (row,) * count))

    fill("first_row", 1, E[0] - 9)
    blocks.append(("third_row_start", (3,)))
    fill("second_row_short_one", 2, E[1] - 1 - 5)
    fill("third_row_short_one", 3, E[2] - 1 - 3)
    fill("fourth_row_short_one", 4, E[3] - 1)
    for k in range(5, 8):
        blocks.append((f"append_and_two_{k}", (k, k)))
        blocks.append((f"backfill_{k-3}", (k - 3,)))
        target = E[k - 1] - int(k <= 6)
        fill(f"fill_{k}", k, target - 2)
    for k in range(8, n):
        fill(f"append_fill_{k}", k, E[k - 1])
    blocks.append(("final_fifth_row_backfill", (5,)))
    expected = n * n - 17 - 13
    require(sum(len(word) for _, word in blocks) == expected,
            (n, "prefix action count"))
    return tuple(blocks)


def prefix_actions(n: int) -> tuple[int, ...]:
    return tuple(a for _, word in prefix_action_blocks(n) for a in word)


def suffix_actions(n: int) -> tuple[int, ...]:
    """Move the first action 2 in the truncated W_5 immediately after action 1."""
    validate_order(n)
    word = list(op.triangular_actions(R)[:dtt.triangular(R - 1) + 4])
    require(len(word) == 14 and word[0] == 1, (n, word))
    second = word.index(2)
    word.pop(second)
    word.insert(1, 2)
    return tuple(word)


@functools.lru_cache(maxsize=48)
def _double_one_prefix(n: int) -> tuple[Partition, ...]:
    validate_order(n)
    member = entry()
    members = [member]
    for _, word in prefix_action_blocks(n):
        for action in word:
            member = third.apply_action(n, member, action)
            members.append(member)
    require(member == post_extremal_target(n), (n, member))
    defects = [third._simple_defect(n, p) for p in members]
    require(len(members) == n * n - 29 and defects[:3] == [4, 4, 4] and
            all(d == R for d in defects[3:]), (n, "prefix defects"))
    return tuple(members)


def double_one_prefix(n: int) -> list[Partition]:
    return list(_double_one_prefix(n))


@functools.lru_cache(maxsize=48)
def _double_one_chain(n: int) -> tuple[Partition, ...]:
    members = list(_double_one_prefix(n))
    member = members[-1]
    for action in suffix_actions(n):
        member = third.apply_action(n, member, action)
        members.append(member)
    require(len(members) == n * n - 15 and
            sum(members[-1]) == n * n - 3, (n, "full chain"))
    return tuple(members)


def double_one_chain(n: int) -> list[Partition]:
    return list(_double_one_chain(n))


def _padded(n: int, p: Partition) -> tuple[int, ...]:
    return third._padded(n, p)


def _difference(n: int, left: Partition, right: Partition) -> tuple[int, ...]:
    return tuple(a - b for a, b in zip(_padded(n, left), _padded(n, right)))


def _by_size(path: tuple[Partition, ...] | list[Partition]) -> dict[int, Partition]:
    result = {sum(p): p for p in path}
    require(len(result) == len(path), "sizes within a chain must be unique")
    return result


def _has_suffix_signature(n: int, p: Partition) -> bool:
    c = st.deficiencies(n, p)
    return c[5] == 1 and c[-1] == 1 and not any(c[6:-1])


@functools.lru_cache(maxsize=None)
def _old_family(n: int) -> tuple[tuple[str, tuple[Partition, ...]], ...]:
    """Complete frozen family through Round 89, with stable semantic names."""
    require(type(n) is int and n >= 8, n)
    result = list(st._old_family(n))
    if n in (8, 9, 10):
        result.append(("round89_low_(3,2)", tuple(st.low_order_chain(n))))
    else:
        for r in range(5, n - 5):
            result.append((f"round89_{r}", tuple(st.second_two_part_chain(n, r))))
    return tuple(result)


@functools.lru_cache(maxsize=None)
def _frozen_family(n: int) -> frozenset[Partition]:
    return frozenset(p for _, chain in _old_family(n) for p in chain)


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
    suffix = _double_one_chain(n)[len(_double_one_prefix(n)) - 1:]
    defects = [third._simple_defect(n, p) for p in suffix]
    require(defects == [5, 4, 4, 3, 2, 1] + [0] * 9, (n, defects))
    require(all(_has_suffix_signature(n, p) for p in suffix),
            (n, "suffix signature"))
    return {"n": n, "entry": list(entry()), "target": list(member),
            "blocks": records, "charged_opening_sizes": [13, 14, 15],
            "all_other_prefix_vertices_old_defect_five": True,
            "suffix_old_defects": defects,
            "terminal_signature": "c_6=1,c_n=1,c_j=0 for 6<j<n"}


def charged_prefix_avoidance_certificate(n: int, detailed: bool = False) -> dict:
    """The three fixed-size old-defect-four candidate sets are n-independent."""
    validate_order(n)
    prefix = _double_one_prefix(n)
    expected = {
        13: {(9, 4), (7, 4, 2), (7, 3, 2, 1)},
        14: {(10, 4), (7, 4, 3), (8, 3, 2, 1)},
        15: {(11, 4), (8, 4, 3), (9, 3, 2, 1)},
    }
    rows = []
    for size in (13, 14, 15):
        candidates = {p for _, chain in _old_family(n) for p in chain
                      if sum(p) == size and third._simple_defect(n, p) == 4}
        require(candidates == expected[size], (n, size, candidates))
        member = prefix[size - 13]
        require(member not in candidates, (n, size, "charged opening collision"))
        rows.append({"size": size, "new": list(member),
                     "old_candidates": [list(p) for p in sorted(candidates)]})
    if detailed:
        require(not (set(prefix[:3]) & _frozen_family(n)), (n, "direct opening"))
    return {"fixed_size_classification": rows,
            "candidate_sets_are_independent_of_n_for_n_at_least_11": True,
            "complete_frozen_set_checked": detailed}


def normal_prefix_avoidance_certificate(n: int, detailed: bool = False) -> dict:
    """Same-layer affine differences; higher-layer candidates have one more row."""
    validate_order(n)
    prefix = _double_one_prefix(n)[3:]
    by_size = _by_size(prefix)
    same = {}
    for name, chain in (("round73_5", tri.canonical_chain(n, 5)),
                        ("round77_5", op.one_part_chain(n, 5)),
                        ("round88_5", tp.two_part_chain(n, 5)),
                        ("round89_5", st.second_two_part_chain(n, 5))):
        old = _by_size(chain)
        common = sorted(set(by_size) & set(old))
        require(all(by_size[s] != old[s] for s in common), (n, name, "collision"))
        same[name] = {"common_sizes": len(common),
                      "all_affine_block_differences_nonzero": True}

    higher = {}
    families = (("round73", range(6, n), tri.canonical_chain),
                ("round77", range(6, n - 2), op.one_part_chain),
                ("round88", range(6, n - 4), tp.two_part_chain),
                ("round89", range(6, n - 5), st.second_two_part_chain))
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
    """Closed tail census and three exact third-layer difference identities."""
    validate_order(n)
    prefix = _double_one_prefix(n)
    suffix = _double_one_chain(n)[len(prefix) - 1:]
    by_size = _by_size(suffix)
    tail_hits = [(name, p) for name, chain in _old_family(n) for p in chain
                 if _has_suffix_signature(n, p)]
    require({name for name, _ in tail_hits} == {"round73_6", "round76_(2, 1)"},
            (n, "unexpected tail-signature family"))
    hook = [p for name, p in tail_hits if name == "round73_6"]
    require(len(hook) == 1 and sum(hook[0]) == n * n - 22 and
            sum(hook[0]) < sum(suffix[0]), (n, "sixth-hook early vertex"))

    third_hits = [p for name, p in tail_hits if name == "round76_(2, 1)"]
    require(len(third_hits) == 5, (n, "third-layer tail hit count"))
    N = n * n
    expected = {
        N - 17: {-2: [0], 1: [3, 4]},
        N - 16: {-1: [0], 1: [4]},
        N - 15: {-1: [0], 1: [1]},
    }
    records = []
    for old in third_hits:
        member = by_size.get(sum(old))
        if member is None:
            continue
        difference = _difference(n, member, old)
        actual: dict[int, list[int]] = {}
        for i, value in enumerate(difference):
            if value:
                actual.setdefault(value, []).append(i)
        require(actual == expected[sum(old)], (n, sum(old), difference))
        records.append({"size": sum(old), "new_minus_old": list(difference)})
    require([row["size"] for row in records] == [N - 17, N - 16, N - 15],
            (n, "third-layer common sizes"))
    if detailed:
        require(not (set(suffix) & _frozen_family(n)), (n, "direct suffix"))
    return {"tail_signature": "c_6=1,c_n=1,c_j=0 for 6<j<n",
            "old_tail_hit_count": len(tail_hits),
            "sixth_hook_only_hit_at_N_minus_22_below_suffix": True,
            "third_layer_common_size_identities": records,
            "all_other_families_excluded_by_closed_tail_classification": True,
            "complete_frozen_set_checked": detailed}


def _chain_certificate(n: int, detailed: bool) -> dict:
    members = _double_one_chain(n)
    old_defects = [third._simple_defect(n, p) for p in members]
    modified = [p for p, defect in zip(members, old_defects) if defect != R]
    require(len(modified) == 17, (n, len(modified)))
    formal = sp.stable_string_parameters(n, label())
    N = n * n
    terms = [[N - sum(p), sum(p) - 2 * R] for p in members]
    require((sum(members[0]), sum(members[-1]), len(members)) ==
            (formal["entry_size"], formal["end_size"], formal["L"]),
            (n, "formal endpoints"))
    require(terms == [[N - 13 - k, 3 + k] for k in range(len(members))],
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
            "single_label_frozen_lower_bound": 13,
            "gap_above_lower_bound": 4, "attains_lower_bound": False,
            "general_single_label_exact_minimum_claimed": False,
            "actual_paths_checked": detailed, "blocks": block_certificate(n),
            "charged_prefix_old_avoidance": charged_prefix_avoidance_certificate(n, detailed),
            "normal_prefix_old_avoidance": normal_prefix_avoidance_certificate(n, detailed),
            "suffix_old_avoidance": suffix_old_avoidance_certificate(n, detailed)}


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 11 <= n <= 16, n)
    row = _chain_certificate(n, True)
    current = set(_double_one_chain(n))
    require(not (current & _frozen_family(n)), (n, "complete old collision"))
    return {"n": n, "chain": row, "new_chain_count": 1,
            "total_vertices": len(current), "total_modifications": 17,
            "complete_old_family_vertex_count": len(_frozen_family(n)),
            "all_actual_paths_and_direct_avoidance_checked": True}


def _release_old_order_caches() -> None:
    """Bound memory during formula replay; mathematical data is not deleted."""
    cached = (
        tri._canonical_interior, tri._canonical_boundary, tri._canonical_chains,
        tp._two_part_prefix, tp._two_part_chain, tp._old_family,
        tp._frozen_family, tp._old_tail_candidates, tp._one_part_defect_census,
        st._second_two_part_prefix, st._second_two_part_chain,
        st._old_family, st._frozen_family,
        fourth._redirected_z_suffix_path, fourth._complete_prefixes,
        fourth._charged_suffixes, fourth._stable_chains,
        fourth._principal_zero_near_top, fourth._one_part_suffix,
        fourth._alternate_two_near_top, fourth._canonical_near_top,
        fourth._near_top_frozen_census,
        _double_one_prefix, _double_one_chain, _old_family, _frozen_family,
    )
    for function in cached:
        function.cache_clear()


def formula_order_certificate(n: int) -> dict:
    require(type(n) is int and 11 <= n <= 40, n)
    row = _chain_certificate(n, False)
    require(row["length"] == n * n - 15 and row["modification_count"] == 17,
            (n, "formula totals"))
    result = {"n": n, "new_chain_count": 1, "length": row["length"],
              "modifications": 17, "total_vertices": row["length"],
              "charged_opening_closed_classification_replayed": True,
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
    require(len(path) == n * n - 15 and
            sum(third._simple_defect(n, p) != R for p in path) == LOW_MINIMA[n] and
            not (set(path) & frozen), (n, "attaining chain"))
    if n == 11:
        require(tuple(path) == _double_one_chain(n), (n, "closed/DP chain identity"))
    return {"n": n, "label": [3, 1, 1], "entry_size": start, "end_size": end,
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


def coverage_certificate(n: int) -> dict:
    require(type(n) is int and 8 <= n <= 40, n)
    old = st.coverage_certificate(n)
    new_vertices = n * n - 15
    total_chains = old["current_formal_chain_count"] + 1
    total_covered = old["current_covered_vertex_count"] + new_vertices
    if n >= 11:
        require(total_chains == 4 * n - 9 and
                total_covered == 4 * n**3 - 22 * n**2 + 37 * n - 61,
                (n, "current formulas"))
    return {"n": n, "previous_formal_chain_count": old["current_formal_chain_count"],
            "new_formal_chain_count": 1, "current_formal_chain_count": total_chains,
            "previous_covered_vertex_count": old["current_covered_vertex_count"],
            "new_covered_vertex_count": new_vertices,
            "current_covered_vertex_count": total_covered,
            "single_new_chain_per_order_disjoint_from_old_family": True}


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
            "witness_kind": "double-one-fifth-stable-transport-round90-v1",
            "round": 90, "date": "2026-12-02",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/双一单部第五层稳定链运输.md",
            "general_order_family_for_(3,1,1)_constructed": True,
            "general_(r-2,1,1)_family_constructed": False,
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
            "label": "(3,1,1), n>=11 for the closed construction",
            "entry": "(8,4,1)", "charged_opening": "1,3,2",
            "target": "E_{n,5}-e_6-e_n",
            "suffix": "first T_4+4 triangular actions; first action 2 moved after action 1",
            "formal_string": "(qt)^3[n^2-15]_(q,t)",
            "single_label_lower_bound": 13, "constructed_modifications": 17,
            "terminal_signature": "c_6=1,c_n=1,c_j=0 for 6<j<n",
            "current_chains": "27,30,32,4n-9 for n=8,9,10,n>=11",
            "current_coverage_n_at_least_11": "4n^3-22n^2+37n-61",
        },
        "low_orders": low, "detailed_orders": detailed,
        "formula_orders": formulas, "coverage": coverage,
        "summary": {
            "detailed_order_count": len(detailed), "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n, "maximum_formula_order": formula_max_n,
            "general_chain_count_at_maximum_formula_order": 1,
            "general_formula_vertex_count_at_maximum_formula_order": formulas[-1]["total_vertices"],
            "low_order_single_label_minima": {str(n): LOW_MINIMA[n] for n in range(8, 12)},
            "general_single_label_modifications": 17,
            "general_gap_above_single_label_lower_bound": 4,
            "general_single_label_exactness_claimed": False,
            "general_r_minus_two_one_one_extension_claimed": False,
            "current_formal_chain_counts": {"8": 27, "9": 30, "10": 32,
                                             "n>=11": "4n-9"},
            "current_covered_vertices": {"8": 1335, "9": 1606, "10": 2194,
                                         "n>=11": "4n^3-22n^2+37n-61"},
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
