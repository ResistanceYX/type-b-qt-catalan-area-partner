#!/usr/bin/env python3
"""Round 73: triangular boundary transport through every simple defect layer.

For 1<=d<n, the canonical chain starts at (d+1,d), fills the unique extremal
partition E_{n,d}, and then uses d,d-1,...,2 boundary increments in rows
1,2,...,d-1.  It realizes qt[N-2d-1].  Together with the principal longest
chain, these n chains are pairwise vertex-disjoint and need exactly
C(n+1,3)-(n-1) relabelled vertices.  Round 72's alternate defect-two chain can
be added for n>=5, giving n+1 disjoint chains and two further modifications.

The construction and formal witness read no saved target and call no solver.
A separate, explicit target audit records the exact saved-target boundary:
the canonical family is complete at orders two and three, while the global
transport statistic already fails at order four.  No natural partner or
complete arbitrary-order target decomposition is claimed.
"""

from __future__ import annotations

import argparse
import collections
import functools
import hashlib
import json
import math
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import five_string_boundary_transport as fs
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import three_string_boundary_transport as bt
from typeb.rowmotion import unit_defect_layer_chains as udl
from typeb.rowmotion import zero_defect_layer_chains as zdl

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
VerificationError = dpr.VerificationError
require = dpr.require


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 2, n)


def validate_layer(n: int, d: int) -> None:
    validate_order(n)
    require(type(d) is int and 1 <= d < n, (n, d))


def _digest_json(value: object) -> str:
    packed = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(packed.encode()).hexdigest()


def _validate_fitted(n: int, partition: Partition) -> None:
    validate_order(n)
    require(type(partition) is tuple and len(partition) <= n, (n, partition))
    require(all(type(part) is int and part > 0 for part in partition), (n, partition))
    require(all(partition[i] > partition[i + 1]
                for i in range(len(partition) - 1)), (n, partition, "not strict"))
    require(all(part <= 2 * n - 1 - 2 * row
                for row, part in enumerate(partition)),
            (n, partition, "partition does not fit delta_n"))


def _simple_parameters(n: int, partition: Partition) -> dict[str, int]:
    _validate_fitted(n, partition)
    r = sum(partition[1::2])
    w = 2 * n - 1 - (partition[0] if partition else 0)
    return {"size": sum(partition), "r": r, "w": w, "simple_defect": min(r, w)}


def _check_cover(n: int, parent: Partition, child: Partition) -> None:
    _validate_fitted(n, parent)
    _validate_fitted(n, child)
    require(sum(child) == sum(parent) + 1, (n, parent, child, "size"))
    if len(child) == len(parent) + 1:
        require(child[:-1] == parent and child[-1] == 1,
                (n, parent, child, "invalid appended cell"))
        return
    require(len(parent) == len(child), (n, parent, child, "row count"))
    differences = [k for k, (left, right) in enumerate(zip(parent, child))
                   if left != right]
    require(len(differences) == 1 and
            child[differences[0]] == parent[differences[0]] + 1,
            (n, parent, child, "not a one-cell cover"))


def _string_certificate(
    n: int, members: list[Partition], defects: list[int]
) -> dict:
    require(type(members) is list and members and
            type(defects) is list and len(defects) == len(members), (n, "inputs"))
    for member in members:
        _validate_fitted(n, member)
    for parent, child in zip(members, members[1:]):
        _check_cover(n, parent, child)
    N = n * n
    entry, end = sum(members[0]), sum(members[-1])
    length = len(members)
    require(end == entry + length - 1, (n, "nonconsecutive sizes"))
    constant = len(set(defects)) == 1
    numerator = entry + end - N
    compatible = (constant and numerator % 2 == 0 and
                  defects[0] == numerator // 2)
    bottom, top = N - end, N - entry
    actual = [[N - sum(member), sum(member) - 2 * defects[k]]
              for k, member in enumerate(members)]
    expected = [[top - k, bottom + k] for k in range(length)]
    require((actual == expected) == compatible, (n, "string criterion"))
    return {
        "length": length, "entry_size": entry, "end_size": end,
        "bottom_area": bottom, "top_area": top,
        "target_string_compatible": compatible,
        "terms": actual,
    }


@functools.lru_cache(maxsize=None)
def _canonical_interior(n: int, d: int) -> tuple[Partition, ...]:
    """Fill E_{n,d} from (d+1,d), preserving simple defect d."""
    validate_layer(n, d)
    extremal = dtt.extremal_partition(n, d)
    prefix = [d + 1, d]
    members = [tuple(prefix)]
    for row in range(2):
        for part in range(prefix[row] + 1, extremal[row] + 1):
            prefix[row] = part
            members.append(tuple(prefix))
    for row in range(2, n):
        for part in range(1, extremal[row] + 1):
            if len(prefix) == row:
                prefix.append(part)
            else:
                require(len(prefix) == row + 1, (n, d, row, prefix))
                prefix[row] = part
            members.append(tuple(prefix))
    require(members[-1] == extremal and
            sum(members[0]) == 2 * d + 1 and
            sum(members[-1]) == n * n - d * (d + 1) // 2,
            (n, d, "canonical interior endpoints"))
    for k, member in enumerate(members):
        require(sum(member) == 2 * d + 1 + k and
                _simple_parameters(n, member)["simple_defect"] == d,
                (n, d, k, member))
    for parent, child in zip(members, members[1:]):
        _check_cover(n, parent, child)
    require(all(len(member) < n for member in members[:-1]) and
            len(members[-1]) == n, (n, d, "full rows only at extremum"))
    return tuple(members)


def canonical_interior(n: int, d: int) -> list[Partition]:
    return list(_canonical_interior(n, d))


@functools.lru_cache(maxsize=None)
def _canonical_boundary(n: int, d: int) -> tuple[Partition, ...]:
    """Triangular transport: d,d-1,...,2 increments in rows 1,...,d-1."""
    validate_layer(n, d)
    extremal = dtt.extremal_partition(n, d)
    prefix = list(extremal)
    members = []
    for row in range(d - 1):
        for _ in range(d - row):
            prefix[row] += 1
            members.append(tuple(prefix))
    T_d = d * (d + 1) // 2
    require(len(members) == T_d - 1, (n, d, len(members)))
    for x, member in enumerate(members, 1):
        require(sum(member) == n * n - T_d + x and len(member) == n,
                (n, d, x, member))
        expected_old = d - x if x <= d else 0
        require(_simple_parameters(n, member)["simple_defect"] == expected_old,
                (n, d, x, member, "old boundary defect"))
        _check_cover(n, extremal if x == 1 else members[x - 2], member)
    if members:
        delta = tuple(2 * n + 1 - 2 * i for i in range(1, n + 1))
        expected_end = list(delta)
        expected_end[d - 1] -= 1
        require(members[-1] == tuple(expected_end), (n, d, members[-1]))
    return tuple(members)


def canonical_boundary(n: int, d: int) -> list[Partition]:
    return list(_canonical_boundary(n, d))


def canonical_chain(n: int, d: int) -> list[Partition]:
    """Realize qt[n^2-2d-1] with T_d-1 triangular boundary modifications."""
    validate_layer(n, d)
    members = canonical_interior(n, d) + canonical_boundary(n, d)
    require(len(members) == n * n - 2 * d - 1 and
            (sum(members[0]), sum(members[-1])) == (2 * d + 1, n * n - 1),
            (n, d, "canonical chain endpoints"))
    return members


def boundary_prefix_length(n: int, d: int, x: int) -> int:
    """Saturated initial-row count; equivalently d-kappa(T_d-x)."""
    validate_layer(n, d)
    T_d = d * (d + 1) // 2
    require(type(x) is int and 1 <= x < T_d, (n, d, x))
    deficiency = T_d - x
    kappa = next(k for k in range(1, d + 1)
                 if k * (k + 1) // 2 >= deficiency)
    prefix = d - kappa
    member = _canonical_boundary(n, d)[x - 1]
    delta = tuple(2 * n + 1 - 2 * i for i in range(1, n + 1))
    actual = 0
    while actual < n and member[actual] == delta[actual]:
        actual += 1
    require(prefix == actual, (n, d, x, prefix, actual))
    return prefix


@functools.lru_cache(maxsize=None)
def _transport_map(n: int, augmented: bool = False) -> dict[Partition, int]:
    validate_order(n)
    require(type(augmented) is bool, augmented)
    result = {}
    for d in range(1, n):
        for member in _canonical_boundary(n, d):
            require(member not in result, (n, d, member, "canonical support collision"))
            result[member] = d
    if augmented:
        require(n >= 5, n)
        for member in fs.alternate_defect_two_boundary(n):
            require(member not in result, (n, member, "augmented support collision"))
            result[member] = 2
    return result


@functools.lru_cache(maxsize=None)
def _transport_parameters(
    n: int, partition: Partition, augmented: bool = False
) -> dict[str, int | bool]:
    _validate_fitted(n, partition)
    simple = _simple_parameters(n, partition)
    support = _transport_map(n, augmented)
    defect = support.get(partition, simple["simple_defect"])
    return {
        "size": simple["size"], "r": simple["r"], "w": simple["w"],
        "simple_defect": simple["simple_defect"],
        "transport_defect": defect,
        "defect_correction": defect - simple["simple_defect"],
        "is_selected_boundary_vertex": partition in support,
        "transport_statistic": simple["size"] - 2 * defect,
        "augmented": augmented,
    }


def transport_parameters(
    n: int, partition: Partition, augmented: bool = False
) -> dict[str, int | bool]:
    return dict(_transport_parameters(n, partition, augmented))


def triangular_support(n: int, augmented: bool = False) -> list[Partition]:
    return list(_transport_map(n, augmented))


def support_size_formula(n: int, augmented: bool = False) -> int:
    validate_order(n)
    require(type(augmented) is bool and (not augmented or n >= 5), (n, augmented))
    return (n - 1) * (n + 3) * (n - 2) // 6 + (2 if augmented else 0)


def total_vertex_formula(n: int, augmented: bool = False) -> int:
    validate_order(n)
    require(type(augmented) is bool and (not augmented or n >= 5), (n, augmented))
    return n ** 3 - 5 if augmented else n ** 3 - n ** 2 + 2


@functools.lru_cache(maxsize=None)
def _canonical_chains(n: int) -> tuple[tuple[Partition, ...], ...]:
    """Principal zero-defect chain followed by canonical layers 1,...,n-1."""
    validate_order(n)
    tail = zdl.principal_tail_chain(n - 1)
    zero = tuple(zdl.chain_from_tail(n, tail))
    chains = (zero,) + tuple(tuple(canonical_chain(n, d)) for d in range(1, n))
    require(tuple(udl.chain_from_tail(n, tail)) == chains[1],
            (n, "canonical layer one is not the principal unit chain"))
    if n >= 5:
        require(chains[2] == tuple(bt.third_chain(n)) and
                chains[3] == tuple(fs.defect_three_chain(n)),
                (n, "Round 71/72 canonical chain identities"))
    for i, left in enumerate(chains):
        for right in chains[:i]:
            require(not (set(left) & set(right)), (n, i, "canonical collision"))
    return chains


def canonical_chains(n: int) -> list[list[Partition]]:
    return [list(chain) for chain in _canonical_chains(n)]


def augmented_chains(n: int) -> list[list[Partition]]:
    """Add Round 72's second defect-two chain to the full canonical family."""
    validate_order(n)
    require(n >= 5, n)
    chains = canonical_chains(n)
    alternate = fs.alternate_defect_two_chain(n)
    for i, chain in enumerate(chains):
        require(not (set(chain) & set(alternate)), (n, i, "alternate collision"))
    chains.append(alternate)
    return chains


def _check_actual_path_edges(n: int, members: list[Partition]) -> dict:
    words = [gsp.path_from_partition(n, p) for p in members]
    for k, (parent, child) in enumerate(zip(members, members[1:])):
        require(words[k] in research.local_covers(words[k + 1]),
                (n, k, "not an actual path cover"))
        before, after = research.path_cells(words[k]), research.path_cells(words[k + 1])
        require(after < before and len(before - after) == 1 and
                research.area(words[k]) == n * n - sum(parent) and
                research.area(words[k + 1]) == n * n - sum(child),
                (n, k, "actual path geometry"))
    return {
        "path_words_in_size_increasing_order": words,
        "path_digest_sha256": _digest_json(words),
        "actual_path_saturation_checked": True,
    }


def _family_certificate(
    n: int, augmented: bool, check_actual_paths: bool
) -> dict:
    validate_order(n)
    require(type(augmented) is bool and type(check_actual_paths) is bool,
            (n, augmented, check_actual_paths))
    require(not augmented or n >= 5, n)
    chains = augmented_chains(n) if augmented else canonical_chains(n)
    defects = list(range(n)) + ([2] if augmented else [])
    N = n * n
    expected_lengths = ([N + 1] + [N - 2 * d - 1 for d in range(1, n)] +
                        ([N - 7] if augmented else []))
    require([len(chain) for chain in chains] == expected_lengths,
            (n, augmented, "family lengths"))
    terms = []
    string_records = []
    for k, (members, defect) in enumerate(zip(chains, defects)):
        assigned = [transport_parameters(n, p, augmented)["transport_defect"]
                    for p in members]
        require(set(assigned) == {defect}, (n, augmented, k, "nonconstant defect"))
        string = _string_certificate(n, members, assigned)
        require(string["target_string_compatible"], (n, augmented, k, string))
        expected_entry = 0 if k == 0 else (6 if augmented and k == n else 2 * defect + 1)
        expected_end = N if k == 0 else (N - 2 if augmented and k == n else N - 1)
        require((string["entry_size"], string["end_size"]) ==
                (expected_entry, expected_end), (n, augmented, k, string))
        terms.extend(string["terms"])
        string_records.append({
            "defect": defect,
            "entry_size": string["entry_size"], "end_size": string["end_size"],
            "length": string["length"],
            "chain_digest_sha256": _digest_json(members),
        })
    counts = collections.Counter(map(tuple, terms))
    maximum = 2 if augmented else 1
    require(len(terms) == total_vertex_formula(n, augmented) and
            max(counts.values()) == maximum and
            all(count <= maximum for count in counts.values()),
            (n, augmented, "family aggregate"))
    for i, left in enumerate(chains):
        for right in chains[:i]:
            require(not (set(left) & set(right)), (n, augmented, i, "partition collision"))
    complete_path_cover = (not augmented and n <= 3)
    require((len(terms) == math.comb(2 * n, n)) == complete_path_cover,
            (n, augmented, "complete path cover scope"))
    result = {
        "n": n, "augmented": augmented,
        "chain_count": len(chains),
        "defects_with_alternate_last": defects,
        "vertex_counts": expected_lengths,
        "total_vertex_count": len(terms),
        "support_size": support_size_formula(n, augmented),
        "string_records": string_records,
        "joint_term_multiplicities": [
            [list(term), count] for term, count in sorted(counts.items())
        ],
        "joint_term_digest_sha256": _digest_json(terms),
        "maximum_term_multiplicity": maximum,
        "partition_chains_pairwise_disjoint": True,
        "actual_path_chains_pairwise_disjoint": True,
        "covers_every_path": complete_path_cover,
        "complete_target_decomposition_claimed": False,
        "all_constructed_strings_claimed_forced": False,
    }
    if check_actual_paths:
        word_sets = []
        path_digests = []
        for k, members in enumerate(chains):
            checked = _check_actual_path_edges(n, members)
            words = set(checked["path_words_in_size_increasing_order"])
            require(len(words) == len(members), (n, augmented, k, "within-chain collision"))
            for previous in word_sets:
                require(not (words & previous), (n, augmented, k, "path collision"))
            word_sets.append(words)
            path_digests.append(checked["path_digest_sha256"])
        result["actual_path_digests_sha256"] = path_digests
        result["actual_path_saturation_checked"] = True
    else:
        result["actual_path_saturation_checked"] = False
    return result


def canonical_family_certificate(n: int, check_actual_paths: bool = True) -> dict:
    return _family_certificate(n, False, check_actual_paths)


def augmented_family_certificate(n: int, check_actual_paths: bool = True) -> dict:
    return _family_certificate(n, True, check_actual_paths)


def minimal_transport_certificate(n: int) -> dict:
    """Sharp support bounds for the canonical and augmented disjoint families."""
    validate_order(n)
    support = triangular_support(n)
    corrections = [transport_parameters(n, p)["defect_correction"] for p in support]
    expected = [correction for d in range(2, n)
                for correction in ([*range(1, d + 1)] + [d] * (d * (d - 1) // 2 - 1))]
    require(corrections == expected and len(support) == support_size_formula(n),
            (n, corrections, expected))
    result = {
        "n": n,
        "canonical_lower_bound": support_size_formula(n),
        "canonical_selected_support_size": len(support),
        "canonical_selected_support": [list(p) for p in support],
        "canonical_corrections": corrections,
        "canonical_selected_support_attains_lower_bound": True,
        "support_locations_or_chains_unique": False,
        "lower_bound_reason": "at deficiency j, every disjoint layer d with T_d>j needs a modified size-N-j vertex",
    }
    if n >= 5:
        augmented = triangular_support(n, True)
        require(len(augmented) == len(support) + 2 and
                len(augmented) == support_size_formula(n, True), (n, "augmented minimum"))
        result.update({
            "augmented_lower_bound": support_size_formula(n, True),
            "augmented_selected_support_size": len(augmented),
            "augmented_additional_support": [
                list(p) for p in fs.alternate_defect_two_boundary(n)
            ],
            "augmented_selected_support_attains_lower_bound": True,
            "augmented_additional_lower_bound_reason": "canonical layer two already occupies the unique unmodified size-N-3 vertex; a disjoint alternate chain must modify sizes N-3 and N-2",
        })
    return result


def exhaustive_support_regression(max_n: int = 8) -> dict:
    """Exhaust every fitted vertex, independently of the selected chains."""
    require(type(max_n) is int and 2 <= max_n <= 8, max_n)
    orders = []
    for n in range(2, max_n + 1):
        canonical_differences = []
        augmented_differences = []
        full_terms = collections.Counter()
        for partition in zdl.fitted_with_zero(n):
            row = transport_parameters(n, partition)
            if row["defect_correction"]:
                canonical_differences.append(partition)
            if n >= 5:
                other = transport_parameters(n, partition, True)
                if other["defect_correction"]:
                    augmented_differences.append(partition)
            full_terms[(n * n - sum(partition), row["transport_statistic"])] += 1
        require(set(canonical_differences) == set(triangular_support(n)),
                (n, "canonical exhaustive support"))
        if n >= 5:
            require(set(augmented_differences) == set(triangular_support(n, True)),
                    (n, "augmented exhaustive support"))
        orders.append({
            "n": n,
            "fitted_vertices_exhausted": len(zdl.fitted_with_zero(n)),
            "canonical_difference_count": len(canonical_differences),
            "augmented_difference_count": len(augmented_differences) if n >= 5 else None,
            "canonical_differences_exact": True,
            "augmented_differences_exact": n >= 5,
            "global_statistic_term_digest_sha256": _digest_json(sorted(
                [list(term), count] for term, count in full_terms.items()
            )),
        })
    return {
        "orders": orders, "orders_checked": [2, max_n],
        "fitted_vertices_exhausted": sum(row["fitted_vertices_exhausted"] for row in orders),
        "all_supports_exact": True,
    }


def formula_order_certificate(n: int) -> dict:
    """Pure closed-form replay; detailed orders retain all generic path checks."""
    validate_order(n)
    N = n * n
    lengths = [N + 1] + [N - 2 * d - 1 for d in range(1, n)]
    require(sum(lengths) == total_vertex_formula(n), (n, "length sum"))
    support_terms = [d * (d + 1) // 2 - 1 for d in range(1, n)]
    require(sum(support_terms) == support_size_formula(n), (n, "support sum"))
    terms = [[N - k, k] for k in range(N + 1)]
    terms.extend([[N - k, k - 2 * d]
                  for d in range(1, n) for k in range(2 * d + 1, N)])
    counts = collections.Counter(map(tuple, terms))
    require(len(terms) == total_vertex_formula(n) and
            len(counts) == len(terms), (n, "canonical unique terms"))
    require((len(terms) == math.comb(2 * n, n)) == (n <= 3),
            (n, "path-cover formula"))
    result = {
        "n": n,
        "canonical_chain_count": n,
        "canonical_chain_lengths": lengths,
        "canonical_vertex_count": len(terms),
        "canonical_support_size": sum(support_terms),
        "canonical_maximum_term_multiplicity": 1,
        "canonical_joint_term_digest_sha256": _digest_json(terms),
        "canonical_complete_path_cover": n <= 3,
        "canonical_complete_target_decomposition_claimed": False,
        "minimum_lower_bound_attained": True,
        "formula_disjointness_reason": "Section 79 interior-length and saturated-prefix arguments",
    }
    if n >= 5:
        alternate_terms = [[N - k, k - 4] for k in range(6, N - 1)]
        augmented_counts = counts + collections.Counter(map(tuple, alternate_terms))
        require(len(terms) + len(alternate_terms) == total_vertex_formula(n, True) and
                max(augmented_counts.values()) == 2 and
                support_size_formula(n, True) == support_size_formula(n) + 2,
                (n, "augmented formulas"))
        result.update({
            "augmented_chain_count": n + 1,
            "augmented_vertex_count": total_vertex_formula(n, True),
            "augmented_support_size": support_size_formula(n, True),
            "augmented_maximum_term_multiplicity": 2,
            "augmented_joint_term_digest_sha256": _digest_json(terms + alternate_terms),
            "known_forced_layers_by_current_certificates": (
                [0, 1, 2, 3] + ["alternate_defect_two"] if n % 2 else [0, 1, 2]
            ),
            "deeper_layers_or_even_order_new_strings_claimed_forced": False,
        })
    return result


def build_analysis(max_n: int = 8, formula_max_n: int = 60) -> dict:
    """Build the deterministic, target-free Round-73 formal witness."""
    require(type(max_n) is int and 2 <= max_n <= 8, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 100,
            (max_n, formula_max_n))
    detailed = []
    for n in range(2, max_n + 1):
        row = {
            "n": n,
            "minimum": minimal_transport_certificate(n),
            "canonical": canonical_family_certificate(n, check_actual_paths=True),
        }
        if n >= 5:
            row["augmented"] = augmented_family_certificate(n, check_actual_paths=True)
        detailed.append(row)
    formulas = [formula_order_certificate(n)
                for n in range(max_n + 1, formula_max_n + 1)]
    regression = exhaustive_support_regression(max_n)
    return {
        "metadata": {
            "witness_kind": "triangular-layer-transport-round73-v1",
            "round": 73, "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/全亏量层三角运输.md",
            "canonical_chain_count": "n",
            "augmented_chain_count_for_n_at_least_five": "n+1",
            "canonical_total_vertices": "n^3-n^2+2",
            "augmented_total_vertices": "n^3-5",
            "canonical_minimum_support": "C(n+1,3)-(n-1)",
            "augmented_minimum_support": "C(n+1,3)-(n-1)+2",
            "canonical_complete_path_cover_only_at_orders": [2, 3],
            "global_transport_matches_saved_target_only_after_separate_audit": True,
            "global_transport_order_four_failure_recorded_in_separate_audit": True,
            "all_deeper_strings_claimed_forced": False,
            "even_order_fourth_row_forcedness_claimed": False,
            "simple_candidate_global_exclusion_withdrawn": False,
            "naturalness_proved": False,
            "complete_arbitrary_order_target_decomposition_constructed": False,
            "C002_proved": False, "C002_disproved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
        "generation": {
            "detailed_actual_path_orders": [2, max_n],
            "additional_formula_orders": [max_n + 1, formula_max_n],
            "exhaustive_support_orders": [2, max_n],
            "scope": "canonical n-chain family for n>=2; augmented (n+1)-chain family for n>=5",
            "target_audit_is_separate": True,
        },
        "general_formulas": {
            "entry": "(d+1,d), size 2d+1",
            "interior_end": "E_{n,d}, size N-T_d",
            "boundary_steps": "d first-row, d-1 second-row, ..., 2 in row d-1",
            "final_endpoint": "delta_n with one cell removed in row d",
            "canonical_chain": "qt[N-2d-1], length N-2d-1",
            "canonical_joint": "[N+1]+sum_{d=1}^{n-1}qt[N-2d-1]",
            "augmented_addition": "(qt)^2[N-7], using Round-72 alternate defect-two chain",
            "canonical_support": "sum_{d=1}^{n-1}(T_d-1)=C(n+1,3)-(n-1)",
            "augmented_support": "canonical support plus A_n,B_n",
            "global_failure": "separate saved-target audit: exact at n=2,3; aggregate failure begins at n=4",
        },
        "detailed_orders": detailed,
        "additional_formula_orders": formulas,
        "exhaustive_support_regression": regression,
        "summary": {
            "detailed_orders_checked": [2, max_n],
            "formula_orders_checked": [2, formula_max_n],
            "fitted_vertices_exhausted": regression["fitted_vertices_exhausted"],
            "canonical_chain_count_at_maximum_order": max_n,
            "augmented_chain_count_at_maximum_order": max_n + 1 if max_n >= 5 else None,
            "canonical_total_vertices_at_maximum_order": total_vertex_formula(max_n),
            "augmented_total_vertices_at_maximum_order": (
                total_vertex_formula(max_n, True) if max_n >= 5 else None
            ),
            "canonical_minimum_support_at_maximum_order": support_size_formula(max_n),
            "augmented_minimum_support_at_maximum_order": (
                support_size_formula(max_n, True) if max_n >= 5 else None
            ),
            "canonical_chains_pairwise_disjoint": True,
            "augmented_chains_pairwise_disjoint": True,
            "canonical_complete_path_cover_at_orders": [2, 3],
            "global_statistic_is_not_a_general_partner": True,
            "complete_target_string_decomposition": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def target_audit(max_n: int = 6) -> dict:
    """Separate saved-target audit; never called by build_analysis or verify_witness."""
    require(type(max_n) is int and 2 <= max_n <= 9, max_n)
    targets = research.load_targets(ROOT / "data/polynomials.json")
    orders = []
    for n in range(2, max_n + 1):
        target = targets[n]
        canonical = collections.Counter()
        augmented = collections.Counter()
        full = collections.Counter()
        for chain, defect in zip(canonical_chains(n), range(n)):
            for partition in chain:
                canonical[(n * n - sum(partition), sum(partition) - 2 * defect)] += 1
        augmented.update(canonical)
        if n >= 5:
            for partition in fs.alternate_defect_two_chain(n):
                augmented[(n * n - sum(partition), sum(partition) - 4)] += 1
        for partition in zdl.fitted_with_zero(n):
            defect = transport_parameters(n, partition)["transport_defect"]
            full[(n * n - sum(partition), sum(partition) - 2 * defect)] += 1
        row = {
            "n": n,
            "saved_target_source": "direct_record" if n <= 6 else "conditional_SL2_completion",
            "canonical_equals_saved_target": canonical == target,
            "canonical_contained_in_saved_target": not bool(canonical - target),
            "canonical_missing_coefficient_mass": sum((target - canonical).values()),
            "canonical_extra_coefficient_mass": sum((canonical - target).values()),
            "augmented_contained_in_saved_target": not bool(augmented - target),
            "augmented_missing_coefficient_mass": sum((target - augmented).values()),
            "augmented_extra_coefficient_mass": sum((augmented - target).values()),
            "global_transport_equals_saved_target": full == target,
            "global_transport_missing_coefficient_mass": sum((target - full).values()),
            "global_transport_extra_coefficient_mass": sum((full - target).values()),
        }
        if n >= 4:
            row["representative_aggregate_term_comparisons"] = {
                "term_area_2_s_12": {"transport": full[(2, 12)], "saved_target": target[(2, 12)]},
                "term_area_2_s_6": {"transport": full[(2, 6)], "saved_target": target[(2, 6)]},
            }
        orders.append(row)
    require(all(row["canonical_contained_in_saved_target"] for row in orders), "canonical audit")
    require([row["n"] for row in orders if row["canonical_equals_saved_target"]] ==
            [2, 3], "complete saved-target orders")
    require(all(not row["global_transport_equals_saved_target"]
                for row in orders if row["n"] >= 4), "global failure scope")
    return {
        "audit_reads_saved_target": True,
        "orders": orders,
        "canonical_complete_saved_target_orders": [2, 3],
        "global_failure_begins_at_order": 4,
        "order_four_example": {
            "(area,s)=(2,12)": {"transport": 2, "saved_target": 1},
            "(area,s)=(2,6)": {"transport": 0, "saved_target": 1},
        },
        "conditional_source_orders": list(range(7, max_n + 1)),
        "independent_target_recomputation_claimed": False,
        "arbitrary_order_target_claimed": False,
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("detailed_actual_path_orders", [None, None])[1]
    formula_maximum = generation.get("additional_formula_orders", [None, None])[1]
    rebuilt = build_analysis(maximum, formula_maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--formula-max-n", type=int, default=60)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--target-audit", action="store_true")
    parser.add_argument("--audit-max-n", type=int, default=6)
    args = parser.parse_args()
    if args.target_audit:
        print(json.dumps(target_audit(args.audit_max_n), ensure_ascii=False, indent=2))
        return
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.max_n, args.formula_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
