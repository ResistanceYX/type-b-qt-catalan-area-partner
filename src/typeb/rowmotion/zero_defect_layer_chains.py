#!/usr/bin/env python3
"""Round 68: the simple zero-defect layer and its longest-string chains.

For d_sim=min(r,w), the zero-defect vertices are exactly the one-row trunk and
all partitions with full first part 2n-1.  Deleting that fixed part identifies
the latter with the COMPLETE one-cell cover graph of D_{n-1}.  Every maximal
chain of that lower-order graph extends the trunk to an actual saturated chain
realizing [n^2+1]_{q,t}; for n>=2 it uses (n-1)^2 Round-66 cross-chain edges.

Addition-time labels identify the lower-order chains with standard shifted
Young tableaux of shape (2m-1,2m-3,...,1).  Their number is evaluated by the
external Schur shifted product formula (also proved by Thrall), not claimed as
a new result.  All full chains share the trunk, so this is not a disjoint or
complete target decomposition.  Builds and verifiers read no target and call
no solver; finite enumeration only regresses the arbitrary-order proofs.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path

from typeb.chains import principal_chains as pc
from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import explicit_chain_statistics as ecs
from typeb.rowmotion import global_first_part_chains as gfc
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import half_poset_extension as hpe

Partition = tuple[int, ...]
Tableau = tuple[tuple[int, ...], ...]
VerificationError = dpr.VerificationError
require = dpr.require


def validate_order(n: int) -> None:
    dpr.validate_order(n)


def validate_staircase_order(m: int) -> None:
    require(type(m) is int and m >= 0, m)


def fitted_with_zero(m: int) -> list[Partition]:
    """D_m, including the one-element D_0 not accepted by older modules."""
    validate_staircase_order(m)
    return [()] if m == 0 else gsp.fitted_strict_partitions(m)


def staircase_with_zero(m: int) -> Partition:
    validate_staircase_order(m)
    return () if m == 0 else gsp.staircase(m)


def lower_covers(m: int, partition: Partition) -> list[Partition]:
    """All one-cell covers in D_m, with the empty D_0 convention."""
    validate_staircase_order(m)
    if m == 0:
        require(partition == (), (m, partition))
        return []
    return dpr.one_cell_covers(m, partition)


def cover_count(m: int) -> int:
    """The proved total cover count m/2*binomial(2m,m), with C_0=0."""
    validate_staircase_order(m)
    value = m * math.comb(2 * m, m)
    require(value % 2 == 0, (m, "odd cover numerator"))
    return value // 2


def shifted_product_count(m: int) -> int:
    """Evaluate Schur's formula for (2m-1,2m-3,...,1), exactly."""
    validate_staircase_order(m)
    value = Fraction(math.factorial(m * m), 1)
    for i in range(1, m + 1):
        value /= math.factorial(2 * m - 2 * i + 1)
    for i in range(1, m + 1):
        for j in range(i + 1, m + 1):
            value *= Fraction(j - i, 2 * m - i - j + 1)
    require(value.denominator == 1, (m, value, "nonintegral tableau formula"))
    return value.numerator


def prepend_full_first(n: int, tail: Partition) -> Partition:
    """F_n(tau)=(2n-1,tau), with tau fitted in D_{n-1}."""
    validate_order(n)
    gfc.validate_tail(n, tail)
    partition = (2 * n - 1,) + tail
    dpr.validate_fitted(n, partition)
    return partition


def zero_vertices(n: int) -> list[Partition]:
    """Generate A_n union B_n directly, not by filtering the saved witness."""
    validate_order(n)
    one_row = [()] + [(part,) for part in range(1, 2 * n)]
    full_first = [prepend_full_first(n, tail)
                  for tail in fitted_with_zero(n - 1)]
    merged = sorted(set(one_row) | set(full_first), key=lambda p: (sum(p), p))
    expected = 2 * n + math.comb(2 * n - 2, n - 1) - 1
    require(len(merged) == expected, (n, len(merged), expected))
    require(sum(len(p) <= 1 for p in merged) == 2 * n, (n, "one-row count"))
    require(sum(bool(p) and p[0] == 2 * n - 1 for p in merged) ==
            len(full_first), (n, "full-first count"))
    require(len(set(one_row) & set(full_first)) == 1, (n, "intersection"))
    for partition in merged:
        row = dpr.defect_parameters(n, partition)
        require(row["simple_defect"] == 0 and
                (len(partition) <= 1 or partition[0] == 2 * n - 1),
                (n, partition, row, "zero classification"))
    return merged


def _digest_json(value: object) -> str:
    packed = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(packed.encode()).hexdigest()


def zero_graph(n: int) -> dict:
    """Build and fully check the induced zero-defect preserving cover graph."""
    validate_order(n)
    N = n * n
    full = 2 * n - 1
    vertices = zero_vertices(n)
    vertex_set = set(vertices)
    source, sink = (), gsp.staircase(n)
    trunk = [()] + [(part,) for part in range(1, 2 * n)]
    adjacency: dict[Partition, list[Partition]] = collections.defaultdict(list)
    edges = []
    trunk_pairs = set()
    full_region_pairs = set()
    for parent in vertices:
        for child in dpr.one_cell_covers(n, parent):
            if child not in vertex_set:
                continue
            transition = dpr.simple_transition(n, parent, child)
            require(transition["same_defect"] and
                    transition["defect_delta"] == 0 and
                    transition["statistic_delta"] == 1,
                    (n, parent, child, "nonpreserving induced edge"))
            if len(child) <= 1:
                require(len(parent) <= 1 and child[0] == (parent[0] if parent else 0) + 1,
                        (n, parent, child, "unexpected trunk edge"))
                region = "one_row_trunk"
                trunk_pairs.add((parent, child))
            else:
                require(parent and child and parent[0] == child[0] == full,
                        (n, parent, child, "unexpected full-first edge"))
                require(child[1:] in lower_covers(n - 1, parent[1:]),
                        (n, parent, child, "tail cover mismatch"))
                region = "full_first_row"
                full_region_pairs.add((parent, child))
            adjacency[parent].append(child)
            edges.append({
                "parent": list(parent),
                "child": list(child),
                "kind": transition["kind"],
                "region": region,
                "crosses_round66_chains": transition["crosses_round66_chains"],
            })
    expected_trunk = set(zip(trunk, trunk[1:]))
    expected_full_region = {
        (prepend_full_first(n, tail), prepend_full_first(n, child))
        for tail in fitted_with_zero(n - 1)
        for child in lower_covers(n - 1, tail)
    }
    require(trunk_pairs == expected_trunk, (n, "trunk omission or extra edge"))
    require(full_region_pairs == expected_full_region,
            (n, "lower-order cover graph is not reproduced exactly"))
    require(len(edges) == len(trunk_pairs) + len(full_region_pairs),
            (n, "edge regions overlap or omit an edge"))
    if n >= 2:
        require(((full,), (full, 1)) in full_region_pairs, (n, "unique bridge"))
    else:
        require(not full_region_pairs, (n, "D_0 must have no cover"))
    require(all(edge["region"] == "one_row_trunk" or
                edge["crosses_round66_chains"] for edge in edges),
            (n, "a nontrunk edge failed to cross first-part chains"))

    forward = {partition: 0 for partition in vertices}
    forward[source] = 1
    for parent in sorted(vertices, key=lambda p: (sum(p), p)):
        for child in adjacency[parent]:
            forward[child] += forward[parent]
    backward = {partition: 0 for partition in vertices}
    backward[sink] = 1
    for parent in sorted(vertices, key=lambda p: (sum(p), p), reverse=True):
        if parent != sink:
            backward[parent] = sum(backward[child] for child in adjacency[parent])
    chain_count = forward[sink]
    require(chain_count == backward[source], (n, "source/sink DP mismatch"))
    require(chain_count == shifted_product_count(n - 1),
            (n, chain_count, shifted_product_count(n - 1), "product count"))
    require(all(forward[p] > 0 and backward[p] > 0 for p in vertices),
            (n, "a zero-defect vertex lies on no complete source-sink chain"))
    require(len(edges) == 2 * n - 1 + cover_count(n - 1),
            (n, len(edges), "edge formula"))
    return {
        "n": n,
        "vertex_count": len(vertices),
        "expected_vertex_count": 2 * n + math.comb(2 * n - 2, n - 1) - 1,
        "one_row_vertex_count": 2 * n,
        "full_first_row_vertex_count": math.comb(2 * n - 2, n - 1),
        "intersection_vertex_count": 1,
        "vertices": [list(partition) for partition in vertices],
        "vertex_digest_sha256": _digest_json(vertices),
        "edge_count": len(edges),
        "expected_edge_count": 2 * n - 1 + cover_count(n - 1),
        "one_row_trunk_edge_count": len(trunk_pairs),
        "full_first_row_cover_edge_count": len(full_region_pairs),
        "cross_chain_edge_count": sum(edge["crosses_round66_chains"] for edge in edges),
        "unique_trunk_to_full_first_bridge": (
            {"parent": [full], "child": [full, 1],
             "already_counted_in_lower_order_covers": True}
            if n >= 2 else None
        ),
        "lower_order_complete_cover_graph_isomorphism_checked": True,
        "edges": edges,
        "edge_digest_sha256": _digest_json(edges),
        "source": [],
        "sink": list(sink),
        "source_sink_chain_count": chain_count,
        "expected_chain_count_from_shifted_product": shifted_product_count(n - 1),
        "every_vertex_lies_on_a_complete_source_sink_chain": True,
        "every_complete_chain_has_vertices": N + 1,
        "all_complete_chains_share_one_row_trunk": True,
        "shared_trunk_vertices": [list(partition) for partition in trunk],
        "complete_chain_count_is_not_a_disjoint_chain_multiplicity": True,
    }


def validate_tail_chain(m: int, members: list[Partition]) -> None:
    """Validate a complete empty-to-delta_m saturated chain independently of Z_n."""
    validate_staircase_order(m)
    require(type(members) is list and len(members) == m * m + 1,
            (m, "tail chain length"))
    require(members[0] == () and members[-1] == staircase_with_zero(m),
            (m, "tail chain endpoints"))
    for k, partition in enumerate(members):
        require(type(partition) is tuple and sum(partition) == k,
                (m, k, partition, "tail rank"))
        if m == 0:
            require(partition == (), (m, partition))
        else:
            dpr.validate_fitted(m, partition)
    for parent, child in zip(members, members[1:]):
        require(child in lower_covers(m, parent), (m, parent, child, "tail cover"))


def principal_tail_chain(m: int) -> list[Partition]:
    """Complete rows 1,...,m in order; this is the tail selected by P_{m+1}."""
    validate_staircase_order(m)
    members: list[Partition] = [()]
    prefix: list[int] = []
    for row in range(m):
        bound = 2 * m - 1 - 2 * row
        for part in range(1, bound + 1):
            if len(prefix) == row:
                prefix.append(part)
            else:
                require(len(prefix) == row + 1, (m, row, prefix))
                prefix[row] = part
            members.append(tuple(prefix))
    validate_tail_chain(m, members)
    return members


def chain_from_tail(n: int, tail_chain: list[Partition]) -> list[Partition]:
    """Prepend the one-row trunk, writing the shared bridge vertex only once."""
    validate_order(n)
    validate_tail_chain(n - 1, tail_chain)
    trunk = [()] + [(part,) for part in range(1, 2 * n)]
    full_region = [prepend_full_first(n, tail) for tail in tail_chain]
    require(full_region[0] == trunk[-1], (n, "shared trunk/full-first vertex"))
    members = trunk + full_region[1:]
    require(len(members) == n * n + 1 and members[-1] == gsp.staircase(n),
            (n, "full chain length or endpoint"))
    return members


def longest_chain_certificate(n: int, tail_chain: list[Partition],
                              check_actual_paths: bool = True) -> dict:
    """Check one complete source-sink chain as an actual longest-string path chain."""
    validate_order(n)
    require(type(check_actual_paths) is bool, check_actual_paths)
    members = chain_from_tail(n, tail_chain)
    N = n * n
    require(all(dpr.defect_parameters(n, p)["simple_defect"] == 0 for p in members),
            (n, "nonzero defect on constructed chain"))
    string = dpr.string_defect_certificate(n, members, [0] * len(members))
    require(string["target_string_compatible"] and string["bottom_area_m"] == 0 and
            string["actual_area_statistic_terms"] == [[N - k, k] for k in range(N + 1)],
            (n, "longest-string criterion"))
    words = [gsp.path_from_partition(n, partition) for partition in members]
    cross_chain_edges = 0
    for k, (parent, child) in enumerate(zip(members, members[1:])):
        kind = dpr.cover_kind(n, parent, child)
        cross_chain_edges += kind["crosses_round66_chains"]
        if check_actual_paths:
            require(research.area(words[k]) == N - k and
                    research.area(words[k + 1]) == N - k - 1,
                    (n, k, "path area order"))
            require(words[k] in research.local_covers(words[k + 1]),
                    (n, k, words[k + 1], words[k], "not an actual area cover"))
            before = research.path_cells(words[k])
            after = research.path_cells(words[k + 1])
            require(after < before and len(before - after) == 1,
                    (n, k, "actual root ideal does not lose one cell"))
    require(cross_chain_edges == (n - 1) ** 2,
            (n, cross_chain_edges, "cross-chain edge count"))
    return {
        "n": n,
        "tail_chain": [list(partition) for partition in tail_chain],
        "partition_chain_in_size_increasing_order": [list(p) for p in members],
        "vertex_count": N + 1,
        "all_simple_defects_are_zero": True,
        "area_statistic_terms_in_size_increasing_order": [[N - k, k] for k in range(N + 1)],
        "target_form_longest_string": "[n^2+1]_{q,t}",
        "general_string_criterion_compatible": True,
        "actual_path_saturation_checked": check_actual_paths,
        "path_words_in_area_increasing_order": list(reversed(words)),
        "actual_path_chain_digest_sha256": _digest_json(list(reversed(words))),
        "cross_chain_edge_count": cross_chain_edges,
        "is_actual_cross_chain_longest_string_realization": n >= 2,
        "complete_target_decomposition_claimed": False,
    }


def _validate_tableau(m: int, tableau: Tableau) -> None:
    validate_staircase_order(m)
    shape = staircase_with_zero(m)
    require(type(tableau) is tuple and len(tableau) == len(shape) and
            all(type(row) is tuple for row in tableau), (m, "tableau outer shape"))
    require(tuple(len(row) for row in tableau) == shape, (m, tableau, "tableau shape"))
    entries = [entry for row in tableau for entry in row]
    require(all(type(entry) is int for entry in entries) and
            sorted(entries) == list(range(1, m * m + 1)),
            (m, "tableau entries are not 1,...,m^2"))
    for row in tableau:
        require(all(left < right for left, right in zip(row, row[1:])),
                (m, tableau, "row is not increasing"))
    for row_index, row in enumerate(tableau[:-1]):
        for offset, entry in enumerate(row):
            cell_column = row_index + offset
            below_offset = cell_column - (row_index + 1)
            if 0 <= below_offset < len(tableau[row_index + 1]):
                require(entry < tableau[row_index + 1][below_offset],
                        (m, row_index, cell_column, "column is not increasing"))


def chain_to_tableau(m: int, members: list[Partition]) -> Tableau:
    """Label each newly added shifted cell by its addition time."""
    validate_tail_chain(m, members)
    shape = staircase_with_zero(m)
    labels: list[list[int | None]] = [[None] * part for part in shape]
    for step, (parent, child) in enumerate(zip(members, members[1:]), start=1):
        added = elo.shifted_cells(child) - elo.shifted_cells(parent)
        require(len(added) == 1, (m, step, parent, child, added))
        row, column = next(iter(added))
        offset = column - row
        require(0 <= row < len(labels) and 0 <= offset < len(labels[row]) and
                labels[row][offset] is None, (m, step, row, column, "bad added cell"))
        labels[row][offset] = step
    converted = []
    for row in labels:
        converted_row = []
        for entry in row:
            require(type(entry) is int, (m, "unfilled or noninteger cell"))
            converted_row.append(entry)
        converted.append(tuple(converted_row))
    tableau = tuple(converted)
    _validate_tableau(m, tableau)
    require(tableau_to_chain(m, tableau) == members, (m, "chain-tableau inverse"))
    return tableau


def tableau_to_chain(m: int, tableau: Tableau) -> list[Partition]:
    """Invert addition-time labels by taking every initial label ideal."""
    _validate_tableau(m, tableau)
    positions = {entry: (row, offset)
                 for row, values in enumerate(tableau)
                 for offset, entry in enumerate(values)}
    members: list[Partition] = []
    for size in range(m * m + 1):
        lengths = []
        for row, values in enumerate(tableau):
            length = sum(entry <= size for entry in values)
            lengths.append(length)
        while lengths and lengths[-1] == 0:
            lengths.pop()
        partition = tuple(lengths)
        require(all(entry in positions for values in tableau for entry in values),
                (m, "missing entry position"))
        if m == 0:
            require(partition == (), (m, partition))
        else:
            dpr.validate_fitted(m, partition)
        require(sum(partition) == size, (m, size, partition, "nonideal prefix"))
        members.append(partition)
    validate_tail_chain(m, members)
    return members


def tableau_regression(max_m: int = 4) -> dict:
    """Exhaust chains and tableaux only through m=4 (24024 at the last order)."""
    require(type(max_m) is int and 0 <= max_m <= 4, max_m)
    orders = []
    for m in range(max_m + 1):
        target = staircase_with_zero(m)
        seen: set[Tableau] = set()
        digest = hashlib.sha256()
        chain_count = 0

        def visit(members: list[Partition]) -> None:
            nonlocal chain_count
            if members[-1] == target:
                tableau = chain_to_tableau(m, members)
                require(tableau not in seen, (m, "two chains gave one tableau"))
                seen.add(tableau)
                digest.update(json.dumps(tableau, separators=(",", ":")).encode())
                chain_count += 1
                return
            for child in lower_covers(m, members[-1]):
                visit(members + [child])

        visit([()])
        require(chain_count == len(seen) == shifted_product_count(m),
                (m, chain_count, len(seen), shifted_product_count(m)))
        orders.append({
            "m": m,
            "corresponding_original_order_n": m + 1,
            "shape": list(target),
            "complete_tail_chains_enumerated": chain_count,
            "distinct_standard_shifted_tableaux": len(seen),
            "product_formula_count": shifted_product_count(m),
            "chain_tableau_bijection_and_inverse_checked_for_every_chain": True,
            "tableau_digest_sha256": digest.hexdigest(),
        })
    return {
        "orders": orders,
        "exhaustive_orders": [0, max_m],
        "larger_orders_use_dynamic_programming_not_chain_enumeration": True,
        "external_product_formula_is_not_a_new_project_theorem": True,
    }


def named_chain_control(n: int) -> dict:
    """Locate P_n inside the family and exhibit H_n's proved nonmember vertex."""
    require(type(n) is int and n >= 3, n)
    N = n * n
    principal_words = pc.principal_chain(n)
    ecs.validate_longest_chain(n, principal_words, "P_n")
    principal_by_area = [gsp.root_filter_partition(n, word) for word in principal_words]
    principal_by_size = list(reversed(principal_by_area))
    tail = principal_tail_chain(n - 1)
    constructed = chain_from_tail(n, tail)
    require(principal_by_size == constructed, (n, "P_n is not the principal tail chain"))
    require(all(dpr.defect_parameters(n, p)["simple_defect"] == 0
                for p in principal_by_size), (n, "P_n nonzero defect"))
    require(principal_by_size[:2 * n] ==
            [()] + [(part,) for part in range(1, 2 * n)],
            (n, "P_n does not contain the common trunk"))

    half_words = hpe.half_poset_chain(n)
    ecs.validate_longest_chain(n, half_words, "H_n")
    failure = ecs.prefix_partition(n, n - 1)
    require(gsp.root_filter_partition(n, half_words[n - 1]) == failure,
            (n, "H_n first-failure coordinate"))
    failure_defect = dpr.defect_parameters(n, failure)["simple_defect"]
    require(failure_defect == 1, (n, failure, failure_defect))
    return {
        "n": n,
        "P_reversed_is_in_zero_defect_source_sink_family": True,
        "P_matches_principal_tail_chain_exactly": True,
        "P_vertex_count": N + 1,
        "P_actual_path_chain_digest_sha256": _digest_json(principal_words),
        "H_is_in_zero_defect_source_sink_family": False,
        "H_first_nonmember_area": n - 1,
        "H_first_nonmember_partition": list(failure),
        "H_simple_defect_there": failure_defect,
        "this_does_not_override_correct_partner_endpoint_rigidity": True,
        "P_membership_does_not_rehabilitate_simple_globally": True,
    }


def build_analysis(max_n: int = 7, tableau_max_m: int = 4) -> dict:
    """Build the deterministic target-free Round-68 witness."""
    require(type(max_n) is int and 3 <= max_n <= 7, max_n)
    require(type(tableau_max_m) is int and 0 <= tableau_max_m <= 4, tableau_max_m)
    graphs = [zero_graph(n) for n in range(1, max_n + 1)]
    canonical = [longest_chain_certificate(n, principal_tail_chain(n - 1))
                 for n in range(1, max_n + 1)]
    controls = [named_chain_control(n) for n in range(3, max_n + 1)]
    tableaux = tableau_regression(tableau_max_m)
    product_values = [{"m": m, "shape": list(staircase_with_zero(m)),
                       "count": shifted_product_count(m)}
                      for m in range(9)]
    require([row["source_sink_chain_count"] for row in graphs] ==
            [shifted_product_count(n - 1) for n in range(1, max_n + 1)],
            "graph/product count mismatch")
    require(all(row["cross_chain_edge_count"] == (row["n"] - 1) ** 2
                for row in canonical), "canonical cross-chain counts")
    return {
        "metadata": {
            "witness_kind": "zero-defect-layer-chains-round68-v1",
            "round": 68,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/零亏量定层图与最长弦.md",
            "zero_vertex_classification_proved": True,
            "lower_order_complete_cover_graph_isomorphism_proved": True,
            "all_source_sink_longest_string_realizations_proved": True,
            "actual_cross_chain_longest_string_realization_for_every_n_at_least_2": True,
            "chain_to_standard_shifted_tableau_bijection_proved": True,
            "external_counting_theorem": "Schur shifted product formula; Thrall gave another proof",
            "external_product_formula_newly_proved_in_this_project": False,
            "all_full_chains_share_the_one_row_trunk": True,
            "simultaneous_vertex_disjoint_selection_of_all_full_chains_constructed": False,
            "complete_target_string_decomposition_constructed": False,
            "simple_candidate_global_exclusion_withdrawn": False,
            "C002_proved": False,
            "C002_disproved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
        "generation": {
            "graph_orders": [1, max_n],
            "canonical_actual_path_chain_orders": [1, max_n],
            "named_P_H_control_orders": [3, max_n],
            "exhaustive_chain_tableau_orders_m": [0, tableau_max_m],
            "product_formula_evaluation_orders_m": [0, 8],
        },
        "general_formulas": {
            "zero_vertices": "Z_n=A_n union B_n; A_n one-row, B_n=(2n-1,tau), tau in D_{n-1}",
            "vertex_count": "2n+binomial(2n-2,n-1)-1",
            "edge_count": "2n-1+(n-1)/2*binomial(2n-2,n-1)",
            "full_first_region": "deleting the fixed first row is the COMPLETE cover graph of D_{n-1}",
            "source_sink_chains": "one-row trunk followed by any empty-to-delta_{n-1} saturated tail chain",
            "chain_vertices": "n^2+1",
            "terms": "(area,s_simple)=(n^2-k,k), 0<=k<=n^2",
            "cross_chain_edges_per_full_chain": "(n-1)^2",
            "count": "G_m=(m^2)!/prod_i(2m-2i+1)! * prod_{i<j}(j-i)/(2m-i-j+1)",
            "count_scope": "m=n-1; external Schur shifted product formula, G_0=1",
        },
        "graph_orders": graphs,
        "canonical_longest_chain_certificates": canonical,
        "named_chain_controls": controls,
        "chain_tableau_regression": tableaux,
        "shifted_product_values": product_values,
        "summary": {
            "orders_checked": [1, max_n],
            "zero_vertices_checked": sum(row["vertex_count"] for row in graphs),
            "zero_defect_preserving_edges_checked": sum(row["edge_count"] for row in graphs),
            "source_sink_chain_counts": [row["source_sink_chain_count"] for row in graphs],
            "actual_cross_chain_longest_string_realizations_constructed": True,
            "canonical_actual_path_vertices_checked": sum(row["vertex_count"] for row in canonical),
            "exhaustive_tableau_counts_m_0_through_4":
                [row["complete_tail_chains_enumerated"] for row in tableaux["orders"]],
            "P_n_belongs_to_family_for_n_at_least_3": True,
            "H_n_does_not_belong_to_family_for_n_at_least_3": True,
            "full_chains_form_a_vertex_disjoint_family": False,
            "complete_target_string_decomposition": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("graph_orders", [None, None])[1]
    tableau_maximum = generation.get("exhaustive_chain_tableau_orders_m", [None, None])[1]
    rebuilt = build_analysis(maximum, tableau_maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--tableau-max-m", type=int, default=4)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.max_n, args.tableau_max_m)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
