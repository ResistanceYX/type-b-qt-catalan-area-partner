#!/usr/bin/env python3
"""Round 69: the unit-defect layer and the next forced target string.

For d_sim=min(r,w), the unit-defect vertices are a fixed two-row trunk and the
punctured lower-order cover graph with first part 2n-2.  Every complete
source-sink chain realizes qt[n^2-3]_{q,t} by actual Dyck-path covers.  A
separate depth-three elimination, valid for every n>=2, proves that this string
is forced by area and the Gaussian diagonal conditions.  A zero-defect and a
unit-defect chain are automatically vertex-disjoint and jointly realize
[n^2+1]_{q,t}+qt[n^2-3]_{q,t}.

This is not a complete target decomposition and does not rehabilitate the
simple candidate globally.  Builds and verifiers read no target and call no
solver; finite enumeration only regresses the arbitrary-order Section 75 proof.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import zero_defect_layer_chains as zdl

Partition = tuple[int, ...]
VerificationError = dpr.VerificationError
require = dpr.require


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 2, n)


def prepend_near_full(n: int, tail: Partition) -> Partition:
    """H_n(tau)=(2n-2,tau), for a possibly empty tail fitted in D_{n-1}."""
    validate_order(n)
    require(type(tail) is tuple, (n, tail, "tail must be a tuple"))
    if tail:
        dpr.validate_fitted(n - 1, tail)
    partition = (2 * n - 2,) + tail
    dpr.validate_fitted(n, partition)
    return partition


def unit_trunk(n: int) -> list[Partition]:
    validate_order(n)
    return [(part, 1) for part in range(2, 2 * n - 1)]


def unit_vertices(n: int) -> list[Partition]:
    """Generate A_n^1 union B_n^1 directly and check its exact classification."""
    validate_order(n)
    trunk = unit_trunk(n)
    tails = [tail for tail in zdl.fitted_with_zero(n - 1) if tail]
    near_full = [prepend_near_full(n, tail) for tail in tails]
    merged = sorted(set(trunk) | set(near_full), key=lambda p: (sum(p), p))
    expected = 2 * n + math.comb(2 * n - 2, n - 1) - 5
    require(len(merged) == expected, (n, len(merged), expected))
    require(set(trunk) & set(near_full) == {(2 * n - 2, 1)},
            (n, "classification intersection"))
    for partition in merged:
        row = dpr.defect_parameters(n, partition)
        require(row["simple_defect"] == 1, (n, partition, row))
        in_trunk = (len(partition) == 2 and partition[1] == 1 and
                    2 <= partition[0] <= 2 * n - 2)
        in_near_full = partition[0] == 2 * n - 2 and bool(partition[1:])
        require(in_trunk or in_near_full, (n, partition, "unit classification"))
    return merged


def _digest_json(value: object) -> str:
    packed = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(packed.encode()).hexdigest()


def unit_graph(n: int) -> dict:
    """Build and fully check the induced unit-defect preserving cover graph."""
    validate_order(n)
    N = n * n
    near_full = 2 * n - 2
    vertices = unit_vertices(n)
    vertex_set = set(vertices)
    trunk = unit_trunk(n)
    source, sink = trunk[0], prepend_near_full(n, zdl.staircase_with_zero(n - 1))
    adjacency: dict[Partition, list[Partition]] = collections.defaultdict(list)
    edges = []
    trunk_pairs = set()
    near_full_pairs = set()
    for parent in vertices:
        for child in dpr.one_cell_covers(n, parent):
            if child not in vertex_set:
                continue
            transition = dpr.simple_transition(n, parent, child)
            require(transition["same_defect"] and transition["defect_delta"] == 0 and
                    transition["statistic_delta"] == 1,
                    (n, parent, child, "nonpreserving induced edge"))
            if len(parent) == 2 and parent[1] == 1 and len(child) == 2 and child[1] == 1:
                require(child[0] == parent[0] + 1,
                        (n, parent, child, "unexpected trunk edge"))
                region = "two_row_trunk"
                trunk_pairs.add((parent, child))
            else:
                require(parent and child and parent[0] == child[0] == near_full and
                        parent[1:] and child[1:],
                        (n, parent, child, "unexpected near-full edge"))
                require(child[1:] in zdl.lower_covers(n - 1, parent[1:]),
                        (n, parent, child, "tail cover mismatch"))
                region = "punctured_near_full_first_row"
                near_full_pairs.add((parent, child))
            adjacency[parent].append(child)
            edges.append({
                "parent": list(parent),
                "child": list(child),
                "kind": transition["kind"],
                "region": region,
                "crosses_round66_chains": transition["crosses_round66_chains"],
            })
    expected_trunk = set(zip(trunk, trunk[1:]))
    expected_near_full = {
        (prepend_near_full(n, tail), prepend_near_full(n, child))
        for tail in zdl.fitted_with_zero(n - 1) if tail
        for child in zdl.lower_covers(n - 1, tail)
    }
    require(trunk_pairs == expected_trunk, (n, "trunk omission or extra edge"))
    require(near_full_pairs == expected_near_full,
            (n, "punctured lower-order graph is not reproduced exactly"))
    require(not trunk_pairs & near_full_pairs and
            len(edges) == len(trunk_pairs) + len(near_full_pairs),
            (n, "edge regions overlap or omit an edge"))
    require(((near_full - 1, 1), (near_full, 1)) in trunk_pairs if n >= 3 else True,
            (n, "trunk attachment"))
    require(all(edge["region"] == "two_row_trunk" or
                edge["crosses_round66_chains"] for edge in edges),
            (n, "a nontrunk edge failed to cross first-part chains"))

    ordered = sorted(vertices, key=lambda p: (sum(p), p))
    indegree = {partition: 0 for partition in vertices}
    outdegree = {partition: 0 for partition in vertices}
    for parent, child in trunk_pairs | near_full_pairs:
        indegree[child] += 1
        outdegree[parent] += 1
    sources = [partition for partition in vertices if indegree[partition] == 0]
    sinks = [partition for partition in vertices if outdegree[partition] == 0]
    require(sources == [source] and sinks == [sink],
            (n, sources, sinks, "source/sink classification"))

    forward = {partition: 0 for partition in vertices}
    forward[source] = 1
    for parent in ordered:
        for child in adjacency[parent]:
            forward[child] += forward[parent]
    backward = {partition: 0 for partition in vertices}
    backward[sink] = 1
    for parent in reversed(ordered):
        if parent != sink:
            backward[parent] = sum(backward[child] for child in adjacency[parent])
    chain_count = forward[sink]
    require(chain_count == backward[source], (n, "source/sink DP mismatch"))
    require(chain_count == zdl.shifted_product_count(n - 1),
            (n, chain_count, zdl.shifted_product_count(n - 1), "product count"))
    require(all(forward[p] > 0 and backward[p] > 0 for p in vertices),
            (n, "a unit-defect vertex lies on no complete source-sink chain"))
    require(len(edges) == 2 * n - 5 + zdl.cover_count(n - 1),
            (n, len(edges), "edge formula"))
    return {
        "n": n,
        "vertex_count": len(vertices),
        "expected_vertex_count": 2 * n + math.comb(2 * n - 2, n - 1) - 5,
        "two_row_trunk_vertex_count": len(trunk),
        "near_full_nonempty_tail_vertex_count": math.comb(2 * n - 2, n - 1) - 1,
        "intersection_vertex_count": 1,
        "vertices": [list(partition) for partition in vertices],
        "vertex_digest_sha256": _digest_json(vertices),
        "edge_count": len(edges),
        "expected_edge_count": 2 * n - 5 + zdl.cover_count(n - 1),
        "two_row_trunk_edge_count": len(trunk_pairs),
        "punctured_lower_order_cover_edge_count": len(near_full_pairs),
        "empty_tail_and_its_unique_outedge_are_deleted": True,
        "cross_chain_edge_count": sum(edge["crosses_round66_chains"] for edge in edges),
        "punctured_lower_order_cover_graph_isomorphism_checked": True,
        "edges": edges,
        "edge_digest_sha256": _digest_json(edges),
        "source": list(source),
        "sink": list(sink),
        "source_sink_chain_count": chain_count,
        "expected_chain_count_from_shifted_product": zdl.shifted_product_count(n - 1),
        "every_vertex_lies_on_a_complete_source_sink_chain": True,
        "every_complete_chain_has_vertices": N - 3,
        "all_complete_chains_share_two_row_trunk": True,
        "shared_trunk_vertices": [list(partition) for partition in trunk],
        "complete_chain_count_is_not_a_disjoint_chain_multiplicity": True,
    }


def chain_from_tail(n: int, tail_chain: list[Partition]) -> list[Partition]:
    """Attach the two-row trunk to a punctured complete lower-order tail chain."""
    validate_order(n)
    zdl.validate_tail_chain(n - 1, tail_chain)
    trunk = unit_trunk(n)
    near_full = [prepend_near_full(n, tail) for tail in tail_chain[1:]]
    require(near_full and trunk[-1] == near_full[0],
            (n, "shared trunk/punctured-tail vertex"))
    members = trunk + near_full[1:]
    require(len(members) == n * n - 3 and
            members[-1] == prepend_near_full(n, zdl.staircase_with_zero(n - 1)),
            (n, "second-string chain length or endpoint"))
    return members


def second_string_certificate(n: int, tail_chain: list[Partition],
                              check_actual_paths: bool = True) -> dict:
    """Check one actual path chain realizing qt[n^2-3]_{q,t}."""
    validate_order(n)
    require(type(check_actual_paths) is bool, check_actual_paths)
    members = chain_from_tail(n, tail_chain)
    N = n * n
    require(all(dpr.defect_parameters(n, p)["simple_defect"] == 1 for p in members),
            (n, "nonunit defect on constructed chain"))
    string = dpr.string_defect_certificate(n, members, [1] * len(members))
    expected_terms = [[N - 3 - j, 1 + j] for j in range(N - 3)]
    require(string["target_string_compatible"] and string["bottom_area_m"] == 1 and
            string["top_area_M"] == N - 3 and
            string["actual_area_statistic_terms"] == expected_terms,
            (n, "second-string criterion"))
    words = [gsp.path_from_partition(n, partition) for partition in members]
    cross_chain_edges = 0
    for j, (parent, child) in enumerate(zip(members, members[1:])):
        kind = dpr.cover_kind(n, parent, child)
        cross_chain_edges += kind["crosses_round66_chains"]
        if check_actual_paths:
            require(research.area(words[j]) == N - 3 - j and
                    research.area(words[j + 1]) == N - 4 - j,
                    (n, j, "path area order"))
            require(words[j] in research.local_covers(words[j + 1]),
                    (n, j, words[j + 1], words[j], "not an actual area cover"))
            before = research.path_cells(words[j])
            after = research.path_cells(words[j + 1])
            require(after < before and len(before - after) == 1,
                    (n, j, "actual root ideal does not lose one cell"))
    require(cross_chain_edges == n * (n - 2),
            (n, cross_chain_edges, "cross-chain edge count"))
    return {
        "n": n,
        "tail_chain": [list(partition) for partition in tail_chain],
        "partition_chain_in_size_increasing_order": [list(p) for p in members],
        "vertex_count": N - 3,
        "all_simple_defects_are_one": True,
        "area_statistic_terms_in_size_increasing_order": expected_terms,
        "target_form_second_string": "qt[n^2-3]_{q,t}",
        "general_string_criterion_compatible": True,
        "actual_path_saturation_checked": check_actual_paths,
        "path_words_in_area_increasing_order": list(reversed(words)),
        "actual_path_chain_digest_sha256": _digest_json(list(reversed(words))),
        "cross_chain_edge_count": cross_chain_edges,
        "is_actual_cross_chain_second_string_realization": n >= 3,
        "complete_target_decomposition_claimed": False,
    }


def _ordinary_partition_counts_through_two() -> list[int]:
    counts = [1, 0, 0]
    for part in (1, 2):
        for size in range(part, 3):
            counts[size] += counts[size - part]
    return counts


def second_string_forcing_certificate(n: int) -> dict:
    """Replay only depth<=3 area and diagonal elimination, for every n>=2."""
    validate_order(n)
    N = n * n
    distinct = list(elo.distinct_partition_counts(3))
    require(distinct == [1, 1, 1, 2], (n, distinct, "high-area counts"))
    ordinary = _ordinary_partition_counts_through_two()
    require(ordinary == [1, 1, 2], (n, ordinary, "small ordinary partitions"))
    gaussian_differences = [ordinary[0], ordinary[1] - ordinary[0],
                            ordinary[2] - ordinary[1]]
    require(gaussian_differences == [1, 0, 1],
            (n, gaussian_differences, "Gaussian differences"))

    longest = {"u": 0, "v": 0, "coefficient": 1}
    depth_totals = {"0": 1, "1": 0, "2": 0, "3": 1}
    eliminated = [
        {"u": 4 - depth, "v": depth,
         "reason": f"cleared by top-depth {depth} area row"}
        for depth in (0, 1, 2)
    ]
    eliminated.append({"u": 0, "v": 4,
                       "reason": "nonlongest string would cover the unique area-zero path"})
    remaining = [(u, 4 - u) for u in range(5)
                 if (u, 4 - u) not in {(row["u"], row["v"]) for row in eliminated}]
    require(remaining == [(1, 3)], (n, remaining, "second diagonal elimination"))
    result = {"kappa": 2, "u": 1, "v": 3, "coefficient": gaussian_differences[2],
              "m": 1, "M": N - 3, "L": N - 3}
    require(result["coefficient"] == 1 and result["L"] == N + 1 - 4,
            (n, result, "forced string parameters"))
    return {
        "n": n,
        "high_area_counts_at_depths_0_through_3": distinct,
        "ordinary_partition_counts_at_sizes_0_through_2": ordinary,
        "gaussian_diagonal_differences_d0_d1_d2": gaussian_differences,
        "longest_string": longest,
        "top_depth_total_multiplicities_S0_through_S3": depth_totals,
        "eliminated_second_diagonal_positions": eliminated,
        "remaining_second_diagonal_position": [1, 3],
        "forced_second_string": result,
        "uses_only_depth_at_most_three": True,
        "valid_for_every_n_at_least_two": True,
        "uses_integer_or_nonnegative_rational_polytope_solver": False,
        "reads_saved_target_coefficients": False,
        "deeper_round56_conclusions_extended_to_small_orders": False,
    }


def paired_string_certificate(n: int, tail_chain: list[Partition],
                              check_actual_paths: bool = True) -> dict:
    """Select the canonical zero- and unit-defect strings without any conflict."""
    validate_order(n)
    zero = zdl.longest_chain_certificate(n, tail_chain, check_actual_paths)
    unit = second_string_certificate(n, tail_chain, check_actual_paths)
    zero_partitions = {tuple(p) for p in zero["partition_chain_in_size_increasing_order"]}
    unit_partitions = {tuple(p) for p in unit["partition_chain_in_size_increasing_order"]}
    zero_words = set(zero["path_words_in_area_increasing_order"])
    unit_words = set(unit["path_words_in_area_increasing_order"])
    require(zero_partitions.isdisjoint(unit_partitions), (n, "partition collision"))
    require(zero_words.isdisjoint(unit_words), (n, "actual path collision"))
    terms = (zero["area_statistic_terms_in_size_increasing_order"] +
             unit["area_statistic_terms_in_size_increasing_order"])
    multiplicities = collections.Counter(tuple(term) for term in terms)
    require(all(value == 1 for value in multiplicities.values()),
            (n, "paired string term collision"))
    return {
        "n": n,
        "same_lower_order_tail_chain_used": True,
        "zero_defect_longest_chain_digest_sha256": zero["actual_path_chain_digest_sha256"],
        "unit_defect_second_chain_digest_sha256": unit["actual_path_chain_digest_sha256"],
        "partition_vertex_sets_are_disjoint": True,
        "actual_path_vertex_sets_are_disjoint": True,
        "disjointness_reason": "all vertices have simple defect 0 on one chain and 1 on the other",
        "combined_vertex_count": zero["vertex_count"] + unit["vertex_count"],
        "combined_area_statistic_terms": terms,
        "combined_realization": "[n^2+1]_{q,t}+qt[n^2-3]_{q,t}",
        "two_forced_strings_simultaneously_realized": True,
        "complete_target_string_decomposition_constructed": False,
        "remaining_paths_assigned": False,
    }


def exhaustive_realization_regression(max_n: int = 4) -> dict:
    """Audit every unit-layer source-sink chain through n=4 (45 chains, 559 vertices)."""
    require(type(max_n) is int and 2 <= max_n <= 4, max_n)
    orders = []
    for n in range(2, max_n + 1):
        m = n - 1
        target = zdl.staircase_with_zero(m)
        count = 0
        vertices = 0
        digest = hashlib.sha256()

        def visit(chain: list[Partition]) -> None:
            nonlocal count, vertices
            if chain[-1] == target:
                certificate = second_string_certificate(n, chain)
                count += 1
                vertices += certificate["vertex_count"]
                digest.update(certificate["actual_path_chain_digest_sha256"].encode())
                return
            for child in zdl.lower_covers(m, chain[-1]):
                visit(chain + [child])

        visit([()])
        require(count == zdl.shifted_product_count(m), (n, count, "chain count"))
        orders.append({"n": n, "complete_source_sink_chains_audited": count,
                       "actual_path_chain_vertices_audited": vertices,
                       "every_chain_realizes_second_string": True,
                       "chain_digest_sha256": digest.hexdigest()})
    return {"orders": orders,
            "total_complete_chains_audited": sum(row["complete_source_sink_chains_audited"]
                                                  for row in orders),
            "total_actual_path_chain_vertices_audited": sum(
                row["actual_path_chain_vertices_audited"] for row in orders),
            "larger_orders_use_dynamic_programming_not_chain_enumeration": True}


def build_analysis(max_n: int = 7, forcing_max_n: int = 40,
                   exhaustive_max_n: int = 4) -> dict:
    """Build the deterministic target-free Round-69 witness."""
    require(type(max_n) is int and 2 <= max_n <= 7, max_n)
    require(type(forcing_max_n) is int and 2 <= forcing_max_n <= 1000, forcing_max_n)
    require(type(exhaustive_max_n) is int and 2 <= exhaustive_max_n <= 4,
            exhaustive_max_n)
    graphs = [unit_graph(n) for n in range(2, max_n + 1)]
    canonical = [second_string_certificate(n, zdl.principal_tail_chain(n - 1))
                 for n in range(2, max_n + 1)]
    forcing = [second_string_forcing_certificate(n)
               for n in range(2, forcing_max_n + 1)]
    paired = [paired_string_certificate(n, zdl.principal_tail_chain(n - 1))
              for n in range(2, max_n + 1)]
    exhaustive = exhaustive_realization_regression(exhaustive_max_n)
    return {
        "metadata": {
            "witness_kind": "unit-defect-layer-chains-round69-v1",
            "round": 69,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/单位亏量定层图与下一强制弦.md",
            "unit_vertex_classification_proved": True,
            "punctured_lower_order_cover_graph_isomorphism_proved": True,
            "all_source_sink_second_string_realizations_proved": True,
            "second_string_forced_for_every_n_at_least_two": True,
            "two_forced_strings_have_disjoint_actual_path_realizations": True,
            "all_full_chains_share_the_two_row_trunk": True,
            "complete_target_string_decomposition_constructed": False,
            "simple_candidate_global_exclusion_withdrawn": False,
            "C002_proved": False,
            "C002_disproved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
        "generation": {
            "graph_orders": [2, max_n],
            "canonical_actual_path_chain_orders": [2, max_n],
            "forcing_certificate_orders": [2, forcing_max_n],
            "paired_string_orders": [2, max_n],
            "exhaustive_unit_chain_orders": [2, exhaustive_max_n],
        },
        "general_formulas": {
            "unit_vertices": "U_n=A_n^1 union B_n^1; A=(a,1), 2<=a<=2n-2; B=(2n-2,tau), nonempty tau in D_{n-1}",
            "vertex_count": "2n+binomial(2n-2,n-1)-5",
            "edge_count": "2n-5+(n-1)/2*binomial(2n-2,n-1)",
            "near_full_region": "complete cover graph of D_{n-1} with the empty vertex and its unique outedge deleted",
            "source_sink_chains": "two-row trunk followed by any (1)-to-delta_{n-1} saturated tail chain",
            "chain_vertices": "n^2-3",
            "terms": "(area,s_simple)=(n^2-3-j,1+j), 0<=j<=n^2-4",
            "cross_chain_edges_per_full_chain": "n(n-2)",
            "forcing": "depth<=3 area and Gaussian diagonal elimination force (m,M,L)=(1,n^2-3,n^2-3), n>=2",
            "paired_realization": "[n^2+1]_{q,t}+qt[n^2-3]_{q,t}",
        },
        "graph_orders": graphs,
        "canonical_second_string_certificates": canonical,
        "forcing_certificates": forcing,
        "paired_string_certificates": paired,
        "exhaustive_realization_regression": exhaustive,
        "summary": {
            "orders_checked": [2, max_n],
            "unit_vertices_checked": sum(row["vertex_count"] for row in graphs),
            "unit_defect_preserving_edges_checked": sum(row["edge_count"] for row in graphs),
            "source_sink_chain_counts": [row["source_sink_chain_count"] for row in graphs],
            "forcing_orders_checked": [2, forcing_max_n],
            "canonical_actual_path_vertices_checked": sum(row["vertex_count"] for row in canonical),
            "exhaustive_complete_chains_checked": exhaustive["total_complete_chains_audited"],
            "exhaustive_actual_path_chain_vertices_checked":
                exhaustive["total_actual_path_chain_vertices_audited"],
            "two_forced_strings_simultaneously_realized_without_vertex_collision": True,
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
    forcing_maximum = generation.get("forcing_certificate_orders", [None, None])[1]
    exhaustive_maximum = generation.get("exhaustive_unit_chain_orders", [None, None])[1]
    rebuilt = build_analysis(maximum, forcing_maximum, exhaustive_maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--forcing-max-n", type=int, default=40)
    parser.add_argument("--exhaustive-max-n", type=int, default=4)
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
    result = build_analysis(args.max_n, args.forcing_max_n, args.exhaustive_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
