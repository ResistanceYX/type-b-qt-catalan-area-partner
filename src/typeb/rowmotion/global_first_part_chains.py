#!/usr/bin/env python3
"""Round 66: global first-part chains and the longest-string obstruction.

The infinite tail chains from Round 58 are truncated to strict partitions
fitted in delta_n=(2n-1,2n-3,...,1).  The finite chains cover every Type-B
path exactly once and every edge removes one root-ideal cell.  Chain lengths,
endpoints, high-area interfaces, and the invariant area+alpha are checked
without reading a target polynomial or calling a solver.

This complete saturated path-chain decomposition is NOT a complete target
SL2-string decomposition.  For n>=2 its empty-tail and full-staircase-tail
chains separate the two endpoints of the unique longest target string.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa
from typeb.rowmotion import high_area_tail_chains as hatc

Partition = tuple[int, ...]
Cell = tuple[int, int]


class VerificationError(ValueError):
    """A finite-chain, actual-path, endpoint, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_tail(n: int, tail: Partition) -> None:
    """Validate a strict tail fitted in delta_{n-1}; delta_0 is empty."""
    validate_order(n)
    haa.validate_partition(tail, strict=True)
    if n == 1:
        require(tail == (), (n, tail, "delta_0 has only the empty partition"))
    else:
        require(elo.shifted_cells(tail) <= gsp.transformed_triangle(n - 1),
                (n, tail, "tail does not fit the preceding staircase"))


def chain_members(n: int, tail: Partition) -> list[Partition]:
    """The full fitted chain obtained by increasing only the first part."""
    validate_tail(n, tail)
    if not tail:
        return [()] + [(first,) for first in range(1, 2 * n)]
    return [(first,) + tail for first in range(tail[0] + 1, 2 * n)]


def chain_decompose(n: int, partition: Partition) -> tuple[Partition, int]:
    """Return the unique (tail,k) locating a fitted partition in its chain."""
    validate_order(n)
    haa.validate_partition(partition, strict=True)
    require(elo.shifted_cells(partition) <= gsp.transformed_triangle(n),
            (n, partition, "partition does not fit delta_n"))
    if len(partition) <= 1:
        tail = ()
        k = partition[0] if partition else 0
    else:
        tail = partition[1:]
        k = partition[0] - tail[0] - 1
    validate_tail(n, tail)
    members = chain_members(n, tail)
    require(type(k) is int and 0 <= k < len(members), (n, partition, tail, k))
    require(members[k] == partition, (n, partition, tail, k))
    return tail, k


def chain_parameters(n: int, tail: Partition) -> dict[str, int]:
    """Closed chain parameters, all proved directly from strict decrease."""
    validate_tail(n, tail)
    tail_size = sum(tail)
    tail_alpha = haa.alternating_sum(tail)
    r = sum(tail[::2])
    if tail:
        u = tail[0] + 1 - tail_alpha
        v = tail_size + tail[0] + 1
        length = 2 * n - 1 - tail[0]
    else:
        u = v = 0
        length = 2 * n
    end_size = 2 * n - 1 + tail_size
    end_alpha = 2 * n - 1 - tail_alpha
    require(v - u == 2 * r, (n, tail, u, v, r))
    require(length >= 2, (n, tail, length))
    return {
        "tail_size": tail_size,
        "tail_alternating_sum": tail_alpha,
        "r": r,
        "entry_alpha_u": u,
        "entry_size_v": v,
        "length": length,
        "end_size": end_size,
        "end_alpha": end_alpha,
        "end_area": n * n - end_size,
        "area_plus_alpha_invariant": n * n - 2 * r,
    }


def high_segment_members(n: int, tail: Partition) -> list[Partition]:
    """The initial segment with partition size h<2n."""
    return [partition for partition in chain_members(n, tail)
            if sum(partition) < 2 * n]


def chain_summary(n: int, tail: Partition) -> dict:
    """Check and summarize one chain without storing every path word."""
    parameters = chain_parameters(n, tail)
    members = chain_members(n, tail)
    high = high_segment_members(n, tail)
    v = parameters["entry_size_v"]
    u = parameters["entry_alpha_u"]
    length = parameters["length"]
    require(len(members) == length, (n, tail, len(members), length))
    require(members[0] == (() if not tail else (tail[0] + 1,) + tail),
            (n, tail, members[0]))
    require(sum(members[0]) == v and haa.alternating_sum(members[0]) == u,
            (n, tail, members[0], parameters))
    require(members[-1] == ((2 * n - 1,) + tail if tail else (2 * n - 1,)),
            (n, tail, members[-1]))
    require((sum(members[-1]), haa.alternating_sum(members[-1])) ==
            (parameters["end_size"], parameters["end_alpha"]),
            (n, tail, members[-1], parameters))
    expected_high_length = max(0, 2 * n - v)
    require(len(high) == expected_high_length and len(high) <= length,
            (n, tail, len(high), expected_high_length, length))
    if high:
        require(sum(high[-1]) == 2 * n - 1, (n, tail, high[-1]))
        require(length - len(high) == sum(tail),
                (n, tail, "post-high extension must have |tail| vertices"))
    for k, partition in enumerate(members):
        require(sum(partition) == v + k, (n, tail, k, partition))
        require(haa.alternating_sum(partition) == u + k, (n, tail, k, partition))
        area = n * n - sum(partition)
        require(area + haa.alternating_sum(partition) ==
                parameters["area_plus_alpha_invariant"], (n, tail, k, partition))
        if k:
            added = hatc.shifted_step(members[k - 1], partition)
            require(added == (0, sum(members[k - 1]) - sum(members[k - 1][1:])),
                    (n, tail, k, added))
    return {
        "tail": list(tail),
        **parameters,
        "high_segment_length": len(high),
        "enters_high_area": bool(high),
        "post_high_vertices": length - len(high) if high else None,
        "start_partition": list(members[0]),
        "end_partition": list(members[-1]),
    }


def longest_string_obstruction(n: int) -> dict:
    """The unique longest target string cannot be one of these chains."""
    require(type(n) is int and n >= 2, n)
    N = n * n
    zero_tail = gsp.staircase(n - 1)
    highest_chain = chain_members(n, ())
    zero_chain = chain_members(n, zero_tail)
    require(highest_chain[0] == () and zero_chain[-1] == gsp.staircase(n), n)
    require(len(highest_chain) == 2 * n and len(zero_chain) == 2, n)
    require(zero_tail != () and len(highest_chain) < N + 1 and
            len(zero_chain) < N + 1, (n, "longest-string endpoint obstruction"))
    return {
        "n": n,
        "highest_area_partition": [],
        "zero_area_partition": list(gsp.staircase(n)),
        "highest_area_chain_tail": [],
        "zero_area_chain_tail": list(zero_tail),
        "highest_area_chain_length": len(highest_chain),
        "zero_area_chain_length": len(zero_chain),
        "target_unique_longest_string_length": N + 1,
        "endpoint_chains_are_distinct": zero_tail != (),
        "highest_chain_is_too_short": len(highest_chain) < N + 1,
        "zero_chain_is_too_short": len(zero_chain) < N + 1,
        "raw_first_part_chains_cannot_be_target_string_decomposition": True,
        "chain_gluing_or_other_statistics_excluded": False,
        "C002_proved_or_disproved_by_this_obstruction": False,
        "target_file_read": False,
    }


def chain_regression(max_n: int = 8) -> dict:
    """Cover all partitions and actual paths, and compare old high segments."""
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    orders = []
    total_paths = total_chains = total_edges = 0
    total_high_paths = total_high_chains = total_post_high = 0
    for n in range(1, max_n + 1):
        N = n * n
        partitions = gsp.fitted_strict_partitions(n)
        tails = [()] if n == 1 else gsp.fitted_strict_partitions(n - 1)
        expected_paths = math.comb(2 * n, n)
        expected_chains = math.comb(2 * n - 2, n - 1)
        require(len(partitions) == expected_paths, (n, len(partitions), expected_paths))
        require(len(tails) == expected_chains, (n, len(tails), expected_chains))

        actual: dict[Partition, str] = {}
        actual_terms = collections.Counter()
        for word in research.enumerate_paths(n):
            partition = gsp.root_filter_partition(n, word)
            require(partition not in actual, (n, partition, "duplicate actual path label"))
            actual[partition] = word
            actual_terms[research.area(word), haa.alternating_sum(partition)] += 1
        require(set(actual) == set(partitions), (n, "actual path labels differ from D_n"))

        old_high = {
            tuple(record["tail"]): [tuple(member["partition"])
                                    for member in record["members"]]
            for record in hatc.strict_tail_chains(2 * n)
        }
        generated: dict[Partition, str] = {}
        generated_terms = collections.Counter()
        summaries = []
        high_path_count = high_chain_count = post_high_total = 0
        edge_count = 0
        for tail in tails:
            summary = chain_summary(n, tail)
            members = chain_members(n, tail)
            high = high_segment_members(n, tail)
            summaries.append(summary)
            high_path_count += len(high)
            high_chain_count += bool(high)
            post_high_total += len(members) - len(high) if high else 0
            if high:
                require(old_high.get(tail) == high,
                        (n, tail, "Round-58 high segment interface mismatch"))
            previous_word = None
            previous_partition = None
            previous_ideal = None
            for k, partition in enumerate(members):
                word = gsp.path_from_partition(n, partition)
                require(actual.get(partition) == word,
                        (n, partition, word, "inverse word differs from actual path"))
                require(partition not in generated, (n, partition, "duplicate generated path"))
                generated[partition] = word
                area = research.area(word)
                alpha = haa.alternating_sum(partition)
                require(area == N - sum(partition), (n, partition, word, area))
                generated_terms[area, alpha] += 1
                if k:
                    ideal = research.path_cells(word)
                    added = hatc.shifted_step(previous_partition, partition)
                    removed = (added[0], 2 * n - 1 - added[1])
                    require(ideal < previous_ideal and
                            previous_ideal - ideal == {removed},
                            (n, tail, k, "not a one-cell actual root-ideal cover"))
                    require(research.area(previous_word) - area == 1,
                            (n, tail, k, "area does not decrease by one"))
                    previous_ideal = ideal
                    edge_count += 1
                else:
                    previous_ideal = research.path_cells(word)
                previous_word = word
                previous_partition = partition

        require(not (set(old_high) - {tuple(row["tail"]) for row in summaries}),
                (n, "an old high chain has no global extension"))
        require(set(generated) == set(partitions) == set(actual),
                (n, "global chains do not cover every path exactly once"))
        require(len(generated) == expected_paths, (n, len(generated), expected_paths))
        require(generated_terms == actual_terms, (n, "chain terms differ from direct paths"))
        require(generated[()] == "N" * (2 * n), (n, "highest-area endpoint"))
        require(generated[gsp.staircase(n)] == "NE" * n, (n, "zero-area endpoint"))
        distinct_counts = elo.distinct_partition_counts(2 * n - 1)
        require(high_path_count == sum(distinct_counts), (n, high_path_count))
        require(high_chain_count == distinct_counts[-1], (n, high_chain_count))
        require(edge_count == expected_paths - expected_chains,
                (n, edge_count, expected_paths - expected_chains))
        orders.append({
            "n": n,
            "paths_checked": expected_paths,
            "chains_checked": expected_chains,
            "saturated_actual_path_edges_checked": edge_count,
            "high_area_paths_checked": high_path_count,
            "high_area_chains_checked": high_chain_count,
            "chains_entirely_outside_high_area": expected_chains - high_chain_count,
            "post_high_vertices_on_intersecting_chains": post_high_total,
            "all_partitions_covered_exactly_once": True,
            "all_actual_paths_covered_exactly_once": True,
            "all_inverse_words_match_actual_path_enumeration": True,
            "all_chain_edges_are_one_cell_root_ideal_covers": True,
            "area_plus_alpha_constant_on_each_chain": True,
            "round58_high_segments_preserved_exactly": True,
            "chain_summaries": summaries,
        })
        total_paths += expected_paths
        total_chains += expected_chains
        total_edges += edge_count
        total_high_paths += high_path_count
        total_high_chains += high_chain_count
        total_post_high += post_high_total
    return {
        "orders": orders,
        "orders_checked": [1, max_n],
        "paths_checked": total_paths,
        "chains_checked": total_chains,
        "saturated_actual_path_edges_checked": total_edges,
        "high_area_paths_checked": total_high_paths,
        "high_area_chains_checked": total_high_chains,
        "post_high_vertices_checked": total_post_high,
        "chain_count_identity": "#chains(n)=#D_{n-1}=binomial(2n-2,n-1)",
        "high_chain_count_identity": "p_distinct(2n-1)",
        "finite_path_regressions_are_not_general_proof": True,
        "target_file_read": False,
    }


def build_analysis(max_n: int = 8, obstruction_max_n: int = 40) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    require(type(obstruction_max_n) is int and 2 <= obstruction_max_n <= 100,
            obstruction_max_n)
    regression = chain_regression(max_n)
    obstructions = [longest_string_obstruction(n)
                    for n in range(2, obstruction_max_n + 1)]
    require(all(row["endpoint_chains_are_distinct"] and
                row["highest_chain_is_too_short"] and
                row["zero_chain_is_too_short"] for row in obstructions),
            "longest-string obstruction regression")
    return {
        "metadata": {
            "witness_kind": "global-first-part-chains-round66-v1",
            "round": 66,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/全路径首部分饱和链.md",
            "proof_range_for_complete_saturated_chain_decomposition": "all n>=1",
            "proof_range_for_longest_string_obstruction": "all n>=2",
            "complete_saturated_path_chain_decomposition_proved": True,
            "chain_count_and_length_formulas_proved": True,
            "round58_high_segments_globally_truncated": True,
            "post_high_extension_size_equals_tail_size_proved": True,
            "raw_chains_can_be_complete_target_string_decomposition": False,
            "complete_target_string_decomposition_constructed": False,
            "pointwise_symmetry_involution_constructed": False,
            "C002_proved": False,
            "C002_disproved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
        "generation": {
            "direct_path_orders": [1, max_n],
            "obstruction_orders": [2, obstruction_max_n],
        },
        "general_formulas": {
            "nonempty_tail_chain": "C_{n,tau}={(x,tau): x=tau_1+1,...,2n-1}",
            "empty_tail_chain": "empty,(1),(2),...,(2n-1)",
            "chain_length": "2n for empty tail; 2n-1-tau_1 for nonempty tail",
            "chain_count": "binomial(2n-2,n-1)",
            "saturated_edge_count": "binomial(2n,n)-binomial(2n-2,n-1)",
            "member_terms": "(area,alpha)=(N-v-k,u+k), 0<=k<L",
            "invariant": "area+alpha=N-|tau|-alpha(tau)=N-2(tau_1+tau_3+...)",
            "global_end": "size=2n-1+|tau|, alpha=2n-1-alpha(tau), area=(n-1)^2-|tau|",
            "high_interface": "if v<2n, high length=2n-v and post-high vertices=|tau|",
            "high_chain_count": "p_distinct(2n-1)",
            "outside_chain_count": "binomial(2n-2,n-1)-p_distinct(2n-1)",
            "longest_string": "H_n=q^N+q^(N-1)t+...+t^N has N+1 vertices",
            "obstruction": "for n>=2, H_n endpoints lie in distinct chains of lengths 2n and 2",
        },
        "chain_regression": regression,
        "longest_string_obstructions": obstructions,
        "summary": {
            "orders_checked": [1, max_n],
            "direct_paths_checked": regression["paths_checked"],
            "global_chains_checked": regression["chains_checked"],
            "saturated_actual_path_edges_checked":
                regression["saturated_actual_path_edges_checked"],
            "high_area_paths_checked": regression["high_area_paths_checked"],
            "high_area_chains_checked": regression["high_area_chains_checked"],
            "post_high_vertices_checked": regression["post_high_vertices_checked"],
            "longest_string_obstruction_orders_checked": [2, obstruction_max_n],
            "complete_saturated_path_chain_decomposition": True,
            "complete_target_string_decomposition": False,
            "target_audit_in_this_witness": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(
        generation.get("direct_path_orders", [None, None])[1],
        generation.get("obstruction_orders", [None, None])[1],
    )
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--obstruction-max-n", type=int, default=40)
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
    result = build_analysis(args.max_n, args.obstruction_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
