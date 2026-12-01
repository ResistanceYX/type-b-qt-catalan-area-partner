#!/usr/bin/env python3
"""Round 58: explicit saturated tail chains in the high-area region.

A strict partition mu is decomposed uniquely as (tail,k).  For nonempty strict
tail rho=(rho_1>...), the chain member is (rho_1+1+k,rho); the empty tail gives
(),(1),(2),... .  Consecutive shifted diagrams differ by one cell, while size and
alternating sum both increase by one.  The construction reads no target.

For actual Type-B path words, the inverse root-filter construction is checked
against independent path enumeration.  The finite path regression is evidence
for the implementation, not the source of the arbitrary-order proof.  No low-area
extension or complete target string decomposition is claimed.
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
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
Cell = tuple[int, int]


class VerificationError(ValueError):
    """A tail-chain, inverse-path, saturation, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 5, n)


def validate_step(k: int) -> None:
    require(type(k) is int and k >= 0, k)


def tail_base(tail: Partition) -> Partition:
    """The k=0 member of the chain indexed by a strict tail."""
    haa.validate_partition(tail, strict=True)
    return () if not tail else (tail[0] + 1,) + tail


def tail_member(tail: Partition, k: int) -> Partition:
    """Increase only the largest part of the tail-chain base by k."""
    haa.validate_partition(tail, strict=True)
    validate_step(k)
    if not tail:
        result = () if k == 0 else (k,)
    else:
        result = (tail[0] + 1 + k,) + tail
    haa.validate_partition(result, strict=True)
    require(sum(result) == sum(tail_base(tail)) + k, (tail, k, result))
    require(haa.alternating_sum(result) == haa.alternating_sum(tail_base(tail)) + k,
            (tail, k, result))
    return result


def tail_decompose(partition: Partition) -> tuple[Partition, int]:
    """Return the unique (tail,k) with tail_member(tail,k)=partition."""
    haa.validate_partition(partition, strict=True)
    tail = partition[1:] if partition else ()
    if not tail:
        k = partition[0] if partition else 0
    else:
        k = partition[0] - tail[0] - 1
    require(type(k) is int and k >= 0, (partition, tail, k))
    require(tail_member(tail, k) == partition, (partition, tail, k))
    return tail, k


def tail_parameters(tail: Partition) -> tuple[int, int, int, int]:
    """Return (r,u,v,kappa) for the base of a tail chain."""
    haa.validate_partition(tail, strict=True)
    if not tail:
        return 0, 0, 0, 0
    r = sum(tail[0::2])
    u = tail[0] + 1 - haa.alternating_sum(tail)
    v = 2 * r + u
    require(v == sum(tail) + tail[0] + 1, tail)
    require(u >= 1 and r >= 0 and v - u == 2 * r, tail)
    base = tail_base(tail)
    require((sum(base), haa.alternating_sum(base)) == (v, u), tail)
    return r, u, v, r + u


def shifted_step(before: Partition, after: Partition) -> Cell:
    """Check one saturated shifted-diagram step and return its added cell."""
    haa.validate_partition(before, strict=True)
    haa.validate_partition(after, strict=True)
    if before:
        require(after == (before[0] + 1,) + before[1:], (before, after))
        old_largest = before[0]
    else:
        require(after == (1,), (before, after))
        old_largest = 0
    old_cells = elo.shifted_cells(before)
    new_cells = elo.shifted_cells(after)
    require(old_cells < new_cells and len(new_cells - old_cells) == 1,
            (before, after))
    added = (0, old_largest)
    require(new_cells - old_cells == {added}, (before, after, new_cells - old_cells))
    return added


def strict_tail_chains(max_h: int) -> list[dict]:
    """Disjoint saturated chains covering all strict partitions of size < max_h."""
    require(type(max_h) is int and 2 <= max_h <= 25, max_h)
    grouped: dict[Partition, dict[int, Partition]] = collections.defaultdict(dict)
    for depth in range(max_h):
        for partition in elo.strict_partitions(depth):
            tail, k = tail_decompose(partition)
            require(k not in grouped[tail], (tail, k, partition))
            grouped[tail][k] = partition

    records = []
    for tail in sorted(grouped):
        members_by_k = grouped[tail]
        r, u, v, kappa = tail_parameters(tail)
        expected_k = list(range(max_h - v))
        require(0 <= v < max_h and sorted(members_by_k) == expected_k,
                (tail, v, sorted(members_by_k), expected_k))
        members = []
        for k in expected_k:
            partition = members_by_k[k]
            require(partition == tail_member(tail, k), (tail, k, partition))
            require(sum(partition) == v + k, (tail, k, partition))
            require(haa.alternating_sum(partition) == u + k, (tail, k, partition))
            if k:
                shifted_step(members_by_k[k - 1], partition)
            members.append({
                "k": k,
                "depth": v + k,
                "alternating_sum": u + k,
                "partition": list(partition),
            })
        records.append({"tail": list(tail), "r": r, "u": u,
                        "entry_depth_v": v, "kappa": kappa,
                        "members": members})

    flattened = [tuple(member["partition"]) for record in records
                 for member in record["members"]]
    expected = [partition for depth in range(max_h)
                for partition in elo.strict_partitions(depth)]
    require(len(flattened) == len(set(flattened)), "duplicate partition in tail chains")
    require(set(flattened) == set(expected), "tail chains do not cover strict partitions")
    counts = elo.distinct_partition_counts(max_h - 1)
    require(len(records) == counts[-1], (max_h, len(records), counts[-1]))
    entry_counts = [0] * max_h
    for record in records:
        entry_counts[record["entry_depth_v"]] += 1
    differences = [counts[0]] + [counts[h] - counts[h - 1]
                                for h in range(1, max_h)]
    require(entry_counts == differences, (max_h, entry_counts, differences))
    terms = collections.Counter()
    for record in records:
        for member in record["members"]:
            terms[(member["depth"], member["alternating_sum"])] += 1
    require(terms == haa.strict_terms(max_h), (max_h, "tail-chain terms differ"))
    require(terms == haa.active_string_terms(max_h), (max_h, "active-string terms differ"))
    return records


def verify_tail_recursion(max_size: int = 18) -> dict:
    """Replay the tail decomposition and its fixed-active-label Sylvester recursion."""
    require(type(max_size) is int and 8 <= max_size <= 22, max_size)
    pairs_checked = 0
    recursion_steps_checked = 0
    shifted_edges_checked = 0
    labels: dict[Partition, Partition] = {}
    for size in range(max_size + 1):
        strict = set(elo.strict_partitions(size))
        odd = [p for p in research.partitions(size) if all(part % 2 for part in p)]
        images = [haa.sylvester_image(theta) for theta in odd]
        require(set(images) == strict and len(images) == len(set(images)),
                (size, "Sylvester bijection mismatch"))
        for partition in strict:
            tail, k = tail_decompose(partition)
            require(tail_member(tail, k) == partition, (size, partition))
            r, u, v, kappa = tail_parameters(tail)
            require((sum(partition), haa.alternating_sum(partition)) == (v + k, u + k),
                    (size, partition, (r, u, v, kappa)))
            require(r == sum(partition[1::2]) and kappa == r + u,
                    (size, partition, (r, u, v, kappa)))
            if k:
                shifted_step(tail_member(tail, k - 1), partition)
                shifted_edges_checked += 1
        for theta in odd:
            lam, k = haa.active_pair_from_odd(theta)
            image = haa.sylvester_image(theta)
            tail, tail_k = tail_decompose(image)
            require(tail_k == k, (size, theta, image, lam, k, tail_k))
            if tail in labels:
                require(labels[tail] == lam, (tail, labels[tail], lam))
            else:
                labels[tail] = lam
            r, u, v, kappa = tail_parameters(tail)
            require((sum(lam), lam[0] if lam else 0) == (r, u),
                    (theta, image, lam, (r, u, v, kappa)))
            for j in range(k + 1):
                theta_j = haa.odd_from_active_pair(lam, j)
                image_j = haa.sylvester_image(theta_j)
                require(image_j == tail_member(tail, j),
                        (theta, lam, tail, j, image_j))
                if j:
                    previous_image = tail_member(tail, j - 1)
                    if previous_image:
                        require(image_j[0] == previous_image[0] + 1 and
                                image_j[1:] == previous_image[1:],
                                (theta, lam, j, image_j))
                    else:
                        require(image_j == (1,), (theta, lam, j, image_j))
                    recursion_steps_checked += 1
            pairs_checked += 1

    chains = strict_tail_chains(max_size + 1)
    require(len(labels) == len(chains), (len(labels), len(chains)))
    require({tuple(record["tail"]) for record in chains} == set(labels),
            "active labels and tail-chain labels differ")
    counts = elo.distinct_partition_counts(max_size)
    return {
        "maximum_partition_size": max_size,
        "strict_odd_sylvester_pairs_checked": pairs_checked,
        "fixed_active_labels_checked": len(labels),
        "largest_part_recursion_steps_checked": recursion_steps_checked,
        "shifted_diagram_saturated_edges_checked": shifted_edges_checked,
        "all_strict_partitions_decomposed_uniquely": True,
        "all_tail_steps_saturated": True,
        "adding_one_to_odd_partition_increases_only_largest_image_part": True,
        "chain_count_at_cutoff": len(chains),
        "strict_partition_count_at_cutoff_minus_one": counts[-1],
        "chain_count_formula_matches": len(chains) == counts[-1],
        "target_file_read": False,
        "finite_checks_are_not_general_proof": True,
    }


def word_from_ideal(n: int, ideal: frozenset[Cell]) -> str:
    """Invert the row-by-row root-ideal encoding of a length-2n Type-B word.

    N steps are not assumed to number n.  Every candidate is checked by the
    independent public path_cells function before being returned.
    """
    validate_order(n)
    require(isinstance(ideal, frozenset), type(ideal))
    triangular = research.root_poset_cells(n)
    require(ideal <= triangular, (n, "not a root-ideal subset"))
    word: list[str] = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in row), (n, y, row, capacity))
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, "invalid terminal E run", x, y))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(len(word) < 2 * n and x < y,
                    (n, "invalid E step", x, y, previous, new_x))
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n, (n, result))
    require(research.path_cells(result) == ideal,
            (n, "inverse word does not reconstruct ideal"))
    return result


def path_from_partition(n: int, partition: Partition) -> str:
    """Construct the unique high-area path with the given root-filter partition."""
    validate_order(n)
    haa.validate_partition(partition, strict=True)
    depth = sum(partition)
    require(0 <= depth < 2 * n, (n, partition, depth))
    shifted = elo.shifted_cells(partition)
    root_filter = frozenset((a, 2 * n - 1 - b) for a, b in shifted)
    triangular = research.root_poset_cells(n)
    require(root_filter <= triangular, (n, partition, "filter outside root poset"))
    ideal = frozenset(triangular - root_filter)
    word = word_from_ideal(n, ideal)
    require(elo.root_filter_partition(n, word) == partition,
            (n, partition, word, "partition-path-partition failure"))
    require(research.area(word) == n * n - depth, (n, partition, word))
    return word


def path_regression(max_n: int = 9) -> dict:
    """Cover every actual high-area path once and check every tail-chain edge."""
    require(type(max_n) is int and 5 <= max_n <= 9, max_n)
    orders = []
    total_paths = total_high_paths = total_chains = total_edges = 0
    for n in range(5, max_n + 1):
        paths = research.enumerate_paths(n)
        require(len(paths) == math.comb(2 * n, n), n)
        actual_by_partition: dict[Partition, str] = {}
        for word in paths:
            depth = n * n - research.area(word)
            if depth >= 2 * n:
                continue
            partition = elo.root_filter_partition(n, word)
            require(partition not in actual_by_partition,
                    (n, partition, "two paths have the same high root filter"))
            actual_by_partition[partition] = word

        chains = strict_tail_chains(2 * n)
        path_chains = []
        generated_words = []
        observed_terms = collections.Counter()
        edges = 0
        for record in chains:
            tail = tuple(record["tail"])
            members = []
            previous_word = None
            previous_partition = None
            previous_ideal = None
            for member in record["members"]:
                partition = tuple(member["partition"])
                word = path_from_partition(n, partition)
                require(actual_by_partition.get(partition) == word,
                        (n, partition, word, "not the enumerated high-area path"))
                require((member["depth"], member["alternating_sum"]) ==
                        (n * n - research.area(word), haa.alternating_sum(partition)),
                        (n, partition, word))
                ideal = research.path_cells(word)
                if previous_word is not None:
                    require(research.area(previous_word) - research.area(word) == 1,
                            (n, previous_word, word, "area step"))
                    require(ideal < previous_ideal and len(previous_ideal - ideal) == 1,
                            (n, previous_word, word, "not a saturated root-ideal edge"))
                    added = shifted_step(previous_partition, partition)
                    removed = (added[0], 2 * n - 1 - added[1])
                    require(previous_ideal - ideal == {removed},
                            (n, previous_word, word, "wrong removed root cell"))
                    edges += 1
                row = dict(member)
                row["word"] = word
                members.append(row)
                generated_words.append(word)
                observed_terms[(member["depth"], member["alternating_sum"])] += 1
                previous_word = word
                previous_partition = partition
                previous_ideal = ideal
            path_chains.append({"tail": record["tail"], "r": record["r"],
                                "u": record["u"],
                                "entry_depth_v": record["entry_depth_v"],
                                "kappa": record["kappa"], "members": members})

        require(len(generated_words) == len(set(generated_words)),
                (n, "duplicate path in tail chains"))
        require(set(generated_words) == set(actual_by_partition.values()),
                (n, "actual high-area paths are not covered exactly once"))
        require(observed_terms == haa.strict_terms(2 * n),
                (n, "path-chain terms differ from alternating sum"))
        expected_chain_count = elo.distinct_partition_counts(2 * n - 1)[-1]
        require(len(chains) == expected_chain_count, (n, len(chains), expected_chain_count))
        require(edges == len(generated_words) - len(chains), (n, edges))
        orders.append({
            "n": n,
            "paths_checked": len(paths),
            "high_area_paths_checked": len(generated_words),
            "chain_segments_checked": len(chains),
            "expected_chain_segments_p_distinct_2n_minus_1": expected_chain_count,
            "saturated_edges_checked": edges,
            "all_high_paths_covered_exactly_once": True,
            "partition_path_partition_roundtrip": True,
            "all_edges_are_actual_one_cell_saturated_covers": True,
            "terms_equal_alternating_sum": True,
            "chains": path_chains,
        })
        total_paths += len(paths)
        total_high_paths += len(generated_words)
        total_chains += len(chains)
        total_edges += edges
    return {
        "orders": orders,
        "paths_checked": total_paths,
        "high_area_paths_checked": total_high_paths,
        "chain_segments_checked": total_chains,
        "saturated_edges_checked": total_edges,
        "type_b_words_have_length_2n_but_variable_N_count": True,
        "finite_path_regressions_are_not_general_proof": True,
        "low_area_extension_constructed": False,
        "complete_path_decomposition": False,
        "target_file_read": False,
    }


def build_analysis(max_size: int = 18, path_max_n: int = 9) -> dict:
    require(type(max_size) is int and 8 <= max_size <= 22, max_size)
    require(type(path_max_n) is int and 5 <= path_max_n <= 9, path_max_n)
    recursion = verify_tail_recursion(max_size)
    paths = path_regression(path_max_n)
    counts = [row["high_area_paths_checked"] for row in paths["orders"]]
    chains = [row["chain_segments_checked"] for row in paths["orders"]]
    edges = [row["saturated_edges_checked"] for row in paths["orders"]]
    return {
        "metadata": {
            "witness_kind": "high-area-tail-saturated-chains-round58-v1",
            "round": 58,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/高位尾部饱和链.md",
            "high_area_range": "0<=h<2n, area=n^2-h",
            "general_disjoint_saturated_tail_chain_decomposition_proved": True,
            "general_inverse_high_root_filter_path_construction_proved": True,
            "realizes_round57_alternating_sum_high_polynomial": True,
            "general_target_high_area_identity_proved": False,
            "low_area_extension_constructed": False,
            "complete_string_chain_extension_proved": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "old_official_family_modified": False,
            "new_official_target_chains_added": 0,
            "official_coverage_changed": False,
            "original_problem_solved": False,
        },
        "generation": {"max_size": max_size, "path_max_n": path_max_n},
        "tail_recursion": recursion,
        "path_regression": paths,
        "summary": {
            "orders_checked": [5, path_max_n],
            "high_area_paths_by_order": counts,
            "chain_segments_by_order": chains,
            "saturated_edges_by_order": edges,
            "paths_checked": paths["paths_checked"],
            "high_area_paths_checked": paths["high_area_paths_checked"],
            "chain_segments_checked": paths["chain_segments_checked"],
            "saturated_edges_checked": paths["saturated_edges_checked"],
            "chain_segment_count_formula": "p_distinct(2n-1)",
            "realizes_round57_high_polynomial": True,
            "general_target_high_area_identity_proved": False,
            "low_area_extension_constructed": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(generation.get("max_size"), generation.get("path_max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-size", type=int, default=18)
    parser.add_argument("--path-max-n", type=int, default=9)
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
    result = build_analysis(args.max_size, args.path_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
