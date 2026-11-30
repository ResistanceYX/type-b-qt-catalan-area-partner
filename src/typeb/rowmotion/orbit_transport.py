#!/usr/bin/env python3
"""Saturated block transports between the principal and singleton orbits.

Round 47 proves that an EN cover moves one N from block k to block k-1.
Explicit such moves connect W_(n,t-1) with V_(n,t), including two endpoint
transports.  After the exact overlap classification, their union is a forest
of 2n-2 saturated, pairwise vertex-disjoint chains for n>=3.

This is a target-independent transport family, not a rank-symmetric target
string family and not a modification of the old official chain family.
No target coefficient or solver is used.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import band_refinement as br
from typeb.core import research
from typeb.rowmotion import singleton_orbit as so


class VerificationError(ValueError):
    """A block cover, transport, overlap, or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_digest(records: object) -> str:
    text = json.dumps(records, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def blocks_of_word(word: str) -> tuple[int, ...]:
    so.validate_path_word(len(word) // 2, word)
    return tuple(len(block) for block in word.split("E"))


def shift_block(blocks: tuple[int, ...], k: int) -> tuple[int, ...]:
    """One EN cover: move one N from block k to block k-1."""
    require(type(k) is int and 1 <= k < len(blocks), (blocks, k))
    require(blocks[k] > 0, (blocks, k))
    changed = list(blocks)
    changed[k] -= 1
    changed[k - 1] += 1
    return tuple(changed)


def transport_length(n: int, t: int) -> int:
    so.validate_index(n, t)
    if t == 0:
        return n - 1
    if t == 2 * n - 1:
        return n * (n - 1) // 2
    if t <= n - 1:
        return n - t
    return n - 1


def transport_endpoints(n: int, t: int) -> tuple[str, str]:
    """Return lower-area and upper-area endpoints of transport chain t."""
    so.validate_index(n, t)
    if t == 0:
        return so.singleton_word(n, 0), br.principal_word(n, 1)
    if t == 2 * n - 1:
        return br.principal_word(n, 0), so.singleton_word(n, 2 * n - 1)
    if t <= n - 1:
        return br.principal_word(n, t - 1), so.singleton_word(n, t)
    return so.singleton_word(n, t), br.principal_word(n, t - 1)


def transport_moves(n: int, t: int) -> tuple[int, ...]:
    """Source blocks of successive EN covers, in increasing-area order."""
    so.validate_index(n, t)
    if t == 0:
        return tuple(range(n - 1, 0, -1))
    if t == 2 * n - 1:
        return tuple(k for source in range(n - 1, 0, -1)
                     for k in range(source, 0, -1))
    if t <= n - 1:
        return tuple(range(n - t, 0, -1))
    return (1,) * (n - 1)


def transport_chain_blocks(n: int, t: int) -> list[tuple[int, ...]]:
    lower, upper = transport_endpoints(n, t)
    blocks = blocks_of_word(lower)
    result = [blocks]
    for k in transport_moves(n, t):
        blocks = shift_block(blocks, k)
        result.append(blocks)
    require(so.word_from_blocks(blocks) == upper, (n, t, blocks, upper))
    require(len(result) == transport_length(n, t) + 1, (n, t, "length"))
    return result


def transport_chain(n: int, t: int) -> list[str]:
    return [so.word_from_blocks(blocks) for blocks in transport_chain_blocks(n, t)]


def disjoint_transport_chains(n: int) -> list[list[str]]:
    """The 2n-2 components after merging the only two overlaps, n>=3."""
    require(type(n) is int and n >= 3, n)
    chains = [transport_chain(n, t) for t in range(2 * n)]
    # Chain 0 ends at W_1 and chain 2 starts there.  Chain 1 is a prefix of
    # the last chain.  No other vertex intersections occur (proved in docs).
    result = [chains[0] + chains[2][1:], chains[-1]]
    result.extend(chains[t] for t in range(1, 2 * n - 1) if t not in (1, 2))
    require(len(result) == 2 * n - 2, n)
    return result


def verify_chain_formulas(n: int) -> dict:
    require(type(n) is int and n >= 1, n)
    records = []
    edges = vertices = 0
    for t in range(2 * n):
        chain = transport_chain(n, t)
        lower, upper = transport_endpoints(n, t)
        require((chain[0], chain[-1]) == (lower, upper), (n, t, "endpoints"))
        require(len(chain) - 1 == transport_length(n, t), (n, t, "length"))
        for word in chain:
            so.validate_path_word(n, word)
        for left, right in zip(chain, chain[1:]):
            require(right in research.local_covers(left), (n, t, left, right))
            require(research.area(right) == research.area(left) + 1, (n, t, "area"))
        require(research.area(upper) - research.area(lower) == len(chain) - 1,
                (n, t, "area length"))
        records.append({"t": t, "lower": lower, "upper": upper,
                        "length": len(chain) - 1, "words": chain})
        edges += len(chain) - 1
        vertices += len(chain)
    require(edges == 2 * n * (n - 1), (n, edges))
    require(vertices == 2 * n * n, (n, vertices))
    return {
        "n": n,
        "chains": 2 * n,
        "edges_with_multiplicity": edges,
        "vertices_with_multiplicity": vertices,
        "transport_records_sha256": canonical_digest(records),
    }


def verify_transport_case(n: int) -> dict:
    """Exact finite regression of the proved overlap and component formulas."""
    require(type(n) is int and 1 <= n <= 16, n)
    result = verify_chain_formulas(n)
    chains = [transport_chain(n, t) for t in range(2 * n)]
    vertex_sets = [set(chain) for chain in chains]
    edge_sets = [set(zip(chain, chain[1:])) for chain in chains]
    all_edges = collections.Counter(edge for edges in edge_sets for edge in edges)
    all_vertices = collections.Counter(word for words in vertex_sets for word in words)
    if n >= 3:
        intersections = {}
        for a in range(2 * n):
            for b in range(a + 1, 2 * n):
                shared = vertex_sets[a] & vertex_sets[b]
                if shared:
                    intersections[a, b] = shared
        require(set(intersections) == {(0, 2), (1, 2 * n - 1)}, (n, intersections.keys()))
        require(intersections[0, 2] == {br.principal_word(n, 1)}, (n, "W1"))
        require(intersections[1, 2 * n - 1] == vertex_sets[1], (n, "prefix"))
        require(edge_sets[1] <= edge_sets[-1], (n, "edge prefix"))
        repeated_edges = {edge for edge, multiplicity in all_edges.items() if multiplicity > 1}
        require(repeated_edges == edge_sets[1], (n, "repeated edges"))
        require(max(all_edges.values()) == 2 and max(all_vertices.values()) == 2, n)
        require(len(all_edges) == (n - 1) * (2 * n - 1), (n, "unique edges"))
        require(len(all_vertices) == (n - 1) * (2 * n + 1), (n, "unique vertices"))
        components = disjoint_transport_chains(n)
        component_words = [word for chain in components for word in chain]
        require(len(components) == 2 * n - 2, n)
        require(len(component_words) == len(set(component_words)) == len(all_vertices), n)
        require(set(component_words) == set(all_vertices), n)
        require(sum(len(chain) - 1 for chain in components) == len(all_edges), n)
        result.update({
            "unique_edges": len(all_edges),
            "unique_vertices": len(all_vertices),
            "repeated_edges": len(repeated_edges),
            "shared_vertex_excess": 2 * n * n - len(all_vertices),
            "disjoint_components": len(components),
            "overlap_classes": ["0 and 2 share W_1", "1 is a prefix of 2n-1"],
        })
    elif n == 2:
        require(chains[0] == chains[2] and chains[1] == chains[3], chains)
        require(len(all_edges) == 2 and len(all_vertices) == 4, (n, all_edges, all_vertices))
        result.update({"unique_edges": 2, "unique_vertices": 4,
                       "order_two_exception": "chains 0,2 coincide and chains 1,3 coincide"})
    else:
        require(chains == [["NN"], ["NE"]], chains)
        result.update({"unique_edges": 0, "unique_vertices": 2})
    return result


def verify_formula_range(min_n: int, max_n: int) -> dict:
    require(type(min_n) is int and type(max_n) is int and 1 <= min_n <= max_n <= 100,
            (min_n, max_n))
    rows = [verify_chain_formulas(n) for n in range(min_n, max_n + 1)]
    return {
        "orders_checked": [min_n, max_n],
        "orders_count": len(rows),
        "chains_checked": sum(row["chains"] for row in rows),
        "edges_checked_with_multiplicity": sum(row["edges_with_multiplicity"] for row in rows),
        "vertices_checked_with_multiplicity": sum(row["vertices_with_multiplicity"] for row in rows),
        "general_counts": "edges=2n(n-1), vertices=2n^2 before overlap removal",
        "finite_checks_are_not_general_proof": True,
    }


def build_analysis(case_max_n: int = 10, formula_max_n: int = 60) -> dict:
    require(type(case_max_n) is int and 2 <= case_max_n <= 16, case_max_n)
    require(type(formula_max_n) is int and case_max_n < formula_max_n <= 100,
            (case_max_n, formula_max_n))
    return {
        "metadata": {
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "old_official_family_modified": False,
            "general_proof": "文档/定理/轨道间N块运输.md",
            "arbitrary_order_saturated_transports": True,
            "disjoint_transport_components_for_n_at_least_3": "2n-2",
            "unique_transport_vertices_for_n_at_least_3": "(n-1)(2n+1)",
            "rank_symmetric_target_string_family": False,
            "new_official_chains_added": 0,
            "official_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "generation": {"case_max_n": case_max_n, "formula_max_n": formula_max_n},
        "case_regression": [verify_transport_case(n) for n in range(1, case_max_n + 1)],
        "closed_formula_regression": verify_formula_range(case_max_n + 1, formula_max_n),
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(generation.get("case_max_n"), generation.get("formula_max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["closed_formula_regression"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case-max-n", type=int, default=10)
    parser.add_argument("--formula-max-n", type=int, default=60)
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
    result = build_analysis(args.case_max_n, args.formula_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output), "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
