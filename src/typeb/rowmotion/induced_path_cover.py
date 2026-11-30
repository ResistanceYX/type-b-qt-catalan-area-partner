#!/usr/bin/env python3
"""Round 50: all induced covers and the exact path-cover minimum.

On the Round-49 union of the old transport vertices and the column tail, the
full induced cover graph has minimum vertex-disjoint saturated path cover
2*n-3 for every n>=5.  An explicit cover contains the n^2+1 vertex chain H_n.
The lower bound is an elementary entry-deficiency certificate, not finite
matching or an optimization result.

The construction reads no target coefficient, uses no solver, and does not
modify the old official chain family.  Computations are regressions of the
arbitrary-order proof, not substitutes for it.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import half_poset_extension as hpe
from typeb.core import research
from typeb.rowmotion import singleton_orbit as so
from typeb.rowmotion import terminal_shadow as ts


Edge = tuple[str, str]


class VerificationError(ValueError):
    """An induced edge, source, certificate, cover, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_digest(records: object) -> str:
    text = json.dumps(records, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 5, n)


def blocks_word(n: int, blocks: tuple[int, ...]) -> str:
    validate_order(n)
    return so.word_from_blocks(blocks)


def extended_vertices(n: int) -> frozenset[str]:
    """Old transport vertices together with every strict column-tail word."""
    validate_order(n)
    return frozenset(hpe.transport_owner(n)) | frozenset(hpe.column_tail(n))


def induced_cover_edges(n: int) -> set[Edge]:
    """Independent direct computation of every cover inside the extended set."""
    vertices = extended_vertices(n)
    return {(word, image) for word in vertices
            for image in research.local_covers(word) if image in vertices}


def component_edges(n: int) -> set[Edge]:
    components = ts.transport_components(n)
    return {(chain[i], chain[i + 1]) for chain in components.values()
            for i in range(len(chain) - 1)}


def terminal_shadow_edges(n: int) -> set[Edge]:
    graph = ts.build_augmented_graph(n)
    return {ts.edge_words(graph, edge) for edge in graph["terminal_records"]}


def old_additional_edges(n: int) -> set[Edge]:
    """A's top to C3's bottom, and the R_i -> P_(i-1) ladder."""
    validate_order(n)
    components = ts.transport_components(n)
    A, C3 = components["A"], components["C3"]
    R, P = components[f"C{2*n-4}"], components[f"C{2*n-3}"]
    return {(A[-1], C3[0])} | {(R[i], P[i - 1]) for i in range(1, n)}


def column_tail_edges(n: int) -> set[Edge]:
    """All edges of B followed by the strict column tail, excluding B itself."""
    validate_order(n)
    B = ts.transport_components(n)["B"]
    tail = hpe.column_tail(n)
    return {(B[-1], tail[0])} | set(zip(tail, tail[1:]))


def additional_cross_edges(n: int) -> set[Edge]:
    """The three general induced old/new edges outside the column-tail path."""
    validate_order(n)
    components = ts.transport_components(n)
    D, R = components[f"C{2*n-5}"], components[f"C{2*n-4}"]
    U32 = blocks_word(n, hpe.U_blocks(n, 3, 2))
    U22 = blocks_word(n, hpe.U_blocks(n, 2, 2))
    U31 = blocks_word(n, hpe.U_blocks(n, 3, 1))
    return {(D[-1], U32), (R[-1], U22), (U31, R[-1])}


def order_five_exception_edges(n: int) -> set[Edge]:
    """Two additional induced edges at n=5; they do not change the certificate."""
    validate_order(n)
    if n != 5:
        return set()
    components = ts.transport_components(n)
    U43 = blocks_word(n, hpe.U_blocks(n, 4, 3))
    U42 = blocks_word(n, hpe.U_blocks(n, 4, 2))
    return {(components["C3"][-1], U43), (U42, components["C4"][1])}


def expected_edge_families(n: int) -> dict[str, set[Edge]]:
    validate_order(n)
    return {
        "component": component_edges(n),
        "terminal_shadow": terminal_shadow_edges(n),
        "old_additional": old_additional_edges(n),
        "column_tail": column_tail_edges(n),
        "additional_cross": additional_cross_edges(n),
        "order_five_exception": order_five_exception_edges(n),
    }


def expected_induced_edges(n: int) -> set[Edge]:
    return set().union(*expected_edge_families(n).values())


def expected_sources(n: int) -> set[str]:
    validate_order(n)
    components = ts.transport_components(n)
    return {components["B"][0]} | {components[f"C{t}"][0]
                                      for t in range(4, 2 * n - 3)}


def entry_certificate(n: int) -> tuple[set[str], set[str]]:
    """A uniform n>=5 certificate with |X|=2n+2 and five predecessors."""
    validate_order(n)
    components = ts.transport_components(n)
    A, B = components["A"], components["B"]
    R, P, Q = (components[f"C{2*n-k}"] for k in (4, 3, 2))
    S3 = blocks_word(n, hpe.S_blocks(n, 3))
    X = expected_sources(n) | {A[0], B[1], P[0], R[2], Q[0], P[2], R[4], S3}
    expected_predecessors = {B[0], R[1], P[1], R[3],
                             blocks_word(n, hpe.U_blocks(n, 3, 1))}
    return X, expected_predecessors


def verify_edge_classification(n: int) -> dict:
    """Compare every induced cover with the proved closed-form edge families."""
    validate_order(n)
    vertices = extended_vertices(n)
    families = expected_edge_families(n)
    expected_sizes = {
        "component": (n - 1) * (2 * n - 1),
        "terminal_shadow": 3 * n - 3,
        "old_additional": n,
        "column_tail": n * (n + 1) // 2,
        "additional_cross": 3,
        "order_five_exception": 2 if n == 5 else 0,
    }
    for name, edges in families.items():
        require(len(edges) == expected_sizes[name], (n, name, len(edges)))
        for left, right in edges:
            require(left in vertices and right in vertices, (n, name, left, right))
            require(right in research.local_covers(left), (n, name, left, right))
    names = list(families)
    for i, first in enumerate(names):
        for second in names[i + 1:]:
            require(not (families[first] & families[second]), (n, first, second))
    expected = set().union(*families.values())
    actual = induced_cover_edges(n)
    require(actual == expected, (n, "induced edge difference", actual ^ expected))
    edge_count = (5 * n * n + 3 * n + 2) // 2 + (2 if n == 5 else 0)
    require(len(actual) == edge_count, (n, len(actual), edge_count))
    return {
        "n": n,
        "vertices": len(vertices),
        "edges": len(actual),
        "family_sizes": {name: len(families[name]) for name in names},
        "edge_count_formula_for_n_at_least_6": "(5n^2+3n+2)/2",
        "order_five_additional_edges": 2 if n == 5 else 0,
        "complete_induced_classification_checked": True,
        "edge_set_sha256": canonical_digest(sorted(actual)),
    }


def verify_sources_and_entry_certificate(n: int) -> dict:
    """Check all sources and the exact predecessor set of the lower-bound set X."""
    validate_order(n)
    edges = expected_induced_edges(n)
    vertices = extended_vertices(n)
    predecessors = {word: set() for word in vertices}
    for left, right in edges:
        predecessors[right].add(left)
    sources = {word for word in vertices if not predecessors[word]}
    require(sources == expected_sources(n), (n, "sources", sources ^ expected_sources(n)))
    require(len(sources) == 2 * n - 6, (n, "source count"))
    X, expected_predecessors = entry_certificate(n)
    require(len(X) == 2 * n + 2, (n, "X size", len(X)))
    actual_predecessors = set().union(*(predecessors[word] for word in X))
    require(actual_predecessors == expected_predecessors,
            (n, "certificate predecessors", actual_predecessors ^ expected_predecessors))
    require(len(actual_predecessors) == 5, (n, "predecessor count"))
    deficiency = len(X) - len(actual_predecessors)
    require(deficiency == 2 * n - 3, (n, "deficiency", deficiency))
    return {
        "sources": len(sources),
        "source_formula": "2n-6",
        "certificate_vertices": len(X),
        "certificate_predecessors": len(actual_predecessors),
        "entry_deficiency": deficiency,
        "minimum_path_lower_bound": deficiency,
        "sources_sha256": canonical_digest(sorted(sources)),
        "certificate_sha256": canonical_digest(sorted(X)),
        "certificate_predecessors_sha256": canonical_digest(sorted(actual_predecessors)),
    }


def optimal_path_cover(n: int) -> list[list[str]]:
    """H, A*C3, C4,...,C_(2n-4), and the two truncated chains P^-,Q^-."""
    validate_order(n)
    components = ts.transport_components(n)
    middle = [components[f"C{t}"] for t in range(4, 2 * n - 3)]
    return [hpe.half_poset_chain(n), components["A"] + components["C3"]] + middle + [
        components[f"C{2*n-3}"][:-1], components[f"C{2*n-2}"][:-1],
    ]


def verify_optimal_path_cover(n: int) -> dict:
    """Verify the explicit cover and its matching entry-deficiency lower bound."""
    validate_order(n)
    cover = optimal_path_cover(n)
    vertices = extended_vertices(n)
    edges = expected_induced_edges(n)
    flat = [word for path in cover for word in path]
    require(len(cover) == 2 * n - 3, (n, "path count", len(cover)))
    require(len(flat) == len(set(flat)) == len(vertices), (n, "not a partition"))
    require(set(flat) == set(vertices), (n, "wrong cover vertices"))
    for path in cover:
        require(path, (n, "empty path"))
        areas = [research.area(word) for word in path]
        require(areas == list(range(areas[0], areas[0] + len(path))), (n, "not saturated"))
        require(set(zip(path, path[1:])) <= edges, (n, "non-induced path edge"))
    require(cover[0] == hpe.half_poset_chain(n), (n, "H changed"))
    require(len(cover[0]) == n * n + 1, (n, "longest chain length"))
    certificate = verify_sources_and_entry_certificate(n)
    require(certificate["minimum_path_lower_bound"] == len(cover), (n, "bounds disagree"))
    return {
        "paths": len(cover),
        "vertices": len(flat),
        "minimum_saturated_path_cover": len(cover),
        "contains_n2_plus_1_vertex_chain": True,
        "round49_2n_minus_2_cover_is_nonminimal": True,
        "entry_deficiency_certificate": certificate,
        "cover_sha256": canonical_digest(cover),
    }


def verify_case(n: int) -> dict:
    edges = verify_edge_classification(n)
    cover = verify_optimal_path_cover(n)
    return {
        "n": n,
        "edge_classification": edges,
        "optimal_cover": cover,
        "finite_checks_are_not_general_proof": True,
    }


def verify_formula_range(min_n: int, max_n: int) -> dict:
    require(type(min_n) is int and type(max_n) is int and 5 <= min_n <= max_n <= 60,
            (min_n, max_n))
    rows = [verify_case(n) for n in range(min_n, max_n + 1)]
    return {
        "orders_checked": [min_n, max_n],
        "orders_count": len(rows),
        "vertices_checked": sum(row["edge_classification"]["vertices"] for row in rows),
        "induced_edges_checked": sum(row["edge_classification"]["edges"] for row in rows),
        "path_cover_vertices_checked": sum(row["optimal_cover"]["vertices"] for row in rows),
        "minimum_path_cover_formula_for_n_at_least_5": "2n-3",
        "contains_longest_chain": True,
        "finite_checks_are_not_general_proof": True,
    }


def build_analysis(case_max_n: int = 10, formula_max_n: int = 40) -> dict:
    require(type(case_max_n) is int and 6 <= case_max_n <= 14, case_max_n)
    require(type(formula_max_n) is int and case_max_n < formula_max_n <= 60,
            (case_max_n, formula_max_n))
    return {
        "metadata": {
            "witness_kind": "induced-cover-entry-deficiency-round50-v1",
            "round": 50,
            "date": "2026-11-30",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "old_official_family_modified": False,
            "general_proof": "文档/定理/诱导覆盖与入口亏格.md",
            "complete_induced_cover_classification": True,
            "minimum_path_cover_for_n_at_least_5": "2n-3",
            "optimal_cover_contains_round49_longest_chain": True,
            "round49_2n_minus_2_cover_nonminimal": True,
            "new_official_chains_added": 0,
            "official_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "generation": {"case_max_n": case_max_n, "formula_max_n": formula_max_n},
        "case_regression": [verify_case(n) for n in range(5, case_max_n + 1)],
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
    parser.add_argument("--formula-max-n", type=int, default=40)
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
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
