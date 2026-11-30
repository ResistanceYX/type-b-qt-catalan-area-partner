#!/usr/bin/env python3
"""Terminal covers and the exact path-cover obstruction for orbit transport.

Round 48 completes the N-block cover coordinates by the final-E operation.
On the distinct Round-47 transport vertices, every internal terminal edge is
classified by two shadows.  Adding these edges does not reduce the minimum
number of vertex-disjoint saturated paths needed to cover the induced graph.
Every path through the unique zero-area word is shorter than n^2+1.

The construction is target-independent: no target coefficient, solver, or old
official chain family is read.  Finite executions are regressions of the
arbitrary-order proof in 文档/定理/末步影子与路径覆盖.md.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import orbit_transport as ot
from typeb.core import research
from typeb.rowmotion import singleton_orbit as so


class VerificationError(ValueError):
    """A block cover, terminal shadow, path cover, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_digest(records: object) -> str:
    text = json.dumps(records, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def terminal_block_cover(blocks: tuple[int, ...]) -> tuple[int, ...]:
    """Final E->N: delete the zero last block and increment its predecessor."""
    require(len(blocks) >= 2 and blocks[-1] == 0, blocks)
    changed = list(blocks[:-1])
    changed[-1] += 1
    return tuple(changed)


def terminal_cover(word: str) -> str:
    blocks = ot.blocks_of_word(word)
    image = so.word_from_blocks(terminal_block_cover(blocks))
    require(image == word[:-1] + "N", (word, image))
    return image


def all_block_covers(word: str) -> list[str]:
    """All covers, using only positive-block shifts and the terminal block rule."""
    blocks = ot.blocks_of_word(word)
    images = [so.word_from_blocks(ot.shift_block(blocks, k))
              for k in range(1, len(blocks)) if blocks[k] > 0]
    if blocks[-1] == 0:
        images.append(so.word_from_blocks(terminal_block_cover(blocks)))
    return images


def verify_block_cover_range(max_n: int = 6) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 7, max_n)
    paths_checked = edges_checked = terminal_edges = 0
    for n in range(1, max_n + 1):
        for word in research.enumerate_paths(n):
            blocks = ot.blocks_of_word(word)
            actual = research.local_covers(word)
            encoded = all_block_covers(word)
            require(len(encoded) == len(set(encoded)), (n, word, "duplicate block cover"))
            require(set(actual) == set(encoded), (n, word, set(actual) ^ set(encoded)))
            require(len(actual) == len(encoded), (n, word, "cover multiplicity"))
            for image in encoded:
                require(research.area(image) == research.area(word) + 1,
                        (n, word, image, "area"))
                if image.count("E") == word.count("E"):
                    require(len(ot.blocks_of_word(image)) == len(blocks), (n, word, image))
                else:
                    require(word.endswith("E") and image == terminal_cover(word),
                            (n, word, image, "terminal"))
                    require(image.count("E") == word.count("E") - 1,
                            (n, word, image, "E decrement"))
                    terminal_edges += 1
            paths_checked += 1
            edges_checked += len(encoded)
    return {
        "orders_checked": [1, max_n],
        "paths_checked": paths_checked,
        "covers_checked": edges_checked,
        "terminal_covers_checked": terminal_edges,
        "complete_block_rule_equals_local_cover_rule": True,
        "finite_checks_are_not_general_proof": True,
    }


def transport_components(n: int) -> dict[str, list[str]]:
    """Named copy of the 2n-2 distinct Round-47 components, n>=3."""
    require(type(n) is int and n >= 3, n)
    chains = [ot.transport_chain(n, t) for t in range(2 * n)]
    components = {"A": chains[0] + chains[2][1:], "B": chains[-1]}
    for t in range(3, 2 * n - 1):
        components[f"C{t}"] = chains[t]
    require(len(components) == 2 * n - 2, n)
    return components


def expected_terminal_records(n: int) -> list[tuple[str, int, str, int]]:
    """The two proved shadows, in deterministic component/index order."""
    require(type(n) is int and n >= 3, n)
    first = [("B", i, "A", i) for i in range(2 * n - 2)]
    second = [(f"C{2*n-3}", i, f"C{2*n-2}", i - 1) for i in range(1, n)]
    return first + second


def build_augmented_graph(n: int) -> dict:
    components = transport_components(n)
    owner = {}
    for label, chain in components.items():
        for word in chain:
            require(word not in owner, (n, word, owner.get(word), label))
            owner[word] = label
    transport_edges = []
    terminal_records = []
    for label, chain in components.items():
        transport_edges.extend((label, i, label, i + 1) for i in range(len(chain) - 1))
        for i, word in enumerate(chain):
            if not word.endswith("E"):
                continue
            image = terminal_cover(word)
            if image in owner:
                target_label = owner[image]
                target_index = components[target_label].index(image)
                terminal_records.append((label, i, target_label, target_index))
    return {
        "components": components,
        "owner": owner,
        "transport_edges": transport_edges,
        "terminal_records": terminal_records,
        "all_edges": transport_edges + terminal_records,
    }


def edge_words(graph: dict, edge: tuple[str, int, str, int]) -> tuple[str, str]:
    source, i, target, j = edge
    return graph["components"][source][i], graph["components"][target][j]


def verify_path_cover(graph: dict, cover: list[list[str]]) -> None:
    components = graph["components"]
    expected = {word for chain in components.values() for word in chain}
    flat = [word for path in cover for word in path]
    require(len(flat) == len(set(flat)) == len(expected), "path cover is not a partition")
    require(set(flat) == expected, "path cover changes the vertex set")
    edges = {edge_words(graph, edge) for edge in graph["all_edges"]}
    for path in cover:
        require(path, "empty path")
        require(all(edge in edges for edge in zip(path, path[1:])), "non-graph path edge")
        areas = [research.area(word) for word in path]
        require(areas == list(range(areas[0], areas[0] + len(path))), "non-saturated path")


def verify_shadow_case(n: int) -> dict:
    require(type(n) is int and n >= 3, n)
    graph = build_augmented_graph(n)
    components = graph["components"]
    A, B = components["A"], components["B"]
    P, D = components[f"C{2*n-3}"], components[f"C{2*n-2}"]
    require((len(A), len(B), len(P), len(D)) ==
            (2 * n - 2, n * (n - 1) // 2 + 1, n, n), n)

    actual = graph["terminal_records"]
    expected = expected_terminal_records(n)
    require(actual == expected, (n, actual, expected))
    require(len(actual) == 3 * n - 3, (n, len(actual)))
    for edge in actual:
        source, target = edge_words(graph, edge)
        require(target == terminal_cover(source), (n, edge))
        require(research.area(target) == research.area(source) + 1, (n, edge, "area"))
        require(target.count("E") == source.count("E") - 1, (n, edge, "E"))

    # Predecessors giving the exact path-cover lower bound for A+B and P+D.
    predecessors = {word: [] for word in graph["owner"]}
    for edge in graph["all_edges"]:
        source, target = edge_words(graph, edge)
        predecessors[target].append(source)
    require(predecessors[B[0]] == [], (n, "zero-area predecessor"))
    require(predecessors[A[0]] == [B[0]] and predecessors[B[1]] == [B[0]],
            (n, "A/B branch"))
    require(predecessors[P[0]] == [], (n, "P predecessor"))
    require(predecessors[D[0]] == [P[1]] and predecessors[P[2]] == [P[1]],
            (n, "P/D branch"))

    verify_path_cover(graph, list(components.values()))
    zero_switch = [[B[0]] + A, B[1:]]
    tail_switch = [P[:2] + D, P[2:]]
    verify_path_cover(graph, zero_switch + tail_switch +
                      [chain for label, chain in components.items()
                       if label not in {"A", "B", f"C{2*n-3}", f"C{2*n-2}"}])

    zero_paths = [B] + [B[:i + 1] + A[i:] for i in range(len(A))]
    available_edges = {edge_words(graph, item) for item in graph["all_edges"]}
    for path in zero_paths:
        require(all(edge in available_edges for edge in zip(path, path[1:])),
                (n, "zero path"))
    bound = max(map(len, zero_paths))
    require(bound == max(len(B), len(A) + 1), (n, bound))
    require(B[0] == "NE" * n and research.area(B[0]) == 0, (n, "zero-area anchor"))
    require(bound < n * n + 1, (n, bound))

    word_records = [edge_words(graph, edge) for edge in actual]
    return {
        "n": n,
        "components": len(components),
        "vertices": len(graph["owner"]),
        "transport_edges": len(graph["transport_edges"]),
        "internal_terminal_edges": len(actual),
        "augmented_edges": len(graph["all_edges"]),
        "first_shadow_vertices": len(A),
        "second_shadow_edges": n - 1,
        "minimum_saturated_path_cover": 2 * n - 2,
        "zero_area_path_vertex_upper_bound": bound,
        "target_longest_string_vertices": n * n + 1,
        "terminal_edge_records_sha256": canonical_digest(word_records),
        "augmented_edge_records_sha256": canonical_digest(
            [edge_words(graph, edge) for edge in graph["all_edges"]]),
        "finite_checks_are_not_general_proof": True,
    }


def verify_shadow_range(min_n: int, max_n: int) -> dict:
    require(type(min_n) is int and type(max_n) is int and 3 <= min_n <= max_n <= 80,
            (min_n, max_n))
    rows = [verify_shadow_case(n) for n in range(min_n, max_n + 1)]
    return {
        "orders_checked": [min_n, max_n],
        "orders_count": len(rows),
        "vertices_checked": sum(row["vertices"] for row in rows),
        "terminal_edges_checked": sum(row["internal_terminal_edges"] for row in rows),
        "augmented_edges_checked": sum(row["augmented_edges"] for row in rows),
        "path_cover_formula": "2n-2",
        "internal_terminal_formula": "3n-3",
        "zero_area_path_bound": "max(n(n-1)/2+1,2n-1)<n^2+1",
        "finite_checks_are_not_general_proof": True,
    }


def build_analysis(case_max_n: int = 10, formula_max_n: int = 40) -> dict:
    require(type(case_max_n) is int and 3 <= case_max_n <= 16, case_max_n)
    require(type(formula_max_n) is int and case_max_n < formula_max_n <= 80,
            (case_max_n, formula_max_n))
    return {
        "metadata": {
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "old_official_family_modified": False,
            "general_proof": "文档/定理/末步影子与路径覆盖.md",
            "complete_N_block_cover_coordinates": True,
            "internal_terminal_edges_for_n_at_least_3": "3n-3",
            "minimum_path_cover_of_augmented_transport_graph": "2n-2",
            "zero_area_longest_string_realizable_inside_augmented_graph": False,
            "round_47_center_obstruction_corrected": True,
            "new_official_chains_added": 0,
            "official_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "generation": {"case_max_n": case_max_n, "formula_max_n": formula_max_n},
        "block_cover_regression": verify_block_cover_range(6),
        "case_regression": [verify_shadow_case(n) for n in range(3, case_max_n + 1)],
        "closed_formula_regression": verify_shadow_range(case_max_n + 1, formula_max_n),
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
