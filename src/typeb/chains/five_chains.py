#!/usr/bin/env python3
"""Five explicit, pairwise disjoint chains for every n>=5.

The two new chains start from hard-coded order-five saturated chains and use
explicit NDN extensions.  Their construction reads no target coefficients and
uses no solver.  The order-five chains were discovered by inspecting an earlier
target-guided decomposition; that discovery provenance is not a proof input.

For n>=5 the principal, hybrid-boundary, stable-missing, A and modified-B chains
are pairwise disjoint.  Closed word formulas, root-coordinate certificates and
the general N-block disjointness proof are the theorem; finite regressions are
checks only.  The five chains cover 5*n^2-8*n-3 vertices, not all of E_n.
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path

from typeb.chains import principal_chains
from typeb.core import research
from typeb.chains import triple_chains


A_BASE_CHAIN = [
    "NNENEENNEE",
    "NNNEEENNEE",
    "NNNEENENEE",
    "NNNEENENEN",
    "NNNEENENNE",
    "NNNENEENNE",
    "NNNENENENE",
    "NNNNEENENE",
    "NNNNEENNEE",
    "NNNNEENNEN",
    "NNNNEENNNE",
    "NNNNEENNNN",
]

B_BASE_CHAIN = [
    "NNEENENNEE",
    "NNEENNENEE",
    "NNEENNNEEE",
    "NNEENNNEEN",
    "NNEENNNENE",
    "NNEENNNNEE",
    "NNEENNNNEN",
    "NNEENNNNNE",
    "NNEENNNNNN",
    "NNENENNNNN",
    "NNNEENNNNN",
    "NNNENENNNN",
]


def _word3(a: int, b: int, c: int, d: int) -> str:
    assert min(a, b, c, d) >= 0
    return "N" * a + "E" + "N" * b + "E" + "N" * c + "E" + "N" * d


def _word2(a: int, b: int, d: int) -> str:
    assert min(a, b, d) >= 0
    return "N" * a + "E" + "N" * b + "E" + "N" * d


def a_top(n: int) -> str:
    assert n >= 5
    return _word2(n - 1, 0, n - 1)


def b_top(n: int) -> str:
    assert n >= 5
    return _word2(n - 2, 1, n - 1)


def a_extension(n: int) -> list[str]:
    """Closed form of the diagonal A interval at its NDN step to order n."""
    assert n >= 6
    moving_first_e = [
        _word3(1 + k, n - 2 - k, 0, n - 2)
        for k in range(n - 2)
    ]
    middle = _word3(n - 2, 1, 1, n - 3)
    moving_last_e = [
        _word3(n - 1, 0, 1 + h, n - 3 - h)
        for h in range(n - 2)
    ]
    extension = moving_first_e + [middle] + moving_last_e + [a_top(n)]
    assert len(extension) == 2 * n - 2
    assert extension[0] == "NE" + a_top(n - 1)
    return extension


def b_extension(n: int) -> list[str]:
    """Closed form after delaying root (1,n-2) behind (2,n-1),(2,n)."""
    assert n >= 6
    moving_first_e = [
        _word3(1 + k, n - 3 - k, 1, n - 2)
        for k in range(n - 2)
    ]
    delayed_prefix = [
        _word3(n - 2, 0, 1 + h, n - 2 - h)
        for h in (1, 2)
    ]
    moving_last_e = [
        _word3(n - 2, 1, 2 + h, n - 4 - h)
        for h in range(n - 3)
    ]
    extension = moving_first_e + delayed_prefix + moving_last_e + [b_top(n)]
    assert len(extension) == 2 * n - 2
    assert extension[0] == "NE" + b_top(n - 1)
    return extension


def a_chain(n: int) -> list[str]:
    assert n >= 5
    chain = list(A_BASE_CHAIN)
    for order in range(6, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + a_extension(order)
    return chain


def b_chain(n: int) -> list[str]:
    assert n >= 5
    chain = list(B_BASE_CHAIN)
    for order in range(6, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + b_extension(order)
    return chain


def roots_a(n: int) -> list[tuple[int, int]]:
    assert n >= 6
    return (
        [(0, j) for j in range(1, n - 2)]
        + [(2, n - 1), (0, n - 2)]
        + [(2, j) for j in range(n, 2 * n - 2)]
    )


def roots_b_modified(n: int) -> list[tuple[int, int]]:
    assert n >= 6
    return (
        [(0, j) for j in range(1, n - 2)]
        + [(2, n - 1), (2, n), (1, n - 2)]
        + [(2, j) for j in range(n + 1, 2 * n - 2)]
    )


def roots_b_diagonal(n: int) -> list[tuple[int, int]]:
    """The unchanged order, retained only to certify its precise obstruction."""
    assert n >= 6
    return (
        [(0, j) for j in range(1, n - 2)]
        + [(1, n - 2), (2, n - 1)]
        + [(2, j) for j in range(n, 2 * n - 2)]
    )


def interval_from_roots(lower: str, roots: list[tuple[int, int]]) -> list[str]:
    """Independent local-cover implementation of a specified root sequence."""
    out = [lower]
    for root in roots:
        candidates = []
        for upper in research.local_covers(out[-1]):
            difference = research.path_cells(upper) - research.path_cells(out[-1])
            if difference == {root}:
                candidates.append(upper)
        assert len(candidates) == 1, (out[-1], root, candidates)
        out.append(candidates[0])
    return out


def _added_roots(chain: list[str]) -> list[tuple[int, int]]:
    return [
        next(iter(research.path_cells(upper) - research.path_cells(lower)))
        for lower, upper in zip(chain, chain[1:])
    ]


def _verify_extension(n: int, family: str) -> dict:
    extension = a_extension(n) if family == "A" else b_extension(n)
    expected_roots = roots_a(n) if family == "A" else roots_b_modified(n)
    assert len(extension) == len(set(extension)) == 2 * n - 2
    for lower, upper in zip(extension, extension[1:]):
        assert upper in research.local_covers(lower)
    areas = [research.area(word) for word in extension]
    assert areas == list(range(areas[0], areas[0] + len(extension)))
    assert _added_roots(extension) == expected_roots
    assert extension[-1] == (a_top(n) if family == "A" else b_top(n))
    return {
        "n": n,
        "family": family,
        "vertices": len(extension),
        "area_bottom": areas[0],
        "area_top": areas[-1],
        "saturated": True,
        "closed_word_form": True,
        "root_coordinate_certificate": True,
    }


def verify_extension_formulas(max_n: int = 20) -> list[dict]:
    assert max_n >= 6
    return [
        _verify_extension(n, family)
        for n in range(6, max_n + 1)
        for family in ("A", "B")
    ]


def verify_root_order_equivalence(max_n: int = 9) -> list[dict]:
    """Finite cross-check against local covers, not the general proof."""
    assert max_n >= 6
    reports = []
    for n in range(6, max_n + 1):
        for family, closed, roots, old_top in (
            ("A", a_extension, roots_a, a_top),
            ("B", b_extension, roots_b_modified, b_top),
        ):
            interval = interval_from_roots("NE" + old_top(n - 1), roots(n))
            assert interval == closed(n)
            reports.append({
                "n": n,
                "family": family,
                "vertices": len(interval),
                "matches_closed_form": True,
            })
    return reports


def unchanged_diagonal_obstruction_regression(max_n: int = 9) -> list[dict]:
    """Exact overlap of diagonal A with unchanged diagonal B, before the fix."""
    assert max_n >= 6
    reports = []
    for n in range(6, max_n + 1):
        diagonal_a = interval_from_roots("NE" + a_top(n - 1), roots_a(n))
        diagonal_b = interval_from_roots("NE" + b_top(n - 1), roots_b_diagonal(n))
        overlap = sorted(set(diagonal_a) & set(diagonal_b))
        expected = [
            _word3(n - 2, 1, 0, n - 2),
            _word3(n - 2, 1, 1, n - 3),
        ]
        assert overlap == expected
        assert [research.area(word) for word in overlap] == [
            n * n - 3 * n - 1,
            n * n - 3 * n,
        ]
        reports.append({
            "n": n,
            "intersection_size": 2,
            "words": overlap,
            "areas": [research.area(word) for word in overlap],
            "modified_b_avoids_this_overlap": not (set(diagonal_a) & set(b_extension(n))),
        })
    return reports


def _chain_report(name: str, chain: list[str], m: int, r: int) -> dict:
    n = len(chain[0]) // 2
    assert len(chain) == len(set(chain))
    areas = [research.area(word) for word in chain]
    assert areas == list(range(m, m + len(chain)))
    for lower, upper in zip(chain, chain[1:]):
        assert upper in research.local_covers(lower)
    assert n * n + 1 - 2 * m - len(chain) == 2 * r
    return {
        "name": name,
        "m": m,
        "L": len(chain),
        "r": r,
        "bottom": chain[0],
        "top": chain[-1],
        "saturated": True,
        "paths": chain,
    }


def expected_parameters(n: int) -> list[tuple[str, int, int, int]]:
    """Return (name,m,L,r), with L=(n-1)^2-4 for both new chains."""
    assert n >= 5
    return [
        ("principal", 0, n * n + 1, 0),
        ("hybrid_boundary", 1, (n - 1) ** 2, n - 1),
        ("stable_missing", 2, (n - 1) ** 2, n - 2),
        ("A", 3, (n - 1) ** 2 - 4, n - 1),
        ("modified_B", 2, (n - 1) ** 2 - 4, n),
    ]


def five_chains(n: int) -> list[list[str]]:
    assert n >= 5
    return [
        principal_chains.principal_chain(n),
        triple_chains.hybrid_boundary_chain(n),
        triple_chains.explicit_stable_missing_chain(n),
        a_chain(n),
        b_chain(n),
    ]


def five_case(n: int, enumerate_legal: bool = True) -> dict:
    assert n >= 5
    chains = five_chains(n)
    reports = [
        _chain_report(name, chain, m, r)
        for chain, (name, m, length, r) in zip(chains, expected_parameters(n))
    ]
    assert all(report["L"] == length for report, (_, _, length, _) in zip(reports, expected_parameters(n)))
    legal = set(research.enumerate_paths(n)) if enumerate_legal else None
    if legal is not None:
        assert all(set(report["paths"]) <= legal for report in reports)
    intersections = {}
    for i, j in itertools.combinations(range(5), 2):
        left, right = reports[i], reports[j]
        overlap = set(left["paths"]) & set(right["paths"])
        assert not overlap, (n, left["name"], right["name"], sorted(overlap))
        intersections[left["name"] + "__" + right["name"]] = 0
    combined = sum(report["L"] for report in reports)
    assert combined == 5 * n * n - 8 * n - 3
    if legal is not None:
        assert combined < len(legal)
    return {
        "n": n,
        "chains": reports,
        "pairwise_intersections": intersections,
        "pairwise_disjoint": True,
        "combined_vertices": combined,
        "total_paths": len(legal) if legal is not None else None,
        "complete_decomposition": False,
    }


def build_analysis(max_n: int = 9, formula_max_n: int = 20) -> dict:
    assert max_n >= 6 and formula_max_n >= max_n
    return {
        "metadata": {
            "construction_reads_target_coefficients": False,
            "solver_used": False,
            "discovery_provenance": (
                "The hard-coded order-five A and B chains were selected from an earlier "
                "target-guided decomposition. The general construction uses only these "
                "explicit words and target-independent NDN recurrences."
            ),
            "general_results": [
                "A and modified-B NDN extensions have closed word forms and root certificates.",
                "Delaying (1,n-2) behind (2,n-1),(2,n) removes the two-word A/B overlap.",
                "The principal, hybrid-boundary, stable-missing, A and modified-B chains are pairwise disjoint for every n>=5.",
            ],
            "evidence_boundary": (
                "The five chains cover 5*n^2-8*n-3 vertices, not all binomial(2n,n) paths. "
                "No natural area partner or complete decomposition is claimed."
            ),
        },
        "extension_formula_regression": verify_extension_formulas(formula_max_n),
        "root_order_equivalence_regression": verify_root_order_equivalence(max_n),
        "unchanged_diagonal_obstruction_regression": unchanged_diagonal_obstruction_regression(max_n),
        "cases": [five_case(n) for n in range(5, max_n + 1)],
    }


def verify_witness(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    cases_checked = 0
    chains_checked = 0
    for case in data["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        occupied = set()
        assert len(case["chains"]) == 5
        for chain, (name, m, length, r) in zip(case["chains"], expected_parameters(n)):
            assert chain["name"] == name
            report = _chain_report(name, chain["paths"], m, r)
            assert report["L"] == length == chain["L"]
            assert report["top"] == chain["top"]
            assert set(chain["paths"]) <= legal
            assert not (occupied & set(chain["paths"]))
            occupied.update(chain["paths"])
            chains_checked += 1
        assert len(occupied) == case["combined_vertices"] == 5 * n * n - 8 * n - 3
        assert len(occupied) < len(legal)
        assert not case["complete_decomposition"]
        assert set(case["pairwise_intersections"].values()) == {0}
        cases_checked += 1
    return {"cases_checked": cases_checked, "chains_checked": chains_checked}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)
    verify_parser = subparsers.add_parser("verify")
    verify_parser.add_argument("--max-n", type=int, default=9)
    verify_parser.add_argument("--formula-max-n", type=int, default=20)
    analyze_parser = subparsers.add_parser("analyze")
    analyze_parser.add_argument("--max-n", type=int, default=9)
    analyze_parser.add_argument("--formula-max-n", type=int, default=20)
    analyze_parser.add_argument("--save", type=Path)
    witness_parser = subparsers.add_parser("verify-witness")
    witness_parser.add_argument("--witness", type=Path, required=True)
    args = parser.parse_args()

    if args.command == "verify":
        result = build_analysis(args.max_n, args.formula_max_n)
        print(json.dumps({
            "formula_rows": len(result["extension_formula_regression"]),
            "root_order_rows": len(result["root_order_equivalence_regression"]),
            "unchanged_diagonal_obstruction_rows": len(result["unchanged_diagonal_obstruction_regression"]),
            "cases": [{
                "n": case["n"],
                "chains": len(case["chains"]),
                "combined_vertices": case["combined_vertices"],
                "total_paths": case["total_paths"],
                "pairwise_disjoint": case["pairwise_disjoint"],
                "complete_decomposition": case["complete_decomposition"],
            } for case in result["cases"]],
        }, indent=2))
    elif args.command == "analyze":
        result = build_analysis(args.max_n, args.formula_max_n)
        text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
        if args.save:
            args.save.write_text(text, encoding="utf-8")
        print(json.dumps({
            "cases": len(result["cases"]),
            "formula_rows": len(result["extension_formula_regression"]),
            "root_order_rows": len(result["root_order_equivalence_regression"]),
            "unchanged_diagonal_obstruction_rows": len(result["unchanged_diagonal_obstruction_regression"]),
        }, indent=2))
    else:
        print(json.dumps(verify_witness(args.witness), indent=2))


if __name__ == "__main__":
    main()
