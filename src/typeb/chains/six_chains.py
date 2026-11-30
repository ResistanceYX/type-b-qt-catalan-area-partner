#!/usr/bin/env python3
"""Six explicit, pairwise disjoint chains for every n>=6.

The new C chain starts from a hard-coded order-six chain and uses the diagonal
NDN recurrence.  It was discovered in an earlier target-guided decomposition;
the general construction itself reads only the explicit base words and closed
formulas, never new-order targets or a solver.  Its parameters are nonstable:
(m,L,r)=(3,(n-1)^2-10,n+2).

Together with the five chains from src/typeb/chains/five_chains.py it gives six pairwise
disjoint saturated chains covering 6*n^2-10*n-12 vertices.  This is still not
a complete path decomposition or a natural area partner.
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path

from typeb.chains import five_chains
from typeb.core import research


C_BASE_CHAIN = [
    "NNEENENNEENN",
    "NNEENENNENEN",
    "NNEENENNENNE",
    "NNEENENNENNN",
    "NNEENENNNENN",
    "NNEENENNNNEN",
    "NNEENENNNNNE",
    "NNEENNENNNNE",
    "NNEENNENNNNN",
    "NNEENNNENNNN",
    "NNEENNNNENNN",
    "NNEENNNNNENN",
    "NNEENNNNNNEN",
    "NNEENNNNNNNE",
    "NNEENNNNNNNN",
]


def c_top(n: int) -> str:
    assert n >= 6
    return five_chains._word2(n - 4, 0, n + 2)


def c_extension(n: int) -> list[str]:
    """Closed diagonal NDN extension from NE*T^C_(n-1) to T^C_n."""
    assert n >= 7
    moving_first_e = [
        five_chains._word3(1 + k, n - 5 - k, 0, n + 1)
        for k in range(n - 5)
    ]
    middle = five_chains._word3(n - 5, 1, 1, n)
    moving_last_e = [
        five_chains._word3(n - 4, 0, 1 + h, n - h)
        for h in range(n + 1)
    ]
    extension = moving_first_e + [middle] + moving_last_e + [c_top(n)]
    assert len(extension) == 2 * n - 2
    assert extension[0] == "NE" + c_top(n - 1)
    return extension


def c_chain(n: int) -> list[str]:
    assert n >= 6
    chain = list(C_BASE_CHAIN)
    for order in range(7, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + c_extension(order)
    return chain


def roots_c(n: int) -> list[tuple[int, int]]:
    assert n >= 7
    return (
        [(0, j) for j in range(1, n - 5)]
        + [(2, n - 4), (0, n - 5)]
        + [(2, j) for j in range(n - 3, 2 * n - 2)]
    )


def _verify_extension(n: int) -> dict:
    extension = c_extension(n)
    assert len(extension) == len(set(extension)) == 2 * n - 2
    for lower, upper in zip(extension, extension[1:]):
        assert upper in research.local_covers(lower)
    areas = [research.area(word) for word in extension]
    assert areas == list(range(areas[0], areas[0] + len(extension)))
    assert five_chains._added_roots(extension) == roots_c(n)
    assert extension[-1] == c_top(n)
    return {
        "n": n,
        "family": "C",
        "vertices": len(extension),
        "area_bottom": areas[0],
        "area_top": areas[-1],
        "saturated": True,
        "closed_word_form": True,
        "root_coordinate_certificate": True,
        "root_order": "diagonal",
    }


def verify_extension_formulas(max_n: int = 20) -> list[dict]:
    assert max_n >= 7
    return [_verify_extension(n) for n in range(7, max_n + 1)]


def verify_root_order_equivalence(max_n: int = 9) -> list[dict]:
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        interval = five_chains.interval_from_roots("NE" + c_top(n - 1), roots_c(n))
        assert interval == c_extension(n)
        reports.append({
            "n": n,
            "family": "C",
            "vertices": len(interval),
            "matches_closed_form": True,
        })
    return reports


def expected_parameters(n: int) -> list[tuple[str, int, int, int]]:
    assert n >= 6
    return five_chains.expected_parameters(n) + [
        ("C", 3, (n - 1) ** 2 - 10, n + 2)
    ]


def six_chains(n: int) -> list[list[str]]:
    assert n >= 6
    return five_chains.five_chains(n) + [c_chain(n)]


def six_case(n: int, enumerate_legal: bool = True) -> dict:
    assert n >= 6
    reports = [
        five_chains._chain_report(name, chain, m, r)
        for chain, (name, m, length, r) in zip(six_chains(n), expected_parameters(n))
    ]
    assert all(report["L"] == length for report, (_, _, length, _) in zip(reports, expected_parameters(n)))
    legal = set(research.enumerate_paths(n)) if enumerate_legal else None
    if legal is not None:
        assert all(set(report["paths"]) <= legal for report in reports)
    intersections = {}
    for i, j in itertools.combinations(range(6), 2):
        left, right = reports[i], reports[j]
        overlap = set(left["paths"]) & set(right["paths"])
        assert not overlap, (n, left["name"], right["name"], sorted(overlap))
        intersections[left["name"] + "__" + right["name"]] = 0
    combined = sum(report["L"] for report in reports)
    assert combined == 6 * n * n - 10 * n - 12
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
    assert max_n >= 7 and formula_max_n >= max_n
    return {
        "metadata": {
            "construction_reads_target_coefficients": False,
            "solver_used": False,
            "discovery_provenance": (
                "The hard-coded order-six C chain was selected from an earlier "
                "target-guided decomposition. The general construction uses only "
                "these explicit words and the target-independent diagonal NDN recurrence."
            ),
            "general_results": [
                "The C NDN extension has a closed word form and diagonal root certificate.",
                "C has nonstable parameters (3,(n-1)^2-10,n+2).",
                "The five established chains and C are pairwise disjoint for every n>=6.",
            ],
            "evidence_boundary": (
                "The six chains cover 6*n^2-10*n-12 vertices, not all binomial(2n,n) paths. "
                "No natural area partner, complete stable-zone construction or complete decomposition is claimed."
            ),
        },
        "extension_formula_regression": verify_extension_formulas(formula_max_n),
        "root_order_equivalence_regression": verify_root_order_equivalence(max_n),
        "cases": [six_case(n) for n in range(6, max_n + 1)],
    }


def verify_witness(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    cases_checked = 0
    chains_checked = 0
    for case in data["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        occupied = set()
        assert len(case["chains"]) == 6
        for chain, (name, m, length, r) in zip(case["chains"], expected_parameters(n)):
            assert chain["name"] == name
            report = five_chains._chain_report(name, chain["paths"], m, r)
            assert report["L"] == length == chain["L"]
            assert report["top"] == chain["top"]
            assert set(chain["paths"]) <= legal
            assert not (occupied & set(chain["paths"]))
            occupied.update(chain["paths"])
            chains_checked += 1
        assert len(occupied) == case["combined_vertices"] == 6 * n * n - 10 * n - 12
        assert len(occupied) < len(legal)
        assert not case["complete_decomposition"]
        assert len(case["pairwise_intersections"]) == 15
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
        }, indent=2))
    else:
        print(json.dumps(verify_witness(args.witness), indent=2))


if __name__ == "__main__":
    main()
