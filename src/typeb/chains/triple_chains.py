#!/usr/bin/env python3
"""Three explicit, pairwise disjoint chains for every n>=4.

The boundary NDN interval is linearized by adding (0,1) first and all remaining
roots in row order.  Its extension and the original diagonal stable-missing
extension have closed word forms below, so chain generation needs no path
enumeration.  Finite cross-checks compare these forms with the root-ideal
algorithms.  The principal, hybrid-boundary and stable-missing chains are
pairwise disjoint, but cover only part of E_n.  No target data or solver is used.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from typeb.chains import principal_chains
from typeb.core import recursive
from typeb.core import research
from typeb.core import stable_zone


def hybrid_boundary_extension(n: int) -> list[str]:
    """Closed form of first-(0,1), then row order on the boundary NDN interval."""
    assert n >= 4
    lower = "NE" + stable_zone.boundary_top(n - 1)
    moving_third_e = [
        "NN" + "E" + "N" * (n - 3) + "E" + "N" * (2 + h) + "E" + "N" * (n - 4 - h)
        for h in range(n - 3)
    ]
    after_last_flip = "NN" + "E" + "N" * (n - 3) + "E" + "N" * (n - 1)
    second_e_once = "NN" + "E" + "N" * (n - 2) + "E" + "N" * (n - 2)
    second_e_twice = "NN" + "E" + "N" * (n - 1) + "E" + "N" * (n - 3)
    moving_first_e = [
        "N" * (2 + k) + "E" + "N" * (n - 1 - k) + "E" + "N" * (n - 3)
        for k in range(1, n - 2)
    ]
    extension = [lower] + moving_third_e + [after_last_flip, second_e_once, second_e_twice] + moving_first_e
    assert len(extension) == 2 * n - 2
    assert extension[-1] == stable_zone.boundary_top(n)
    return extension


def stable_missing_extension(n: int) -> list[str]:
    """Closed form of the original diagonal stable-missing NDN interval."""
    assert n >= 5
    lower = "NE" + stable_zone.missing_top(n - 1)
    moving_first_e = [
        "N" * (2 + k) + "E" + "N" * (n - 2 - k) + "ENE" + "N" * (n - 4)
        for k in range(n - 1)
    ]
    moving_third_e = [
        "N" * n + "ENE" + "N" * h + "E" + "N" * (n - 4 - h)
        for h in range(n - 3)
    ]
    extension = [lower] + moving_first_e + moving_third_e + [stable_zone.missing_top(n)]
    assert len(extension) == 2 * n - 2
    return extension


def hybrid_boundary_chain(n: int) -> list[str]:
    """Boundary chain with the new interval order; parameters are unchanged."""
    assert n >= 3
    chain = list(stable_zone.BOUNDARY_BASE_CHAIN)
    for order in range(4, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + hybrid_boundary_extension(order)
    return chain


def explicit_stable_missing_chain(n: int) -> list[str]:
    """Generate the established stable chain without enumerating path ideals."""
    assert n >= 4
    chain = list(stable_zone.BASE_CHAIN)
    for order in range(5, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + stable_missing_extension(order)
    return chain


def _chain_report(n: int, chain: list[str], m: int, r: int) -> dict:
    assert len(chain) == len(set(chain))
    areas = [research.area(word) for word in chain]
    assert areas == list(range(m, m + len(chain)))
    for lower, upper in zip(chain, chain[1:]):
        assert upper in research.local_covers(lower)
    assert n * n + 1 - 2 * m - len(chain) == 2 * r
    return {
        "m": m,
        "L": len(chain),
        "r": r,
        "bottom": chain[0],
        "top": chain[-1],
        "paths": chain,
    }


def _verify_extension(n: int, extension: list[str], family: str) -> dict:
    assert len(extension) == 2 * n - 2
    assert len(set(extension)) == len(extension)
    for lower, upper in zip(extension, extension[1:]):
        assert upper in research.local_covers(lower)
    areas = [research.area(word) for word in extension]
    assert areas == list(range(areas[0], areas[0] + len(extension)))
    added_roots = [
        next(iter(research.path_cells(upper) - research.path_cells(lower)))
        for lower, upper in zip(extension, extension[1:])
    ]
    if family == "hybrid_boundary":
        assert extension[0] == "NE" + stable_zone.boundary_top(n - 1)
        assert extension[-1] == stable_zone.boundary_top(n)
        expected_roots = (
            [(0, 1)]
            + [(2, j) for j in range(n + 1, 2 * n - 2)]
            + [(1, n - 1), (1, n)]
            + [(0, j) for j in range(2, n - 1)]
        )
    else:
        assert extension[0] == "NE" + stable_zone.missing_top(n - 1)
        assert extension[-1] == stable_zone.missing_top(n)
        expected_roots = (
            [(0, 1)]
            + [(0, j) for j in range(2, n)]
            + [(1, n)]
            + [(2, j) for j in range(n + 1, 2 * n - 2)]
        )
    assert added_roots == expected_roots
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
    reports = []
    for n in range(4, max_n + 1):
        reports.append(_verify_extension(n, hybrid_boundary_extension(n), "hybrid_boundary"))
        if n >= 5:
            reports.append(_verify_extension(n, stable_missing_extension(n), "stable_missing"))
    return reports


def first_diagonal_row_interval(lower: str, upper: str) -> list[str]:
    """Independent root-ideal implementation of the new boundary interval order."""
    low, high = research.path_cells(lower), research.path_cells(upper)
    assert low <= high
    cells = list(high - low)
    cells.sort(key=lambda cell: (cell != (0, 1), -cell[0], cell[1]))
    ideals = recursive.ideal_map(len(lower) // 2)
    current = low
    out = [lower]
    for cell in cells:
        current = current | {cell}
        assert current in ideals
        out.append(ideals[current])
    assert out[-1] == upper
    return out


def verify_root_order_equivalence(max_n: int = 9) -> list[dict]:
    """Finite cross-check against the old ideal algorithms, not the general proof."""
    reports = []
    for n in range(4, max_n + 1):
        old_top = stable_zone.boundary_top(n - 1)
        interval = first_diagonal_row_interval("NE" + old_top, "N" + old_top + "N")
        assert interval == hybrid_boundary_extension(n)
        row = {"n": n, "family": "hybrid_boundary", "vertices": len(interval), "matches_closed_form": True}
        if n >= 5:
            old_chain = stable_zone.recursive_missing_chain(n)
            old_extension = old_chain[-(2 * n - 2) :]
            assert old_extension == stable_missing_extension(n)
            assert explicit_stable_missing_chain(n) == old_chain
            row["stable_diagonal_matches_closed_form"] = True
        reports.append(row)
    return reports


def _fixed_order_chain(n: int, family: str, order: str) -> list[str]:
    if family == "boundary":
        chain = list(stable_zone.BOUNDARY_BASE_CHAIN)
        first_order = 3
    else:
        chain = list(stable_zone.BASE_CHAIN)
        first_order = 4
    for new_order in range(first_order + 1, n + 1):
        chain = stable_zone.missing_chain_step(chain, new_order, order)
    return chain


def natural_order_obstruction_regression(max_n: int = 9) -> list[dict]:
    """Save why pure row order and unchanged diagonal order are insufficient."""
    reports = []
    for n in range(4, max_n + 1):
        principal = set(principal_chains.principal_chain(n))
        diagonal_boundary = _fixed_order_chain(n, "boundary", "diagonal")
        column_boundary = _fixed_order_chain(n, "boundary", "column")
        row_boundary = _fixed_order_chain(n, "boundary", "row")
        diagonal_stable = _fixed_order_chain(n, "stable", "diagonal")
        column_stable = _fixed_order_chain(n, "stable", "column")
        row_stable = _fixed_order_chain(n, "stable", "row")
        assert column_boundary == diagonal_boundary
        assert column_stable == diagonal_stable
        row = {
            "n": n,
            "column_matches_diagonal_for_both_families": True,
            "diagonal_boundary_principal_intersection": len(principal & set(diagonal_boundary)),
            "diagonal_boundary_stable_intersection": len(set(diagonal_boundary) & set(diagonal_stable)),
            "row_boundary_principal_intersection": len(principal & set(row_boundary)),
            "row_boundary_stable_intersection": len(set(row_boundary) & set(diagonal_stable)),
            "row_stable_principal_intersection": len(principal & set(row_stable)),
            "row_stable_boundary_intersection": len(set(row_stable) & set(diagonal_boundary)),
        }
        assert row["diagonal_boundary_principal_intersection"] == 0
        assert row["diagonal_boundary_stable_intersection"] == n - 3
        assert row["row_boundary_principal_intersection"] == 3 * (n - 3)
        assert row["row_boundary_stable_intersection"] == 0
        assert row["row_stable_principal_intersection"] == 2 * (n - 4)
        assert row["row_stable_boundary_intersection"] == n - 3
        reports.append(row)
    return reports


def triple_case(n: int) -> dict:
    assert n >= 4
    principal = _chain_report(n, principal_chains.principal_chain(n), 0, 0)
    boundary = _chain_report(n, hybrid_boundary_chain(n), 1, n - 1)
    stable = _chain_report(n, explicit_stable_missing_chain(n), 2, n - 2)
    legal = set(research.enumerate_paths(n))
    chains = [principal, boundary, stable]
    assert all(set(chain["paths"]) <= legal for chain in chains)
    intersections = {}
    for i, j, name in ((0, 1, "principal_boundary"), (0, 2, "principal_stable"), (1, 2, "boundary_stable")):
        overlap = set(chains[i]["paths"]) & set(chains[j]["paths"])
        assert not overlap, (n, name, sorted(overlap))
        intersections[name] = 0
    combined = sum(len(chain["paths"]) for chain in chains)
    assert combined == 3 * n * n - 4 * n + 3
    assert combined < len(legal)
    return {
        "n": n,
        "chains": chains,
        "pairwise_intersections": intersections,
        "pairwise_disjoint": True,
        "combined_vertices": combined,
        "total_paths": len(legal),
        "complete_decomposition": False,
    }


def build_analysis(max_n: int = 9, formula_max_n: int = 20) -> dict:
    assert max_n >= 4 and formula_max_n >= max_n
    return {
        "metadata": {
            "construction_reads_target_coefficients": False,
            "solver_used": False,
            "general_results": [
                "First-(0,1), then row order gives a closed-form boundary NDN extension.",
                "The diagonal stable-missing NDN extension has a closed word form.",
                "Principal, hybrid-boundary and stable-missing chains are pairwise disjoint for every n>=4.",
            ],
            "evidence_boundary": (
                "The three chains cover 3*n^2-4*n+3 vertices, not all binomial(2n,n) paths. "
                "Closed formulas and the general disjointness proof are the theorem; finite regressions are checks only."
            ),
        },
        "extension_formula_regression": verify_extension_formulas(formula_max_n),
        "root_order_equivalence_regression": verify_root_order_equivalence(max_n),
        "natural_order_obstruction_regression": natural_order_obstruction_regression(max_n),
        "cases": [triple_case(n) for n in range(4, max_n + 1)],
    }


def verify_witness(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    cases_checked = 0
    chains_checked = 0
    for case in data["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        occupied = set()
        expected = ((0, n * n + 1, 0), (1, (n - 1) ** 2, n - 1), (2, (n - 1) ** 2, n - 2))
        assert len(case["chains"]) == 3
        for chain, (m, length, r) in zip(case["chains"], expected):
            report = _chain_report(n, chain["paths"], m, r)
            assert report["L"] == length == chain["L"]
            assert set(chain["paths"]) <= legal
            assert not (occupied & set(chain["paths"]))
            occupied.update(chain["paths"])
            chains_checked += 1
        assert len(occupied) == case["combined_vertices"] == 3 * n * n - 4 * n + 3
        assert len(occupied) < len(legal)
        assert not case["complete_decomposition"]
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
            "natural_order_obstruction_rows": len(result["natural_order_obstruction_regression"]),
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
            "natural_order_obstruction_rows": len(result["natural_order_obstruction_regression"]),
        }, indent=2))
    else:
        print(json.dumps(verify_witness(args.witness), indent=2))


if __name__ == "__main__":
    main()
