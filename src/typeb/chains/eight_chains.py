#!/usr/bin/env python3
"""Eight explicit, pairwise disjoint chains for every n>=6.

The new D and E chains are the order-six candidates formerly indexed 19 and 27
in an earlier target-guided decomposition.  Their hard-coded base words are a
discovery input, not a proof that the target is correct.  The general recurrence
uses only explicit words and fixed target-independent NDN root orders.

D uses (0,1), then rows 0,2,1 in increasing column order.  E uses (0,1), then
rows 2,1,0 in increasing column order.  Together with the six established chains
they cover 8*n^2-14*n-26 vertices.  This is not a complete path decomposition or
a natural area partner.
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path

from typeb.core import recursive
from typeb.core import research
from typeb.chains import six_chains
from typeb.chains import five_chains


D_BASE_CHAIN = [
    "NENNENEENENN",
    "NNENENEENENN",
    "NNNEENEENENN",
    "NNNEENEENNEN",
    "NNNEENENENEN",
    "NNNEENNEENEN",
    "NNNEENNEENNE",
    "NNNEENNENENE",
    "NNNEENNNEENE",
    "NNNEENNNENEE",
    "NNNEENNNENEN",
    "NNNEENNNENNE",
    "NNNEENNNENNN",
    "NNNEENNNNENN",
    "NNNEENNNNNEN",
    "NNNEENNNNNNE",
    "NNNENENNNNNE",
    "NNNENNENNNNE",
    "NNNENNENNNNN",
]

E_BASE_CHAIN = [
    "NNEENNNEEENN",
    "NNEENNNEENEN",
    "NNEENNNENEEN",
    "NNEENNNNEEEN",
    "NNEENNNNEENE",
    "NNEENNNNEENN",
    "NNEENNNNENEN",
    "NNEENNNNENNE",
    "NNENENNNENNE",
    "NNENENNNENNN",
    "NNENNENNENNN",
    "NNENNENNNENN",
    "NNENNENNNNEN",
    "NNENNENNNNNE",
    "NNENNENNNNNN",
]


def d_top(n: int) -> str:
    assert n >= 6
    return five_chains._word2(n - 3, 2, n - 1)


def e_top(n: int) -> str:
    assert n >= 6
    return five_chains._word2(n - 4, 2, n)


def d_extension(n: int) -> list[str]:
    """First (0,1), then rows 0,2,1, all with increasing j."""
    assert n >= 7
    lower = five_chains._word3(1, n - 4, 2, n - 2)
    moving_first_e = [
        five_chains._word3(1 + k, n - 4 - k, 2, n - 2)
        for k in range(1, n - 3)
    ]
    moving_last_e = [
        five_chains._word3(n - 3, 0, 2 + h, n - 2 - h)
        for h in range(1, n - 1)
    ]
    two_e_finish = [
        five_chains._word2(n - 3, ell, n + 1 - ell)
        for ell in range(3)
    ]
    extension = [lower] + moving_first_e + moving_last_e + two_e_finish
    assert len(extension) == 2 * n - 2
    assert extension[0] == "NE" + d_top(n - 1)
    assert extension[-1] == d_top(n)
    return extension


def e_extension(n: int) -> list[str]:
    """First (0,1), then rows 2,1,0, all with increasing j."""
    assert n >= 7
    lower = five_chains._word3(1, n - 5, 2, n - 1)
    moving_last_e = [
        five_chains._word3(2, n - 6, 2 + h, n - 1 - h)
        for h in range(n)
    ]
    two_e_middle = [
        five_chains._word2(2, n - 6 + ell, n + 2 - ell)
        for ell in range(3)
    ]
    moving_first_e = [
        five_chains._word2(2 + k, n - 4 - k, n)
        for k in range(1, n - 5)
    ]
    extension = [lower] + moving_last_e + two_e_middle + moving_first_e
    assert len(extension) == 2 * n - 2
    assert extension[0] == "NE" + e_top(n - 1)
    assert extension[-1] == e_top(n)
    return extension


def roots_d(n: int) -> list[tuple[int, int]]:
    assert n >= 7
    return (
        [(0, j) for j in range(1, n - 3)]
        + [(2, j) for j in range(n - 1, 2 * n - 2)]
        + [(1, n - 3), (1, n - 2)]
    )


def roots_e(n: int) -> list[tuple[int, int]]:
    assert n >= 7
    return (
        [(0, 1)]
        + [(2, j) for j in range(n - 2, 2 * n - 2)]
        + [(1, n - 4), (1, n - 3)]
        + [(0, j) for j in range(2, n - 4)]
    )


def d_chain(n: int) -> list[str]:
    assert n >= 6
    chain = list(D_BASE_CHAIN)
    for order in range(7, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + d_extension(order)
    return chain


def e_chain(n: int) -> list[str]:
    assert n >= 6
    chain = list(E_BASE_CHAIN)
    for order in range(7, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + e_extension(order)
    return chain


def _family_data(family: str):
    if family == "D":
        return D_BASE_CHAIN, d_top, d_extension, roots_d
    if family == "E":
        return E_BASE_CHAIN, e_top, e_extension, roots_e
    raise ValueError(family)


def _verify_extension(n: int, family: str) -> dict:
    _, top, extension_function, roots_function = _family_data(family)
    extension = extension_function(n)
    assert len(extension) == len(set(extension)) == 2 * n - 2
    for lower, upper in zip(extension, extension[1:]):
        assert upper in research.local_covers(lower)
    areas = [research.area(word) for word in extension]
    assert areas == list(range(areas[0], areas[0] + len(extension)))
    assert five_chains._added_roots(extension) == roots_function(n)
    assert extension[-1] == top(n)
    return {
        "n": n,
        "family": family,
        "vertices": len(extension),
        "area_bottom": areas[0],
        "area_top": areas[-1],
        "saturated": True,
        "closed_word_form": True,
        "root_coordinate_certificate": True,
        "root_order": "first_(0,1);rows_0_2_1" if family == "D" else "first_(0,1);rows_2_1_0",
    }


def verify_extension_formulas(max_n: int = 20) -> list[dict]:
    assert max_n >= 7
    return [
        _verify_extension(n, family)
        for n in range(7, max_n + 1)
        for family in ("D", "E")
    ]


def verify_root_order_equivalence(max_n: int = 9) -> list[dict]:
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        for family in ("D", "E"):
            _, top, extension_function, roots_function = _family_data(family)
            interval = five_chains.interval_from_roots("NE" + top(n - 1), roots_function(n))
            assert interval == extension_function(n)
            reports.append({
                "n": n,
                "family": family,
                "vertices": len(interval),
                "matches_closed_form": True,
            })
    return reports


def _seven_order_census_for_family(family: str, occupied: set[str]) -> dict:
    """Exhaust all linear extensions of one 11-root order-seven difference."""
    base, top, extension_function, roots_function = _family_data(family)
    old_top = top(6)
    lower, upper = "NE" + old_top, "N" + old_top + "N"
    low, high = research.path_cells(lower), research.path_cells(upper)
    assert low <= high
    roots = tuple(sorted(high - low))
    assert len(roots) == 11
    ideals = recursive.ideal_map(7)

    # A mask is valid if some predecessor gives a path ideal.  Testing only the
    # predecessor of its lowest bit would be incorrect, so all set bits are tried.
    valid = {0: low}
    for mask in range(1, 1 << len(roots)):
        bits = mask
        while bits:
            bit = bits & -bits
            previous = mask ^ bit
            bits ^= bit
            if previous not in valid:
                continue
            cells = valid[previous] | {roots[bit.bit_length() - 1]}
            if cells in ideals:
                valid[mask] = cells
                break
    full = (1 << len(roots)) - 1
    assert full in valid and valid[full] == high

    linear_extensions = 0
    avoiding_current_six = 0

    def visit(mask: int) -> None:
        nonlocal linear_extensions, avoiding_current_six
        if mask == full:
            linear_extensions += 1
            cells = valid[mask]
            # Reconstruct the final word's saturated chain from its root order by
            # retaining one representative path for the current DFS branch.
            extension = [lower] + [ideals[state] for state in branch_states[1:]]
            chain = ["NE" + word for word in base[:-1]] + extension
            assert chain[-1] == upper and cells == high
            if not (set(chain) & occupied):
                avoiding_current_six += 1
            return
        for i, root in enumerate(roots):
            bit = 1 << i
            new_mask = mask | bit
            if mask & bit or new_mask not in valid:
                continue
            branch_states.append(valid[new_mask])
            visit(new_mask)
            branch_states.pop()

    branch_states = [low]
    visit(0)

    diagonal_roots = sorted(roots, key=lambda cell: (cell[1] - cell[0], cell[0], cell[1]))
    diagonal_extension = five_chains.interval_from_roots(lower, diagonal_roots)
    diagonal_chain = ["NE" + word for word in base[:-1]] + diagonal_extension
    diagonal_intersections = {}
    for (name, *_), current in zip(six_chains.expected_parameters(7), six_chains.six_chains(7)):
        overlap = sorted(set(diagonal_chain) & set(current))
        if overlap:
            diagonal_intersections[name] = overlap

    selected_extension = five_chains.interval_from_roots(lower, roots_function(7))
    assert selected_extension == extension_function(7)
    selected_chain = ["NE" + word for word in base[:-1]] + selected_extension
    assert not (set(selected_chain) & occupied)
    return {
        "family": family,
        "old_candidate_index": 19 if family == "D" else 27,
        "roots": len(roots),
        "valid_ideal_states": len(valid),
        "linear_extensions": linear_extensions,
        "avoiding_current_six": avoiding_current_six,
        "diagonal_intersections": diagonal_intersections,
        "selected_root_order": [list(cell) for cell in roots_function(7)],
        "selected_avoids_current_six": True,
        "scope": "Only the fixed order-six base and its order-seven NDN interval are enumerated.",
    }


def seven_order_linear_extension_census() -> list[dict]:
    occupied = set().union(*(set(chain) for chain in six_chains.six_chains(7)))
    reports = [_seven_order_census_for_family(family, occupied) for family in ("D", "E")]
    by_family = {report["family"]: report for report in reports}
    assert by_family["D"]["valid_ideal_states"] == 84
    assert by_family["D"]["linear_extensions"] == 4620
    assert by_family["D"]["avoiding_current_six"] == 1585
    assert by_family["D"]["diagonal_intersections"] == {
        "A": ["NNNNENNEENNNNN"],
        "modified_B": ["NNNNENENENNNNN"],
    }
    assert by_family["E"]["valid_ideal_states"] == 72
    assert by_family["E"]["linear_extensions"] == 1980
    assert by_family["E"]["avoiding_current_six"] == 364
    assert by_family["E"]["diagonal_intersections"] == {
        "modified_B": ["NNNENNENENNNNN"],
        "C": ["NNNEENNENNNNNN"],
    }
    return reports


def alternative_rule_obstructions() -> dict:
    """Preserve two precise unsuccessful alternatives from the rule search."""
    n = 7
    alternative_d_roots = (
        [(0, 1)]
        + [(2, j) for j in range(n - 1, 2 * n - 2)]
        + [(0, j) for j in range(2, n - 3)]
        + [(1, n - 3), (1, n - 2)]
    )
    alternative_d_extension = five_chains.interval_from_roots("NE" + d_top(6), alternative_d_roots)
    alternative_d = ["NE" + word for word in D_BASE_CHAIN[:-1]] + alternative_d_extension
    overlap = sorted(set(alternative_d) & set(e_chain(7)))
    assert overlap == ["NNENNENNNNNNNN"]

    # Reversing the final row-0 segment of E works at n=7 but is not a linear
    # extension at n=8.  Return the exact first unavailable root, not a solver status.
    n = 8
    descending_roots = (
        [(0, 1)]
        + [(2, j) for j in range(n - 2, 2 * n - 2)]
        + [(1, n - 4), (1, n - 3)]
        + [(0, j) for j in range(n - 5, 1, -1)]
    )
    current = "NE" + e_top(n - 1)
    failure = None
    for position, root in enumerate(descending_roots):
        candidates = []
        for upper in research.local_covers(current):
            if research.path_cells(upper) - research.path_cells(current) == {root}:
                candidates.append(upper)
        if len(candidates) != 1:
            failure = {
                "n": n,
                "position": position,
                "current": current,
                "root": list(root),
                "legal_successors_adding_root": candidates,
            }
            break
        current = candidates[0]
    assert failure == {
        "n": 8,
        "position": 11,
        "current": "NNENNNNENNNNNNNN",
        "root": [0, 3],
        "legal_successors_adding_root": [],
    }
    return {
        "alternative_D_rows_2_0_1_vs_selected_E": {
            "n": 7,
            "intersection": overlap,
            "areas": [research.area(word) for word in overlap],
        },
        "E_descending_final_row_0": failure,
        "boundary": "These are exact obstructions for the named alternatives, not impossibility for every root order.",
    }


def expected_parameters(n: int) -> list[tuple[str, int, int, int]]:
    assert n >= 6
    return six_chains.expected_parameters(n) + [
        ("D", 3, (n - 1) ** 2 - 6, n),
        ("E", 5, (n - 1) ** 2 - 10, n),
    ]


def eight_chains(n: int) -> list[list[str]]:
    assert n >= 6
    return six_chains.six_chains(n) + [d_chain(n), e_chain(n)]


def eight_case(n: int, enumerate_legal: bool = True) -> dict:
    assert n >= 6
    reports = [
        five_chains._chain_report(name, chain, m, r)
        for chain, (name, m, length, r) in zip(eight_chains(n), expected_parameters(n))
    ]
    assert all(report["L"] == length for report, (_, _, length, _) in zip(reports, expected_parameters(n)))
    legal = set(research.enumerate_paths(n)) if enumerate_legal else None
    if legal is not None:
        assert all(set(report["paths"]) <= legal for report in reports)
    intersections = {}
    for i, j in itertools.combinations(range(8), 2):
        left, right = reports[i], reports[j]
        overlap = set(left["paths"]) & set(right["paths"])
        assert not overlap, (n, left["name"], right["name"], sorted(overlap))
        intersections[left["name"] + "__" + right["name"]] = 0
    combined = sum(report["L"] for report in reports)
    assert combined == 8 * n * n - 14 * n - 26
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
                "The hard-coded order-six D and E chains were candidates 19 and 27 in an earlier "
                "target-guided decomposition. The general construction uses only these explicit "
                "words and fixed target-independent NDN root orders."
            ),
            "general_results": [
                "D uses first (0,1), then rows 0,2,1 in increasing column order.",
                "E uses first (0,1), then rows 2,1,0 in increasing column order.",
                "Both extensions have closed word forms and root-coordinate certificates.",
                "The six established chains, D and E are pairwise disjoint for every n>=6.",
            ],
            "evidence_boundary": (
                "The eight chains cover 8*n^2-14*n-26 vertices, not all binomial(2n,n) paths. "
                "The seven-order census concerns only two fixed NDN intervals. No natural area partner, "
                "complete boundary-zone construction or complete decomposition is claimed."
            ),
        },
        "seven_order_linear_extension_census": seven_order_linear_extension_census(),
        "alternative_rule_obstructions": alternative_rule_obstructions(),
        "extension_formula_regression": verify_extension_formulas(formula_max_n),
        "root_order_equivalence_regression": verify_root_order_equivalence(max_n),
        "cases": [eight_case(n) for n in range(6, max_n + 1)],
    }


def verify_witness(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    cases_checked = 0
    chains_checked = 0
    for case in data["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        occupied = set()
        assert len(case["chains"]) == 8
        for chain, (name, m, length, r) in zip(case["chains"], expected_parameters(n)):
            assert chain["name"] == name
            report = five_chains._chain_report(name, chain["paths"], m, r)
            assert report["L"] == length == chain["L"]
            assert report["top"] == chain["top"]
            assert set(chain["paths"]) <= legal
            assert not (occupied & set(chain["paths"]))
            occupied.update(chain["paths"])
            chains_checked += 1
        assert len(occupied) == case["combined_vertices"] == 8 * n * n - 14 * n - 26
        assert len(occupied) < len(legal)
        assert not case["complete_decomposition"]
        assert len(case["pairwise_intersections"]) == 28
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
            "seven_order_census": result["seven_order_linear_extension_census"],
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
