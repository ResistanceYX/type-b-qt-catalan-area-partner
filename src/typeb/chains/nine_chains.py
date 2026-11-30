#!/usr/bin/env python3
"""Nine explicit, pairwise disjoint chains for every n>=6.

The new F chain has order-six top N^10 E^2 and parameters (m,L,r)=(1,33,1).
Its base was independently reconstructed by exact backward dynamic programming
in the order-six path graph after removing the established eight chains.  The
parameter was selected from the recorded stable string (1,33,1), equivalently
partition (1); the base path was not copied from an old decomposition.

For n>=7, F uses the universal 021 interval with b=0, so its row-1 block is empty.
The general recurrence uses only the explicit base and target-independent words.
The nine chains cover 9*n^2-16*n-17 vertices, still not a complete decomposition
or a natural area partner.
"""

from __future__ import annotations

import argparse
import functools
import itertools
import json
from pathlib import Path

from typeb.chains import eight_chains
from typeb.chains import five_chains
from typeb.core import research
from typeb.chains import two_e_intervals


F_BASE_CHAIN = [
    "NENENENENNEE",
    "NENENENNENEE",
    "NENENENNNEEE",
    "NENENENNNEEN",
    "NENENENNNENE",
    "NENENENNNNEE",
    "NENENNENNNEE",
    "NENENNNENNEE",
    "NENNENNENNEE",
    "NENNENNNENEE",
    "NENNENNNNEEE",
    "NENNENNNNEEN",
    "NENNENNNNENE",
    "NENNENNNNNEE",
    "NENNENNNNNEN",
    "NENNENNNNNNE",
    "NENNNENNNNNE",
    "NENNNNENNNNE",
    "NENNNNNENNNE",
    "NENNNNNNENNE",
    "NENNNNNNNENE",
    "NNENNNNNNENE",
    "NNENNNNNNENN",
    "NNENNNNNNNEN",
    "NNENNNNNNNNE",
    "NNNENNNNNNNE",
    "NNNNENNNNNNE",
    "NNNNNENNNNNE",
    "NNNNNNENNNNE",
    "NNNNNNNENNNE",
    "NNNNNNNNENNE",
    "NNNNNNNNNENE",
    "NNNNNNNNNNEE",
]


def f_top(n: int) -> str:
    assert n >= 6
    return five_chains._word2(n + 4, 0, n - 6)


def f_extension(n: int) -> list[str]:
    """Universal 021 with signature (a,b,d)=(n+4,0,n-6)."""
    assert n >= 7
    lower = five_chains._word3(1, n + 3, 0, n - 7)
    moving_first_e = [
        five_chains._word3(1 + k, n + 3 - k, 0, n - 7)
        for k in range(1, n + 4)
    ]
    moving_last_e = [
        five_chains._word3(n + 4, 0, h, n - 7 - h)
        for h in range(1, n - 6)
    ]
    extension = [lower] + moving_first_e + moving_last_e + [f_top(n)]
    assert len(extension) == 2 * n - 2
    assert extension[0] == "NE" + f_top(n - 1)
    assert extension[-1] == f_top(n)
    assert extension == two_e_intervals.extension_021(n, n + 4, 0, n - 6)
    return extension


def roots_f(n: int) -> list[tuple[int, int]]:
    assert n >= 7
    return (
        [(0, j) for j in range(1, n + 4)]
        + [(2, j) for j in range(n + 4, 2 * n - 2)]
    )


def f_chain(n: int) -> list[str]:
    assert n >= 6
    chain = list(F_BASE_CHAIN)
    for order in range(7, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + f_extension(order)
    return chain


def reconstruct_f_base() -> dict:
    """Independently rebuild F_6 without reading any old chain or target file."""
    legal = set(research.enumerate_paths(6))
    occupied = set().union(*(set(chain) for chain in eight_chains.eight_chains(6)))
    available = legal - occupied
    predecessors = {word: [] for word in available}
    for word in sorted(available):
        for upper in research.local_covers(word, legal):
            if upper in available:
                predecessors[upper].append(word)
    for lower_list in predecessors.values():
        lower_list.sort()

    @functools.lru_cache(None)
    def visit(top: str, steps: int):
        if steps == 0:
            return (top,)
        for lower in predecessors.get(top, []):
            prefix = visit(lower, steps - 1)
            if prefix is not None:
                return prefix + (top,)
        return None

    reconstructed = visit(f_top(6), len(F_BASE_CHAIN) - 1)
    assert reconstructed is not None
    assert list(reconstructed) == F_BASE_CHAIN
    assert len(F_BASE_CHAIN) == len(set(F_BASE_CHAIN)) == 33
    assert set(F_BASE_CHAIN) <= available
    for lower, upper in zip(F_BASE_CHAIN, F_BASE_CHAIN[1:]):
        assert upper in research.local_covers(lower, legal)
    areas = [research.area(word) for word in F_BASE_CHAIN]
    assert areas == list(range(1, 34))
    return {
        "method": "exact backward subset-free path-graph dynamic programming",
        "old_decomposition_paths_read": False,
        "target_file_read": False,
        "order_six_paths": len(legal),
        "available_paths_after_removing_eight_chains": len(available),
        "memoized_states": visit.cache_info().currsize,
        "reconstructed_vertices": len(reconstructed),
        "area_bottom": areas[0],
        "area_top": areas[-1],
        "matches_hard_coded_base": True,
        "pairwise_disjoint_from_eight_at_order_six": True,
        "parameter_provenance": (
            "The selected parameters (m,L,r)=(1,33,1) are the recorded stable string "
            "for partition (1); only the endpoint and length were supplied to the search."
        ),
    }


def singleton_interval_screen() -> dict:
    """Record the unsuccessful singleton-base detour that preceded F.

    Every legal two-E order-six top outside the eight chains is given a singleton
    base.  At order seven all six first-(0,1) row-block rules are tested.  Local
    compatibility alone does not make the resulting parameters target-compatible.
    """
    occupied6 = set().union(*(set(chain) for chain in eight_chains.eight_chains(6)))
    occupied7 = set().union(*(set(chain) for chain in eight_chains.eight_chains(7)))
    eligible = 0
    compatible = []
    for top in research.enumerate_paths(6):
        if top.count("E") != 2 or top in occupied6:
            continue
        upper = "N" + top + "N"
        lower = "NE" + top
        a, b, d = (len(part) for part in upper.split("E"))
        try:
            two_e_intervals.validate_signature(7, a, b, d)
        except AssertionError:
            continue
        eligible += 1
        good_orders = []
        for permutation in itertools.permutations(range(3)):
            order = two_e_intervals.row_block_order(7, a, b, d, permutation)
            interval = five_chains.interval_from_roots(lower, order)
            if not (set(interval) & occupied7):
                good_orders.append("".join(map(str, permutation)))
        if good_orders:
            compatible.append({
                "top": top,
                "singleton_m": research.area(top),
                "singleton_L": 1,
                "singleton_r": 18 - research.area(top),
                "order_seven_signature": [a, b, d],
                "compatible_row_blocks": good_orders,
            })
    assert eligible == 33 and len(compatible) == 12
    return {
        "eligible_two_e_tops_outside_eight": eligible,
        "singleton_bases_with_a_compatible_order_seven_row_block": len(compatible),
        "compatible_examples": compatible,
        "boundary": (
            "This is a finite local screen, not a target-parameter filter or an impossibility theorem. "
            "The accepted F base instead has 33 vertices and parameters (1,33,1)."
        ),
    }


def verify_extension_formulas(max_n: int = 20) -> list[dict]:
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        extension = f_extension(n)
        assert len(extension) == len(set(extension)) == 2 * n - 2
        for lower, upper in zip(extension, extension[1:]):
            assert upper in research.local_covers(lower)
        areas = [research.area(word) for word in extension]
        assert areas == list(range(areas[0], areas[0] + len(extension)))
        assert five_chains._added_roots(extension) == roots_f(n)
        assert extension[-1] == f_top(n)
        reports.append({
            "n": n,
            "family": "F",
            "vertices": len(extension),
            "area_bottom": areas[0],
            "area_top": areas[-1],
            "saturated": True,
            "matches_universal_021": True,
            "root_coordinate_certificate": True,
        })
    return reports


def verify_root_order_equivalence(max_n: int = 9) -> list[dict]:
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        interval = five_chains.interval_from_roots("NE" + f_top(n - 1), roots_f(n))
        assert interval == f_extension(n)
        reports.append({
            "n": n,
            "family": "F",
            "vertices": len(interval),
            "matches_closed_form": True,
        })
    return reports


def stable_partition_regression(max_n: int = 20) -> list[dict]:
    """F realizes lambda=(1^r), r=n-5, in the conjectural stable-zone formula."""
    assert max_n >= 6
    reports = []
    for n in range(6, max_n + 1):
        r = n - 5
        m = 1
        length = (n - 1) ** 2 + 8
        assert length == n * n + 1 - 2 * r - 2 * m
        stable = research.stable_zone_strings(n, r)
        assert stable[m, length] == 1
        reports.append({
            "n": n,
            "partition": [1] * r,
            "m": m,
            "L": length,
            "r": r,
            "stable_formula_multiplicity": 1,
        })
    return reports


def expected_parameters(n: int) -> list[tuple[str, int, int, int]]:
    assert n >= 6
    return eight_chains.expected_parameters(n) + [
        ("F", 1, (n - 1) ** 2 + 8, n - 5),
    ]


def nine_chains(n: int) -> list[list[str]]:
    assert n >= 6
    return eight_chains.eight_chains(n) + [f_chain(n)]


def nine_case(n: int, enumerate_legal: bool = True) -> dict:
    assert n >= 6
    parameters = expected_parameters(n)
    reports = [
        five_chains._chain_report(name, chain, m, r)
        for chain, (name, m, length, r) in zip(nine_chains(n), parameters)
    ]
    assert all(report["L"] == length for report, (_, _, length, _) in zip(reports, parameters))
    legal = set(research.enumerate_paths(n)) if enumerate_legal else None
    if legal is not None:
        assert all(set(report["paths"]) <= legal for report in reports)
    intersections = {}
    for i, j in itertools.combinations(range(9), 2):
        left, right = reports[i], reports[j]
        overlap = set(left["paths"]) & set(right["paths"])
        assert not overlap, (n, left["name"], right["name"], sorted(overlap))
        intersections[left["name"] + "__" + right["name"]] = 0
    combined = sum(report["L"] for report in reports)
    assert combined == 9 * n * n - 16 * n - 17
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
            "general_recurrence_reads_target_coefficients": False,
            "solver_used": False,
            "discovery_provenance": (
                "The order-six parameter (1,33,1) came from the recorded stable string for partition (1). "
                "The explicit F base was independently reconstructed by backward path-graph DP after "
                "removing the eight established chains; its paths were not copied from an old decomposition. "
                "After fixing this base, the general recurrence uses only explicit target-independent words."
            ),
            "general_results": [
                "F has top [n+4,0,n-6]_2 and parameters (1,(n-1)^2+8,n-5).",
                "F uses universal 021 with b=0, equivalently row 0 followed by row 2.",
                "The eight established chains and F are pairwise disjoint for every n>=6.",
                "F realizes partition (1^(n-5)) in the conjectural stable-zone string formula.",
            ],
            "evidence_boundary": (
                "The nine chains cover 9*n^2-16*n-17 vertices, not all binomial(2n,n) paths. "
                "The stable-zone formula remains conjectural as a description of the full target. "
                "No natural area partner, complete stable-zone construction or complete decomposition is claimed."
            ),
        },
        "base_reconstruction": reconstruct_f_base(),
        "singleton_interval_screen": singleton_interval_screen(),
        "stable_partition_regression": stable_partition_regression(formula_max_n),
        "extension_formula_regression": verify_extension_formulas(formula_max_n),
        "root_order_equivalence_regression": verify_root_order_equivalence(max_n),
        "cases": [nine_case(n) for n in range(6, max_n + 1)],
    }


def verify_witness(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    cases_checked = 0
    chains_checked = 0
    for case in data["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        occupied = set()
        assert len(case["chains"]) == 9
        for chain, (name, m, length, r) in zip(case["chains"], expected_parameters(n)):
            assert chain["name"] == name
            report = five_chains._chain_report(name, chain["paths"], m, r)
            assert report["L"] == length == chain["L"]
            assert report["top"] == chain["top"]
            assert set(chain["paths"]) <= legal
            assert not (occupied & set(chain["paths"]))
            occupied.update(chain["paths"])
            chains_checked += 1
        assert len(occupied) == case["combined_vertices"] == 9 * n * n - 16 * n - 17
        assert len(occupied) < len(legal)
        assert not case["complete_decomposition"]
        assert len(case["pairwise_intersections"]) == 36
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
            "base_reconstruction": result["base_reconstruction"],
            "singleton_screen": {
                key: value for key, value in result["singleton_interval_screen"].items()
                if key != "compatible_examples"
            },
            "stable_partition_rows": len(result["stable_partition_regression"]),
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
            "stable_partition_rows": len(result["stable_partition_regression"]),
            "formula_rows": len(result["extension_formula_regression"]),
            "root_order_rows": len(result["root_order_equivalence_regression"]),
        }, indent=2))
    else:
        print(json.dumps(verify_witness(args.witness), indent=2))


if __name__ == "__main__":
    main()
