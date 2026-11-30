#!/usr/bin/env python3
"""Eleven explicit, pairwise disjoint chains for every n>=6.

G and H extend the stable b=0 sequence already containing F.  For q=2,3,4,
the common top and parameters are
    T_n^(q)=[n+q,0,n-q-2]_2,
    (m,L,r)=(1,(n-1)^2+2q,n-q-1).
G,H,F correspond to q=2,3,4 and all use universal 021 (row 1 is empty).

The G base is reconstructed after removing the nine chains.  The H base is then
reconstructed after removing the ten chains including G; this sequential joint
allocation avoids the shared vertices of the initial first-hit bases.  Parameter
discovery used recorded stable strings, while the fixed general recurrence reads
no targets.  The eleven chains cover 11*n^2-20*n-5 vertices, not a decomposition.
"""

from __future__ import annotations

import argparse
import functools
import itertools
import json
from pathlib import Path

from typeb.chains import five_chains
from typeb.chains import nine_chains
from typeb.core import research
from typeb.chains import two_e_intervals


G_BASE_CHAIN = ['NENNEENENENE',
 'NENNEENENENN',
 'NENNEENENNEN',
 'NENNEENENNNE',
 'NENNEENENNNN',
 'NENNEENNENNN',
 'NENNEENNNENN',
 'NENNENENNENN',
 'NENNENENNNEN',
 'NENNENENNNNE',
 'NENNNEENNNNE',
 'NENNNENENNNE',
 'NENNNENNENNE',
 'NENNNENNNENE',
 'NENNNENNNNEE',
 'NENNNENNNNEN',
 'NENNNNENNNEN',
 'NENNNNNENNEN',
 'NNENNNNENNEN',
 'NNENNNNENNNE',
 'NNENNNNNENNE',
 'NNNENNNNENNE',
 'NNNENNNNNENE',
 'NNNENNNNNENN',
 'NNNNENNNNENN',
 'NNNNNENNNENN',
 'NNNNNNENNENN',
 'NNNNNNNENENN',
 'NNNNNNNNEENN']

H_BASE_CHAIN = ['NENENNEENENE',
 'NENENNEENNEE',
 'NENENNEENNEN',
 'NENENNEENNNE',
 'NENENNEENNNN',
 'NNEENNEENNNN',
 'NNEENNENENNN',
 'NNEENNENNENN',
 'NNEENNENNNEN',
 'NNEENNNENNEN',
 'NNEENNNENNNE',
 'NNENENNENNNE',
 'NNENNENENNNE',
 'NNENNENNENNE',
 'NNNENENNENNE',
 'NNNENENNENNN',
 'NNNENENNNENN',
 'NNNENENNNNEN',
 'NNNENNENNNEN',
 'NNNENNNENNEN',
 'NNNENNNENNNE',
 'NNNNENNENNNE',
 'NNNNENNNENNE',
 'NNNNENNNNENE',
 'NNNNENNNNNEE',
 'NNNNENNNNNEN',
 'NNNNNENNNNEN',
 'NNNNNNENNNEN',
 'NNNNNNNENNEN',
 'NNNNNNNNENEN',
 'NNNNNNNNNEEN']

def sequence_top(q: int, n: int) -> str:
    assert q in (2, 3, 4) and n >= 6
    return five_chains._word2(n + q, 0, n - q - 2)


def sequence_extension(q: int, n: int) -> list[str]:
    assert q in (2, 3, 4) and n >= 7
    extension = two_e_intervals.extension_021(n, n + q, 0, n - q - 2)
    assert extension[0] == "NE" + sequence_top(q, n - 1)
    assert extension[-1] == sequence_top(q, n)
    assert len(extension) == 2 * n - 2
    return extension


def sequence_roots(q: int, n: int) -> list[tuple[int, int]]:
    assert q in (2, 3, 4) and n >= 7
    return (
        [(0, j) for j in range(1, n + q)]
        + [(2, j) for j in range(n + q, 2 * n - 2)]
    )


def _sequence_chain(q: int, n: int, base: list[str]) -> list[str]:
    assert q in (2, 3, 4) and n >= 6
    chain = list(base)
    for order in range(7, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + sequence_extension(q, order)
    return chain


def g_top(n: int) -> str:
    return sequence_top(2, n)


def h_top(n: int) -> str:
    return sequence_top(3, n)


def g_chain(n: int) -> list[str]:
    return _sequence_chain(2, n, G_BASE_CHAIN)


def h_chain(n: int) -> list[str]:
    return _sequence_chain(3, n, H_BASE_CHAIN)


def ten_chains(n: int) -> list[list[str]]:
    assert n >= 6
    return nine_chains.nine_chains(n) + [g_chain(n)]


def eleven_chains(n: int) -> list[list[str]]:
    assert n >= 6
    return ten_chains(n) + [h_chain(n)]


def _reconstruct_base(base: list[str], top: str, previous: list[list[str]]) -> dict:
    """Exact backward path-graph DP, independent of old decomposition paths."""
    legal = set(research.enumerate_paths(6))
    occupied = set().union(*(set(chain) for chain in previous))
    available = legal - occupied
    predecessors = {word: [] for word in available}
    for word in sorted(available):
        for upper in research.local_covers(word, legal):
            if upper in available:
                predecessors[upper].append(word)
    for lower_list in predecessors.values():
        lower_list.sort()

    @functools.lru_cache(None)
    def visit(current: str, steps: int):
        if steps == 0:
            return (current,)
        for lower in predecessors.get(current, []):
            prefix = visit(lower, steps - 1)
            if prefix is not None:
                return prefix + (current,)
        return None

    reconstructed = visit(top, len(base) - 1)
    assert reconstructed is not None
    assert list(reconstructed) == base
    assert len(base) == len(set(base))
    assert set(base) <= available
    for lower, upper in zip(base, base[1:]):
        assert upper in research.local_covers(lower, legal)
    areas = [research.area(word) for word in base]
    assert areas == list(range(1, len(base) + 1))
    return {
        "method": "exact backward path-graph dynamic programming",
        "old_decomposition_paths_read": False,
        "target_file_read": False,
        "previous_chain_count": len(previous),
        "available_paths": len(available),
        "memoized_states": visit.cache_info().currsize,
        "reconstructed_vertices": len(reconstructed),
        "area_bottom": areas[0],
        "area_top": areas[-1],
        "top": top,
        "matches_hard_coded_base": True,
        "disjoint_from_all_previous_chains_at_order_six": True,
    }


def reconstruct_bases() -> dict:
    return {
        "G": _reconstruct_base(G_BASE_CHAIN, g_top(6), nine_chains.nine_chains(6)),
        "H_after_G": _reconstruct_base(H_BASE_CHAIN, h_top(6), ten_chains(6)),
        "allocation_note": (
            "H is reconstructed only after G is fixed. The initial independent first-hit "
            "bases shared vertices and were not accepted as a joint family."
        ),
        "parameter_provenance": (
            "The endpoint parameters came from recorded stable strings. The base paths are "
            "reconstructed in the available covering graph; fixed general recurrences read no targets."
        ),
    }


def verify_sequence_extensions(max_n: int = 20) -> list[dict]:
    assert max_n >= 7
    reports = []
    for q in (2, 3, 4):
        for n in range(7, max_n + 1):
            extension = sequence_extension(q, n)
            assert len(extension) == len(set(extension)) == 2 * n - 2
            for lower, upper in zip(extension, extension[1:]):
                assert upper in research.local_covers(lower)
            areas = [research.area(word) for word in extension]
            assert areas == list(range(areas[0], areas[0] + len(extension)))
            assert five_chains._added_roots(extension) == sequence_roots(q, n)
            assert extension[-1] == sequence_top(q, n)
            if q == 4:
                assert extension == nine_chains.f_extension(n)
            reports.append({
                "q": q,
                "family": {2: "G", 3: "H", 4: "F"}[q],
                "n": n,
                "vertices": len(extension),
                "saturated": True,
                "matches_universal_021": True,
                "root_coordinate_certificate": True,
            })
    return reports


def verify_root_order_equivalence(max_n: int = 9) -> list[dict]:
    assert max_n >= 7
    reports = []
    for q in (2, 3, 4):
        for n in range(7, max_n + 1):
            interval = five_chains.interval_from_roots(
                "NE" + sequence_top(q, n - 1), sequence_roots(q, n)
            )
            assert interval == sequence_extension(q, n)
            reports.append({
                "q": q,
                "n": n,
                "vertices": len(interval),
                "matches_closed_form": True,
            })
    return reports


def stable_sequence_regression(max_n: int = 20) -> list[dict]:
    assert max_n >= 6
    reports = []
    for q in (2, 3, 4):
        for n in range(6, max_n + 1):
            r = n - q - 1
            length = (n - 1) ** 2 + 2 * q
            assert length == n * n + 1 - 2 * r - 2
            stable = research.stable_zone_strings(n, r)
            assert stable[1, length] == 1
            reports.append({
                "q": q,
                "n": n,
                "partition": [1] * r,
                "m": 1,
                "L": length,
                "r": r,
                "stable_formula_multiplicity": 1,
            })
    return reports


def expected_parameters(n: int) -> list[tuple[str, int, int, int]]:
    assert n >= 6
    return nine_chains.expected_parameters(n) + [
        ("G", 1, (n - 1) ** 2 + 4, n - 3),
        ("H2", 1, (n - 1) ** 2 + 6, n - 4),
    ]


def eleven_case(n: int, enumerate_legal: bool = True) -> dict:
    assert n >= 6
    parameters = expected_parameters(n)
    reports = [
        five_chains._chain_report(name, chain, m, r)
        for chain, (name, m, length, r) in zip(eleven_chains(n), parameters)
    ]
    assert all(report["L"] == length for report, (_, _, length, _) in zip(reports, parameters))
    legal = set(research.enumerate_paths(n)) if enumerate_legal else None
    if legal is not None:
        assert all(set(report["paths"]) <= legal for report in reports)
    intersections = {}
    for i, j in itertools.combinations(range(11), 2):
        left, right = reports[i], reports[j]
        overlap = set(left["paths"]) & set(right["paths"])
        assert not overlap, (n, left["name"], right["name"], sorted(overlap))
        intersections[left["name"] + "__" + right["name"]] = 0
    combined = sum(report["L"] for report in reports)
    assert combined == 11 * n * n - 20 * n - 5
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
                "G and H use recorded stable endpoint parameters. Their base paths are independently "
                "reconstructed in sequence: G after nine chains, then H after ten chains. The initial "
                "individually reconstructed bases overlapped and were not accepted jointly. Once fixed, "
                "the q=2,3,4 recurrence uses only explicit target-independent universal-021 words."
            ),
            "general_results": [
                "For q=2,3,4, T=[n+q,0,n-q-2]_2 and (m,L,r)=(1,(n-1)^2+2q,n-q-1).",
                "The three sequence members G,H,F have pairwise disjoint NDN tails for every n>=7.",
                "Their tails are disjoint from the seven earlier NDN tails by complete N-block comparisons.",
                "The eleven chains are pairwise disjoint for every n>=6.",
            ],
            "evidence_boundary": (
                "The eleven chains cover 11*n^2-20*n-5 vertices, not all binomial(2n,n) paths. "
                "No further candidates are claimed impossible after this finite first-hit search. "
                "The stable formula remains conjectural; no complete stable zone, natural area partner "
                "or complete decomposition is claimed."
            ),
        },
        "base_reconstruction": reconstruct_bases(),
        "stable_sequence_regression": stable_sequence_regression(formula_max_n),
        "extension_formula_regression": verify_sequence_extensions(formula_max_n),
        "root_order_equivalence_regression": verify_root_order_equivalence(max_n),
        "cases": [eleven_case(n) for n in range(6, max_n + 1)],
    }


def verify_witness(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    cases_checked = 0
    chains_checked = 0
    for case in data["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        occupied = set()
        assert len(case["chains"]) == 11
        for chain, (name, m, length, r) in zip(case["chains"], expected_parameters(n)):
            assert chain["name"] == name
            report = five_chains._chain_report(name, chain["paths"], m, r)
            assert report["L"] == length == chain["L"]
            assert report["top"] == chain["top"]
            assert set(chain["paths"]) <= legal
            assert not (occupied & set(chain["paths"]))
            occupied.update(chain["paths"])
            chains_checked += 1
        assert len(occupied) == case["combined_vertices"] == 11 * n * n - 20 * n - 5
        assert len(occupied) < len(legal)
        assert not case["complete_decomposition"]
        assert len(case["pairwise_intersections"]) == 55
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
            "stable_sequence_rows": len(result["stable_sequence_regression"]),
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
            "stable_sequence_rows": len(result["stable_sequence_regression"]),
            "formula_rows": len(result["extension_formula_regression"]),
            "root_order_rows": len(result["root_order_equivalence_regression"]),
        }, indent=2))
    else:
        print(json.dumps(verify_witness(args.witness), indent=2))


if __name__ == "__main__":
    main()
