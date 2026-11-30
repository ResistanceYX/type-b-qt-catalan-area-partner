#!/usr/bin/env python3
"""Explicit principal chains and general disjointness with NDN chains.

The principal chain P_n is defined without any target data.  For e=n,...,1,
start at U_e=(NE)^e N^(2n-2e), move the rightmost E to the end one valley at a
time, then flip that final E to N.  This reaches U_{e-1}.  The whole chain has
parameters (m,L,r)=(0,n^2+1,0) and crosses every fixed-E component.

Its words have the exact shape

    (NE)^(e-1) N^p E N^q,
    1<=e<=n, p>=1, q>=0, p+q=2*n-2*e+1,

together with N^(2n).  This shape gives a general induction showing that P_n
is disjoint from both explicit NDN chains already in src/typeb/core/stable_zone.py.  Thus
principal+boundary (n>=3) and principal+stable-missing (n>=4) are two explicit,
target-independent, pairwise disjoint chain families.  The two NDN chains may
overlap each other and are not combined here.  No complete decomposition is
claimed.
"""

from __future__ import annotations

import argparse
import collections
import json
from pathlib import Path

from typeb.core import research
from typeb.core import stable_zone


def principal_chain(n: int) -> list[str]:
    assert n >= 0
    if n == 0:
        return [""]
    chain = []
    for e in range(n, 0, -1):
        word = "NE" * e + "N" * (2 * n - 2 * e)
        if chain:
            assert chain[-1] == word
        else:
            chain.append(word)
        for _ in range(2 * n - 2 * e):
            index = word.rfind("E")
            assert index >= 0 and word[index + 1] == "N"
            word = word[:index] + "NE" + word[index + 2 :]
            chain.append(word)
        assert word.endswith("E")
        word = word[:-1] + "N"
        chain.append(word)
    assert len(chain) == n * n + 1
    assert chain[-1] == "N" * (2 * n)
    return chain


def principal_root_order(n: int) -> list[tuple[int, int]]:
    return [
        (i, j)
        for i in range(n - 1, -1, -1)
        for j in range(i + 1, 2 * n - i)
    ]


def principal_shape(word: str) -> tuple[int, int, int] | None:
    """Return (e,p,q) exactly when word belongs to the principal chain."""
    n = len(word) // 2
    if len(word) != 2 * n or word == "N" * (2 * n):
        return (0, 2 * n, 0) if word == "N" * (2 * n) else None
    e = word.count("E")
    if not 1 <= e <= n:
        return None
    prefix = "NE" * (e - 1)
    if not word.startswith(prefix):
        return None
    rest = word[len(prefix) :]
    if rest.count("E") != 1:
        return None
    p = rest.index("E")
    q = len(rest) - p - 1
    if (
        p >= 1
        and q >= 0
        and p + q == 2 * n - 2 * e + 1
        and rest == "N" * p + "E" + "N" * q
    ):
        return e, p, q
    return None


def is_principal_word(word: str) -> bool:
    return principal_shape(word) is not None


def _chain_report(n: int, chain: list[str], m: int, r: int) -> dict:
    assert chain
    assert len(set(chain)) == len(chain)
    for lower, upper in zip(chain, chain[1:]):
        assert upper in research.local_covers(lower)
    areas = [research.area(word) for word in chain]
    assert areas == list(range(m, m + len(chain)))
    assert n * n + 1 - 2 * m - len(chain) == 2 * r
    return {
        "m": m,
        "L": len(chain),
        "r": r,
        "bottom": chain[0],
        "top": chain[-1],
        "saturated": True,
        "paths": chain,
    }


def verify_principal(max_n: int = 10) -> list[dict]:
    reports = []
    for n in range(1, max_n + 1):
        chain = principal_chain(n)
        report = _chain_report(n, chain, 0, 0)
        assert all(is_principal_word(word) for word in chain)
        assert len({word for word in research.enumerate_paths(n) if is_principal_word(word)}) == len(chain)
        order = principal_root_order(n)
        assert len(order) == n * n
        for index, word in enumerate(chain):
            assert set(research.path_cells(word)) == set(order[:index])
        if n >= 2:
            previous = principal_chain(n - 1)
            assert chain[: len(previous)] == ["NE" + word for word in previous]
        reports.append({
            "n": n,
            "vertices": len(chain),
            "root_additions_checked": n * n,
            "NE_prefix_recursion": n >= 2,
            "shape_exact": True,
            "m": report["m"],
            "L": report["L"],
            "r": report["r"],
        })
    return reports


def verify_ne_shape_preservation(max_n: int = 8) -> int:
    checked = 0
    for old_n in range(1, max_n):
        for word in research.enumerate_paths(old_n):
            assert is_principal_word("NE" + word) == is_principal_word(word)
            checked += 1
    return checked


def _extension(chain: list[str], n: int) -> list[str]:
    return chain[(n - 2) ** 2 - 1 :]


def verify_ndn_disjointness(max_n: int = 8) -> list[dict]:
    reports = []
    for n in range(3, max_n + 1):
        principal = set(principal_chain(n))
        families = {"first_boundary": stable_zone.recursive_boundary_chain(n)}
        if n >= 4:
            families["stable_missing"] = stable_zone.recursive_missing_chain(n)
        for name, chain in families.items():
            assert not (principal & set(chain))
            assert all(not is_principal_word(word) for word in chain)
            base_order = 3 if name == "first_boundary" else 4
            if n > base_order:
                extension = _extension(chain, n)
                assert len(extension) == 2 * n - 2
                first, second = extension[:2]
                index = first.find("E")
                assert index >= 0 and first[index + 1] == "N"
                expected_second = first[:index] + "NE" + first[index + 2 :]
                assert second == expected_second
                assert second.startswith("NN")
                assert all(word.startswith("NN") for word in extension[1:])
                assert {word.count("E") for word in extension} <= {2, 3}
            reports.append({
                "n": n,
                "family": name,
                "vertices": len(chain),
                "intersection_with_principal": 0,
                "NDN_extension_NN_after_first_step": n > base_order,
                "pairwise_disjoint_with_principal": True,
            })
    return reports


def _changed_e_position(lower: str, upper: str) -> int:
    """Position of the E moved by a valley cover, or flipped at the end."""
    assert upper in research.local_covers(lower)
    if lower.endswith("E") and upper == lower[:-1] + "N":
        return len(lower) - 1
    for index in range(len(lower) - 1):
        if (
            lower[index : index + 2] == "EN"
            and upper == lower[:index] + "NE" + lower[index + 2 :]
        ):
            return index + 1
    raise AssertionError((lower, upper))


def deterministic_successor(word: str, priority: str = "right") -> str | None:
    """Move the rightmost/leftmost selectable E; this is not a matching."""
    assert priority in {"left", "right"}
    covers = list(research.local_covers(word))
    if not covers:
        return None
    return sorted(
        covers,
        key=lambda upper: (_changed_e_position(word, upper), upper),
        reverse=priority == "right",
    )[0]


def deterministic_successor_cover(n: int, priority: str = "right") -> list[list[str]]:
    """Greedily cut a deterministic-successor graph into vertex-disjoint chains.

    Sources (vertices without a selected incoming edge) are processed in ordinary
    string lexicographic order, hence E before N.  A chain stops before an already
    visited vertex.  This fully specifies the finite counterexamples saved below.
    """
    paths = research.enumerate_paths(n)
    successor = {word: deterministic_successor(word, priority) for word in paths}
    incoming = {upper for upper in successor.values() if upper is not None}
    sources = sorted(word for word in paths if word not in incoming)
    visited = set()
    chains = []
    for source in sources:
        if source in visited:
            continue
        chain = []
        word = source
        while word is not None and word not in visited:
            chain.append(word)
            visited.add(word)
            word = successor[word]
        assert chain
        chains.append(chain)
    assert visited == set(paths)
    return chains


def _sorted_lengths(chains: list[list[str]]) -> list[int]:
    return sorted((len(chain) for chain in chains), reverse=True)


def _forced_lengths(n: int) -> list[int]:
    multiplicities = research.diagonal_length_multiplicities(n)
    return sorted(
        (length for length, count in multiplicities.items() for _ in range(count)),
        reverse=True,
    )


def verify_failure_rules(max_n: int = 4) -> list[dict]:
    """Exact finite failures; no target polynomial or solver is consulted."""
    assert max_n >= 4
    reports = []
    for n in range(2, max_n + 1):
        forced = _forced_lengths(n)
        for priority in ("right", "left"):
            lengths = _sorted_lengths(deterministic_successor_cover(n, priority))
            reports.append({
                "n": n,
                "priority": priority,
                "source_order": "ordinary string lexicographic order (E before N)",
                "chain_count": len(lengths),
                "lengths": lengths,
                "Gaussian_forced_chain_count": len(forced),
                "Gaussian_forced_lengths": forced,
                "matches_forced_lengths": lengths == forced,
            })
    right = {(row["n"]): row for row in reports if row["priority"] == "right"}
    assert right[2]["lengths"] == [5, 1]
    assert right[3]["lengths"] == [10, 4, 3, 1, 1, 1]
    assert right[3]["Gaussian_forced_lengths"] == [10, 6, 4]
    assert right[4]["chain_count"] == 20
    assert right[4]["Gaussian_forced_chain_count"] == 8
    assert all(not row["matches_forced_lengths"] for row in reports if row["n"] >= 3)
    assert deterministic_successor("NENENN", "right") == "NENNEN"
    assert deterministic_successor("NENNEE", "right") == "NENNEN"
    return reports


def ndn_overlap_regression(max_n: int = 8) -> list[dict]:
    """Finite witnesses that the two NDN chains cannot be combined as stated."""
    reports = []
    for n in range(4, max_n + 1):
        overlap = sorted(
            set(stable_zone.recursive_boundary_chain(n))
            & set(stable_zone.recursive_missing_chain(n))
        )
        assert len(overlap) == n - 3
        reports.append({"n": n, "intersection_size": len(overlap), "words": overlap})
    return reports


def area_rank_diagnostic(max_n: int = 6) -> list[dict]:
    """Compare maximum area-rank size with the Gaussian-forced chain count."""
    assert max_n >= 6
    reports = []
    for n in range(2, max_n + 1):
        rank_sizes = collections.Counter(research.area(word) for word in research.enumerate_paths(n))
        maximum_rank_size = max(rank_sizes.values())
        forced_chain_count = sum(research.diagonal_length_multiplicities(n).values())
        reports.append({
            "n": n,
            "maximum_area_rank_size": maximum_rank_size,
            "Gaussian_forced_chain_count": forced_chain_count,
            "rank_bound_equals_forced_count": maximum_rank_size == forced_chain_count,
        })
    assert [row["maximum_area_rank_size"] for row in reports] == [2, 3, 8, 20, 56]
    assert reports[-1]["Gaussian_forced_chain_count"] == 58
    return reports


def build_analysis(max_n: int = 8) -> dict:
    assert max_n >= 6
    principal_reports = verify_principal(max(max_n, 10))
    ne_checks = verify_ne_shape_preservation(max_n)
    disjoint_reports = verify_ndn_disjointness(max_n)
    cases = []
    for n in range(3, max_n + 1):
        principal = _chain_report(n, principal_chain(n), 0, 0)
        boundary_chain = stable_zone.recursive_boundary_chain(n)
        boundary = _chain_report(n, boundary_chain, 1, n - 1)
        assert not (set(principal["paths"]) & set(boundary["paths"]))
        case = {
            "n": n,
            "principal_plus_boundary": {
                "chains": [principal, boundary],
                "pairwise_disjoint": True,
                "combined_vertices": len(principal["paths"]) + len(boundary["paths"]),
                "complete_decomposition": len(principal["paths"]) + len(boundary["paths"]) == len(research.enumerate_paths(n)),
            },
        }
        if n >= 4:
            missing_chain = stable_zone.recursive_missing_chain(n)
            missing = _chain_report(n, missing_chain, 2, n - 2)
            assert not (set(principal["paths"]) & set(missing["paths"]))
            case["principal_plus_stable_missing"] = {
                "chains": [principal, missing],
                "pairwise_disjoint": True,
                "combined_vertices": len(principal["paths"]) + len(missing["paths"]),
                "complete_decomposition": False,
            }
        cases.append(case)
    return {
        "metadata": {
            "construction_reads_target_coefficients": False,
            "solver_used": False,
            "general_results": [
                "Principal chain has (m,L,r)=(0,n^2+1,0) and crosses all fixed-E components.",
                "Principal and first-boundary chains are disjoint for every n>=3.",
                "Principal and stable-missing chains are disjoint for every n>=4.",
            ],
            "evidence_boundary": (
                "The two NDN chains can overlap each other and are not combined. "
                "These are explicit compatible subfamilies, not a complete path decomposition."
            ),
        },
        "principal_regression": principal_reports,
        "NE_shape_preservation_words_checked": ne_checks,
        "NDN_disjointness_regression": disjoint_reports,
        "NDN_pair_overlap_regression": ndn_overlap_regression(max_n),
        "deterministic_successor_failures": verify_failure_rules(4),
        "area_rank_diagnostic": area_rank_diagnostic(6),
        "cases": cases,
    }


def verify_witness(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    cases_checked = 0
    chains_checked = 0
    for case in data["cases"]:
        n = case["n"]
        for pair_name in ("principal_plus_boundary", "principal_plus_stable_missing"):
            if pair_name not in case:
                continue
            pair = case[pair_name]
            chains = pair["chains"]
            occupied = set()
            for chain in chains:
                report = _chain_report(n, chain["paths"], chain["m"], chain["r"])
                assert report["L"] == chain["L"]
                assert not (occupied & set(chain["paths"]))
                occupied.update(chain["paths"])
                chains_checked += 1
            assert len(occupied) == pair["combined_vertices"]
            assert pair["pairwise_disjoint"]
        cases_checked += 1
    return {"cases_checked": cases_checked, "chains_checked": chains_checked}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)
    verify_parser = subparsers.add_parser("verify")
    verify_parser.add_argument("--max-n", type=int, default=8)
    analyze_parser = subparsers.add_parser("analyze")
    analyze_parser.add_argument("--max-n", type=int, default=8)
    analyze_parser.add_argument("--save", type=Path)
    witness_parser = subparsers.add_parser("verify-witness")
    witness_parser.add_argument("--witness", type=Path, required=True)
    args = parser.parse_args()

    if args.command == "verify":
        result = {
            "principal": verify_principal(max(args.max_n, 10)),
            "NE_shape_preservation_words_checked": verify_ne_shape_preservation(args.max_n),
            "NDN_disjointness": verify_ndn_disjointness(args.max_n),
            "NDN_pair_overlap": ndn_overlap_regression(args.max_n),
            "deterministic_successor_failures": verify_failure_rules(4),
            "area_rank_diagnostic": area_rank_diagnostic(6),
        }
        print(json.dumps(result, ensure_ascii=False, indent=2))
    elif args.command == "analyze":
        result = build_analysis(args.max_n)
        text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
        if args.save:
            args.save.write_text(text, encoding="utf-8")
        print(json.dumps({
            "cases": len(result["cases"]),
            "principal_rows": len(result["principal_regression"]),
            "NDN_rows": len(result["NDN_disjointness_regression"]),
        }, indent=2))
    else:
        print(json.dumps(verify_witness(args.witness), indent=2))


if __name__ == "__main__":
    main()
