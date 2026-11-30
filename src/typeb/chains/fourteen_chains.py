#!/usr/bin/env python3
"""Two-E area identities and fourteen explicit disjoint chains for n>=6.

The two new stable companions have tops
    K_n^(q)=[n+q-1,1,n-q-2]_2, q=2,3,
and parameters (2,(n-1)^2+2*q-2,n-q-1).  Their order-six bases are jointly
reallocated with the G and H2 bases by exact backward path-graph DP.  K2 uses
an explicit 0^(a-3),2,1,0^2,2 root order; K3 uses universal 210.  The fixed
recurrences read no target coefficients and call no solver.

The general theorem is documented in the project reports.  This module provides
machine certificates, not a complete stable zone, path decomposition or natural
area partner.  Four remaining order-six stable strings are screened separately;
individual base availability is not a joint construction.
"""

from __future__ import annotations

import argparse
import collections
import functools
import itertools
import json
from pathlib import Path

from typeb.chains import eleven_chains
from typeb.chains import five_chains
from typeb.core import research
from typeb.core import stable_zone
from typeb.chains import twelve_chains
from typeb.chains import two_e_intervals


MODIFIED_G_BASE_CHAIN = [
    "NENNEENENENE", "NNENEENENENE", "NNNEEENENENE", "NNNEENEENENE",
    "NNNENEEENENE", "NNNNEEEENENE", "NNNNEEENEENE", "NNNNEENEEENE",
    "NNNNENEEEENE", "NNNNNEEEEENE", "NNNNNEEEENEE", "NNNNNEEENEEE",
    "NNNNNEENEEEE", "NNNNNENEEEEE", "NNNNNNEEEEEE", "NNNNNNEEEEEN",
    "NNNNNNEEEENE", "NNNNNNEEENEE", "NNNNNNEENEEE", "NNNNNNEENEEN",
    "NNNNNNEENENE", "NNNNNNEENNEE", "NNNNNNENENEE", "NNNNNNNEENEE",
    "NNNNNNNENEEE", "NNNNNNNNEEEE", "NNNNNNNNEEEN", "NNNNNNNNEENE",
    "NNNNNNNNEENN",
]

K2_BASE_CHAIN = [
    "NNEENNEENENE", "NNENENEENENE", "NNENNEEENENE", "NNENNEEENENN",
    "NNNENEEENENN", "NNNNEEEENENN", "NNNNEEENEENN", "NNNNEENEEENN",
    "NNNNENEEEENN", "NNNNNEEEEENN", "NNNNNEEEENEN", "NNNNNEEENEEN",
    "NNNNNEENEEEN", "NNNNNENEEEEN", "NNNNNENEEENE", "NNNNNENEENEE",
    "NNNNNENENEEE", "NNNNNENENEEN", "NNNNNENENENE", "NNNNNENENNEE",
    "NNNNNENNENEE", "NNNNNENNNEEE", "NNNNNNENNEEE", "NNNNNNENNEEN",
    "NNNNNNNENEEN", "NNNNNNNENENE", "NNNNNNNENENN",
]

MODIFIED_H2_BASE_CHAIN = [
    "NENENNEENENE", "NENNENEENENE", "NENNNEEENENE", "NENNNEENEENE",
    "NENNNENEEENE", "NENNNNEEEENE", "NENNNNEEENEE", "NENNNNEENEEE",
    "NENNNNENEEEE", "NENNNNNEEEEE", "NENNNNNEEEEN", "NENNNNNEEENE",
    "NENNNNNEENEE", "NENNNNNENEEE", "NENNNNNNEEEE", "NENNNNNNEEEN",
    "NENNNNNNEENE", "NENNNNNNEENN", "NNENNNNNEENN", "NNNENNNNEENN",
    "NNNNENNNEENN", "NNNNNENNEENN", "NNNNNENNENEN", "NNNNNENNNEEN",
    "NNNNNENNNENE", "NNNNNNENNENE", "NNNNNNENNNEE", "NNNNNNNENNEE",
    "NNNNNNNNENEE", "NNNNNNNNNEEE", "NNNNNNNNNEEN",
]

K3_BASE_CHAIN = [
    "NENENNEENNEE", "NNEENNEENNEE", "NNENENEENNEE", "NNNEENEENNEE",
    "NNNENEEENNEE", "NNNNEEEENNEE", "NNNNEEENENEE", "NNNNEENEENEE",
    "NNNNENEEENEE", "NNNNENEENEEE", "NNNNENENEEEE", "NNNNENNEEEEE",
    "NNNNENNEEEEN", "NNNNENNEEENE", "NNNNENNEENEE", "NNNNENNENEEE",
    "NNNNENNENEEN", "NNNNENNENENE", "NNNNENNENNEE", "NNNNENNNENEE",
    "NNNNENNNNEEE", "NNNNENNNNEEN", "NNNNENNNNENE", "NNNNENNNNENN",
    "NNNNNENNNENN", "NNNNNNENNENN", "NNNNNNENNNEN", "NNNNNNNENNEN",
    "NNNNNNNNENEN",
]


def signature2(word: str) -> tuple[int, int, int]:
    assert word.count("E") == 2
    return tuple(len(block) for block in word.split("E"))


def companion_top(q: int, n: int) -> str:
    assert q in (2, 3) and n >= 6
    return five_chains._word2(n + q - 1, 1, n - q - 2)


def companion_parameters(q: int, n: int) -> tuple[int, int, int]:
    assert q in (2, 3) and n >= 6
    return 2, (n - 1) ** 2 + 2 * q - 2, n - q - 1


def k2_roots(n: int) -> list[tuple[int, int]]:
    """0^(n-2), first 2, 1, two delayed 0's, remaining 2's."""
    assert n >= 7
    return (
        [(0, j) for j in range(1, n - 1)]
        + [(2, n + 2), (1, n + 1), (0, n - 1), (0, n)]
        + [(2, j) for j in range(n + 3, 2 * n - 2)]
    )


def k3_roots(n: int) -> list[tuple[int, int]]:
    assert n >= 7
    return two_e_intervals.row_block_order(n, n + 2, 1, n - 5, (2, 1, 0))


def k2_extension(n: int) -> list[str]:
    """Closed five-block form; the lower endpoint is listed separately first."""
    assert n >= 7
    w3 = five_chains._word3
    lower = "NE" + companion_top(2, n - 1)
    initial = [w3(1 + k, n - k, 1, n - 5) for k in range(1, n - 1)]
    middle = [
        w3(n - 1, 2, 2, n - 6),
        w3(n - 1, 3, 1, n - 6),
        w3(n, 2, 1, n - 6),
        w3(n + 1, 1, 1, n - 6),
    ]
    final_three_e = [
        w3(n + 1, 1, 2 + h, n - 7 - h) for h in range(n - 6)
    ]
    extension = [lower] + initial + middle + final_three_e + [companion_top(2, n)]
    assert len(extension) == 2 * n - 2
    return extension


def k3_extension(n: int) -> list[str]:
    assert n >= 7
    extension = two_e_intervals.extension_210(n, n + 2, 1, n - 5)
    assert extension[0] == "NE" + companion_top(3, n - 1)
    assert extension[-1] == companion_top(3, n)
    return extension


def _grow(base: list[str], extension, n: int) -> list[str]:
    chain = list(base)
    for order in range(7, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + extension(order)
    return chain


def modified_g_chain(n: int) -> list[str]:
    assert n >= 6
    return _grow(MODIFIED_G_BASE_CHAIN, lambda order: eleven_chains.sequence_extension(2, order), n)


def k2_chain(n: int) -> list[str]:
    assert n >= 6
    return _grow(K2_BASE_CHAIN, k2_extension, n)


def modified_h2_chain(n: int) -> list[str]:
    assert n >= 6
    return _grow(MODIFIED_H2_BASE_CHAIN, lambda order: eleven_chains.sequence_extension(3, order), n)


def k3_chain(n: int) -> list[str]:
    assert n >= 6
    return _grow(K3_BASE_CHAIN, k3_extension, n)


def thirteen_chains(n: int) -> list[list[str]]:
    assert n >= 6
    old = twelve_chains.twelve_chains(n)
    names = [item[0] for item in twelve_chains.expected_parameters(n)]
    replaced = [modified_g_chain(n) if name == "G" else chain for name, chain in zip(names, old)]
    return replaced + [k2_chain(n)]


def fourteen_chains(n: int) -> list[list[str]]:
    assert n >= 6
    old = thirteen_chains(n)
    names = [item[0] for item in twelve_chains.expected_parameters(n)] + ["K2"]
    replaced = [modified_h2_chain(n) if name == "H2" else chain for name, chain in zip(names, old)]
    return replaced + [k3_chain(n)]


def expected_parameters(n: int) -> list[tuple[str, int, int, int]]:
    assert n >= 6
    return twelve_chains.expected_parameters(n) + [
        ("K2",) + companion_parameters(2, n),
        ("K3",) + companion_parameters(3, n),
    ]


def _reconstruct_base(base: list[str], previous: list[list[str]], m: int) -> dict:
    """Reverse-lexicographic exact backward DP in the available covering graph."""
    legal = set(research.enumerate_paths(6))
    occupied = set().union(*(set(chain) for chain in previous))
    available = legal - occupied
    predecessors = {word: [] for word in available}
    for word in sorted(available):
        for upper in research.local_covers(word, legal):
            if upper in available:
                predecessors[upper].append(word)
    for lower_list in predecessors.values():
        lower_list.sort(reverse=True)

    @functools.lru_cache(None)
    def visit(current: str, steps: int):
        if steps == 0:
            return (current,)
        for lower in predecessors.get(current, []):
            prefix = visit(lower, steps - 1)
            if prefix is not None:
                return prefix + (current,)
        return None

    reconstructed = visit(base[-1], len(base) - 1)
    assert reconstructed is not None and list(reconstructed) == base
    assert len(base) == len(set(base)) and set(base) <= available
    for lower, upper in zip(base, base[1:]):
        assert upper in research.local_covers(lower, legal)
    assert [research.area(word) for word in base] == list(range(m, m + len(base)))
    return {
        "method": "exact backward path-graph dynamic programming, reverse-lexicographic predecessors",
        "top": base[-1],
        "vertices": len(base),
        "area_bottom": m,
        "area_top": m + len(base) - 1,
        "previous_chain_count": len(previous),
        "available_paths": len(available),
        "memoized_states": visit.cache_info().currsize,
        "matches_hard_coded_base": True,
        "old_decomposition_paths_read": False,
        "target_file_read": False,
    }


def reconstruct_bases() -> dict:
    twelve6 = twelve_chains.twelve_chains(6)
    names6 = [item[0] for item in twelve_chains.expected_parameters(6)]
    without_g = [chain for name, chain in zip(names6, twelve6) if name != "G"]
    g_report = _reconstruct_base(MODIFIED_G_BASE_CHAIN, without_g, 1)
    k2_report = _reconstruct_base(K2_BASE_CHAIN, without_g + [MODIFIED_G_BASE_CHAIN], 2)

    thirteen6 = thirteen_chains(6)
    names13 = names6 + ["K2"]
    without_h2 = [chain for name, chain in zip(names13, thirteen6) if name != "H2"]
    h2_report = _reconstruct_base(MODIFIED_H2_BASE_CHAIN, without_h2, 1)
    k3_report = _reconstruct_base(K3_BASE_CHAIN, without_h2 + [MODIFIED_H2_BASE_CHAIN], 2)
    return {
        "modified_G": g_report,
        "K2_after_modified_G": k2_report,
        "modified_H2_after_thirteen": h2_report,
        "K3_after_modified_H2": k3_report,
        "allocation_note": (
            "Each pair is allocated in sequence: modified G then K2, and modified H2 then K3. "
            "Forward lexicographic first-hit trials failed for the companion; reverse order succeeded. "
            "This is base-path reconstruction, not a target-guided decomposition."
        ),
    }


def verify_two_e_area_identities(max_n: int = 12) -> list[dict]:
    """Finite regressions for the proved formulas area=n^2-3-b-2d and slide invariance."""
    assert max_n >= 2
    reports = []
    for n in range(2, max_n + 1):
        legal = set(research.enumerate_paths(n))
        words = [word for word in legal if word.count("E") == 2]
        slides = 0
        for word in words:
            a, b, d = signature2(word)
            assert a + b + d == 2 * n - 2
            assert research.area(word) == n * n - 3 - b - 2 * d
            if a >= 1 and d >= 1:
                slid = five_chains._word2(a - 1, b + 2, d - 1)
                if slid in legal:
                    assert research.area(slid) == research.area(word)
                    slides += 1
        reports.append({
            "n": n,
            "legal_two_E_words": len(words),
            "area_formula_checks": len(words),
            "legal_slide_pairs_checked": slides,
        })
    return reports


def verify_stable_companions(max_n: int = 30) -> list[dict]:
    assert max_n >= 6
    reports = []
    for q in (2, 3):
        for n in range(6, max_n + 1):
            m, length, r = companion_parameters(q, n)
            assert research.area(companion_top(q, n)) == m + length - 1
            assert length == n * n + 1 - 2 * r - 2 * m
            stable = research.stable_zone_strings(n, r)
            # Other partitions with the same largest part contribute to this entry.
            assert stable[m, length] >= 1
            reports.append({
                "q": q,
                "n": n,
                "partition": [2] + [1] * (r - 2),
                "m": m,
                "L": length,
                "r": r,
                "top_area": research.area(companion_top(q, n)),
                "stable_formula_multiplicity": stable[m, length],
                "partition_realized": True,
            })
    return reports


def verify_future_endpoint_formulas(max_n: int = 30) -> list[dict]:
    """General endpoint identities only; these are not accepted chain recurrences."""
    assert max_n >= 6
    specifications = [
        ("U2_parallel_to_S", lambda n: (n - 2, 5, n - 5), 2, lambda n: n - 2, lambda n: (n - 1) ** 2, 2),
        ("M3_q1", lambda n: (n, 0, n - 2), 3, lambda n: n - 2, lambda n: (n - 1) ** 2 - 2, 1),
        ("M3_q2_parallel", lambda n: (n - 1, 4, n - 5), 3, lambda n: n - 3, lambda n: (n - 1) ** 2, 1),
        ("M4_q1", lambda n: (n - 1, 1, n - 2), 4, lambda n: n - 2, lambda n: (n - 1) ** 2 - 4, 1),
    ]
    reports = []
    for n in range(6, max_n + 1):
        for name, signature, m, r_function, length_function, required in specifications:
            a, b, d = signature(n)
            length = length_function(n)
            r = r_function(n)
            assert a + b + d == 2 * n - 2 and min(a, b, d) >= 0
            assert research.area(five_chains._word2(a, b, d)) == m + length - 1
            assert length == n * n + 1 - 2 * r - 2 * m
            assert research.stable_zone_strings(n, r)[m, length] >= required
            two_e_intervals.validate_signature(n + 1, a + 1, b, d + 1)
            reports.append({
                "name": name,
                "n": n,
                "signature": [a, b, d],
                "m": m,
                "L": length,
                "r": r,
                "NDN_admissible_at_next_order": True,
                "accepted_as_chain": False,
            })
    return reports


def verify_extension_formulas(max_n: int = 30) -> list[dict]:
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        for family, extension, roots in (
            ("K2", k2_extension(n), k2_roots(n)),
            ("K3", k3_extension(n), k3_roots(n)),
        ):
            assert len(extension) == len(set(extension)) == 2 * n - 2
            for lower, upper in zip(extension, extension[1:]):
                assert upper in research.local_covers(lower)
            areas = [research.area(word) for word in extension]
            assert areas == list(range(areas[0], areas[0] + len(extension)))
            assert five_chains._added_roots(extension) == roots
            assert extension[1:] and all(word.startswith("NN") for word in extension[1:])
            reports.append({
                "n": n,
                "family": family,
                "vertices": len(extension),
                "saturated": True,
                "NN_after_lower_endpoint": True,
                "root_coordinate_certificate": True,
            })
        expected_k2_roots = two_e_intervals.roots(n, n + 1, 1, n - 4)
        assert set(k2_roots(n)) == set(expected_k2_roots)
        assert set(k3_roots(n)) == set(two_e_intervals.roots(n, n + 2, 1, n - 5))
    return reports


def verify_root_order_equivalence(max_n: int = 10) -> list[dict]:
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        k2 = five_chains.interval_from_roots("NE" + companion_top(2, n - 1), k2_roots(n))
        k3 = five_chains.interval_from_roots("NE" + companion_top(3, n - 1), k3_roots(n))
        assert k2 == k2_extension(n)
        assert k3 == k3_extension(n)
        reports.extend([
            {"n": n, "family": "K2", "matches_closed_form": True},
            {"n": n, "family": "K3", "matches_closed_form": True},
        ])
    return reports


def fourteen_case(n: int, enumerate_legal: bool = True) -> dict:
    assert n >= 6
    parameters = expected_parameters(n)
    reports = [
        five_chains._chain_report(name, chain, m, r)
        for chain, (name, m, length, r) in zip(fourteen_chains(n), parameters)
    ]
    assert all(report["L"] == length for report, (_, _, length, _) in zip(reports, parameters))
    legal = set(research.enumerate_paths(n)) if enumerate_legal else None
    if legal is not None:
        assert all(set(report["paths"]) <= legal for report in reports)
    intersections = {}
    for i, j in itertools.combinations(range(14), 2):
        left, right = reports[i], reports[j]
        overlap = set(left["paths"]) & set(right["paths"])
        assert not overlap, (n, left["name"], right["name"], sorted(overlap))
        intersections[left["name"] + "__" + right["name"]] = 0
    combined = sum(report["L"] for report in reports)
    assert combined == 14 * n * n - 26 * n + 6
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
        "complete_stable_zone": False,
    }


def verify_closed_disjointness(max_n: int = 30) -> list[dict]:
    """Closed-form-only regressions; the arbitrary-n proof is the N-block argument."""
    assert max_n >= 10
    reports = []
    for n in range(10, max_n + 1):
        case = fourteen_case(n, enumerate_legal=False)
        reports.append({
            "n": n,
            "chains": 14,
            "pairwise_intersections": 91,
            "combined_vertices": case["combined_vertices"],
            "pairwise_disjoint": True,
        })
    return reports


def _find_base(end: str, length: int, occupied: set[str]) -> tuple[list[str] | None, int, int]:
    legal = set(research.enumerate_paths(6))
    available = legal - occupied
    if end not in available:
        return None, 0, len(available)
    predecessors = {word: [] for word in available}
    for word in sorted(available):
        for upper in research.local_covers(word, legal):
            if upper in available:
                predecessors[upper].append(word)
    for lower_list in predecessors.values():
        lower_list.sort(reverse=True)

    @functools.lru_cache(None)
    def visit(current: str, steps: int):
        if steps == 0:
            return (current,)
        for lower in predecessors.get(current, []):
            prefix = visit(lower, steps - 1)
            if prefix is not None:
                return prefix + (current,)
        return None

    answer = visit(end, length - 1)
    return (list(answer) if answer is not None else None), visit.cache_info().currsize, len(available)


def remaining_stable_screen() -> dict:
    """Four order-six individual witnesses, explicitly not a joint allocation."""
    n = 6
    old_parameters = expected_parameters(6)
    have = collections.Counter((m, length) for _, m, length, r in old_parameters if r <= 4)
    missing = stable_zone.expected_stable_strings(6) - have
    assert missing == collections.Counter({(2, 25): 1, (3, 23): 1, (3, 25): 1, (4, 21): 1})
    specifications = [
        ("U2_parallel_to_S", 2, 25, 4, (4, 5, 1), "[n-2,5,n-5]_2"),
        ("M3_q1", 3, 23, 4, (6, 0, 4), "[n,0,n-2]_2"),
        ("M3_q2_parallel", 3, 25, 3, (5, 4, 1), "[n-1,4,n-5]_2"),
        ("M4_q1", 4, 21, 4, (5, 1, 4), "[n-1,1,n-2]_2"),
    ]
    occupied = set().union(*(set(chain) for chain in fourteen_chains(6)))
    candidates = []
    for name, m, length, r, signature, general_top in specifications:
        end = five_chains._word2(*signature)
        assert research.area(end) == m + length - 1
        base, states, available = _find_base(end, length, occupied)
        assert base is not None
        assert [research.area(word) for word in base] == list(range(m, m + length))
        assert not set(base) & occupied
        candidates.append({
            "name": name,
            "m": m,
            "L": length,
            "r": r,
            "order_six_top_signature": list(signature),
            "general_top_formula": general_top,
            "top_area_identity_verified": True,
            "individual_base": base,
            "individual_base_disjoint_from_fourteen": True,
            "memoized_states": states,
            "available_paths": available,
            "jointly_allocated": False,
        })
    return {
        "n": 6,
        "expected_stable_strings": sum(stable_zone.expected_stable_strings(6).values()),
        "stable_strings_realized_by_fourteen": sum(have.values()),
        "remaining_multiset": [
            {"m": m, "L": length, "multiplicity": multiplicity}
            for (m, length), multiplicity in sorted(missing.items())
        ],
        "candidates": candidates,
        "boundary": (
            "Each candidate has an individual base after the fixed fourteen chains. The four bases "
            "are not asserted to be jointly disjoint, and no general NDN extensions are claimed for them."
        ),
    }


def build_analysis(max_n: int = 9, formula_max_n: int = 30, closed_max_n: int = 30) -> dict:
    assert max_n >= 7 and formula_max_n >= max_n and closed_max_n >= 10
    return {
        "metadata": {
            "general_recurrence_reads_target_coefficients": False,
            "solver_used": False,
            "discovery_provenance": (
                "Stable endpoint parameters came from the recorded conjectural partition formula. "
                "All accepted order-six bases were independently reconstructed by exact path-graph DP; "
                "G/H2 were jointly reallocated with K2/K3. Fixed recurrences use only explicit words and roots."
            ),
            "general_results": [
                "Every legal two-E word [a,b,d]_2 at order n has area n^2-3-b-2d.",
                "The slide [a,b,d]->[a-1,b+2,d-1] preserves area whenever both words are legal.",
                "A stable two-E endpoint must satisfy b+2d=2r+m-3 and a=2n-2-b-d.",
                "K2/K3 realize lambda=(2,1^(r-2)) for q=2,3 and give fourteen disjoint chains for every n>=6.",
            ],
            "evidence_boundary": (
                "Fourteen chains cover 14*n^2-26*n+6 vertices, not a complete decomposition or stable zone. "
                "Four remaining order-six stable strings have only individual finite bases here. "
                "The stable formula remains conjectural and no natural area partner is claimed."
            ),
        },
        "base_reconstruction": reconstruct_bases(),
        "two_E_area_regression": verify_two_e_area_identities(),
        "stable_companion_regression": verify_stable_companions(formula_max_n),
        "future_endpoint_formula_regression": verify_future_endpoint_formulas(formula_max_n),
        "extension_formula_regression": verify_extension_formulas(formula_max_n),
        "root_order_equivalence_regression": verify_root_order_equivalence(max(10, max_n)),
        "closed_disjointness_regression": verify_closed_disjointness(closed_max_n),
        "remaining_stable_screen": remaining_stable_screen(),
        "cases": [fourteen_case(n) for n in range(6, max_n + 1)],
    }


def verify_witness(path: Path) -> dict:
    raw = json.loads(path.read_text())
    assert raw["metadata"]["general_recurrence_reads_target_coefficients"] is False
    assert raw["metadata"]["solver_used"] is False
    cases_checked = chains_checked = 0
    for case in raw["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        chains = []
        for report in case["chains"]:
            chain = report["paths"]
            assert len(chain) == len(set(chain)) == report["L"]
            assert set(chain) <= legal
            assert chain[0] == report["bottom"] and chain[-1] == report["top"]
            for lower, upper in zip(chain, chain[1:]):
                assert upper in research.local_covers(lower, legal)
            assert [research.area(word) for word in chain] == list(range(report["m"], report["m"] + report["L"]))
            assert n * n + 1 - 2 * report["m"] - report["L"] == 2 * report["r"]
            chains.append(set(chain))
            chains_checked += 1
        for i, j in itertools.combinations(range(len(chains)), 2):
            assert not chains[i] & chains[j]
        assert sum(map(len, chains)) == case["combined_vertices"]
        assert case["pairwise_disjoint"] and not case["complete_decomposition"]
        cases_checked += 1
    occupied = set().union(*(set(chain) for chain in fourteen_chains(6)))
    legal6 = set(research.enumerate_paths(6))
    for candidate in raw["remaining_stable_screen"]["candidates"]:
        base = candidate["individual_base"]
        assert len(base) == len(set(base)) == candidate["L"]
        assert set(base) <= legal6 and not set(base) & occupied
        assert base[-1] == five_chains._word2(*candidate["order_six_top_signature"])
        assert [research.area(word) for word in base] == list(range(candidate["m"], candidate["m"] + candidate["L"]))
        assert 36 + 1 - 2 * candidate["m"] - candidate["L"] == 2 * candidate["r"]
        for lower, upper in zip(base, base[1:]):
            assert upper in research.local_covers(lower, legal6)
    return {"cases_checked": cases_checked, "chains_checked": chains_checked, "individual_candidate_bases": 4}


def main() -> None:
    if not __debug__:
        raise RuntimeError("Do not use python -O: internal construction assertions must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path,
        help="new JSON output; required for regeneration and never overwritten unless --force is given",
    )
    parser.add_argument("--force", action="store_true", help="explicitly permit replacing --output")
    parser.add_argument("--max-n", type=int, default=9)
    parser.add_argument("--formula-max-n", type=int, default=30)
    parser.add_argument("--closed-max-n", type=int, default=30)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    if args.output is None:
        parser.error("regeneration requires an explicit --output; read-only use: --verify WITNESS")
    if args.output.exists() and not args.force:
        parser.error(f"refusing to overwrite existing file without --force: {args.output}")
    result = build_analysis(args.max_n, args.formula_max_n, args.closed_max_n)
    args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({
        "output": str(args.output),
        "orders": [case["n"] for case in result["cases"]],
        "chains_per_order": 14,
        "covered": [case["combined_vertices"] for case in result["cases"]],
        "remaining_stable_candidates": len(result["remaining_stable_screen"]["candidates"]),
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
