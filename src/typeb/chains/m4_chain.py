#!/usr/bin/env python3
"""Unified hook endpoints and one jointly compatible M4 companion chain.

For lambda=(m,1^(r-m)), r=n-q-1, the unified two-E endpoint is
    [n+q-m+1,m-1,n-q-2]_2,
with parameters (m,(n-1)^2+2(q+1-m),n-q-1), for n>=m+q+1.  This is an
endpoint identity, not by itself a chain theorem.

The accepted M4 chain has top [n-1,1,n-2]_2 and parameters
(4,(n-1)^2-4,n-2), realizing lambda=(4,1^(n-6)).  Its order-six base is
reconstructed after all fifteen round-25 chains.  At every n>=7 its row order is
    00 22 1 0^(n-4) 2^(n-4).
There are 16 chains at orders six and seven, 17 at order eight, and n+10 at
every order n>=9.  Coverage is respectively 16*n^2-30*n+4, 17*n^2-32*n+11 at
n=8, and n^3+9*n^2-24*n+4.  At order six, ten of the twelve conjectural stable
strings are jointly realized; M3_q1 and M3_q2 remain.

The arbitrary-order result rests on the root-coordinate and N-block proof in
the documentation.  Finite searches and regressions are diagnostics, not
nonexistence claims or substitutes for that proof.  No target coefficients or
solvers are used.  This is not a complete stable zone, path decomposition,
stable-partition formula proof, or natural area partner.
"""

from __future__ import annotations

import argparse
import collections
import itertools
import json
from pathlib import Path

from typeb.chains import companion_sequence as companion
from typeb.chains import extra_multiplicity as previous
from typeb.chains import five_chains
from typeb.chains import fourteen_chains
from typeb.core import research
from typeb.core import stable_zone
from typeb.chains import two_e_intervals


M4_BASE_CHAIN = [
    "NNNEEENENENN",
    "NNNEEENNEENN",
    "NNNEENENEENN",
    "NNNENEENEENN",
    "NNNENENEEENN",
    "NNNENNEEEENN",
    "NNNENNEEENEN",
    "NNNENNEENEEN",
    "NNNENNENEEEN",
    "NNNENNENEENE",
    "NNNENNENENEE",
    "NNNENNENNEEE",
    "NNNENNENNEEN",
    "NNNENNENNENE",
    "NNNENNENNNEE",
    "NNNENNENNNEN",
    "NNNENNNENNEN",
    "NNNNENNENNEN",
    "NNNNNENENNEN",
    "NNNNNENENNNE",
    "NNNNNENENNNN",
]


def unified_two_e_signature(m: int, q: int, n: int) -> tuple[int, int, int]:
    """Endpoint for lambda=(m,1^(r-m)); no interval or base is implied."""
    assert m >= 1 and q >= 1 and n >= m + q + 1
    return n + q - m + 1, m - 1, n - q - 2


def unified_two_e_top(m: int, q: int, n: int) -> str:
    return five_chains._word2(*unified_two_e_signature(m, q, n))


def unified_parameters(m: int, q: int, n: int) -> tuple[int, int, int]:
    assert m >= 1 and q >= 1 and n >= m + q + 1
    return m, (n - 1) ** 2 + 2 * (q + 1 - m), n - q - 1


def m4_top(n: int) -> str:
    assert n >= 6
    return five_chains._word2(n - 1, 1, n - 2)


def m4_parameters(n: int) -> tuple[int, int, int]:
    assert n >= 6
    return 4, (n - 1) ** 2 - 4, n - 2


def m4_row_sequence(n: int) -> tuple[int, ...]:
    assert n >= 7
    return (0, 0, 2, 2, 1) + (0,) * (n - 4) + (2,) * (n - 4)


def m4_closed_extension(n: int) -> list[str]:
    """Complete interval, including its NE lower endpoint, for n>=7."""
    assert n >= 7
    w2, w3 = five_chains._word2, five_chains._word3
    return (
        [previous.root_count_word(n - 1, 1, n - 2, 0, 0, 0)]
        + [
            w3(2, n - 3, 1, n - 3),
            w3(3, n - 4, 1, n - 3),
            w3(3, n - 4, 2, n - 4),
            w3(3, n - 4, 3, n - 5),
        ]
        + [w3(a, n - a, 2, n - 5) for a in range(3, n)]
        + [w3(n - 1, 1, c, n - 3 - c) for c in range(3, n - 2)]
        + [w2(n - 1, 1, n - 2)]
    )


def m4_chain(n: int) -> list[str]:
    assert n >= 6
    return previous._grow(M4_BASE_CHAIN, 6, m4_closed_extension, n)


def extended_chains(n: int) -> list[list[str]]:
    """Append M4 without modifying any round-25 chain."""
    assert n >= 6
    return previous.extended_chains(n) + [m4_chain(n)]


def expected_parameters(n: int) -> list[tuple[str, int, int, int]]:
    assert n >= 6
    return previous.expected_parameters(n) + [("M4_q1",) + m4_parameters(n)]


def expected_chain_count(n: int) -> int:
    assert n >= 6
    if n <= 7:
        return 16
    if n == 8:
        return 17
    return n + 10


def expected_coverage(n: int) -> int:
    assert n >= 6
    if n <= 7:
        return 16 * n * n - 30 * n + 4
    if n == 8:
        return 17 * n * n - 32 * n + 11
    return n ** 3 + 9 * n * n - 24 * n + 4


def verify_unified_endpoints(max_n: int = 30) -> dict:
    """Exhaustive finite regression of the proved endpoint identities."""
    assert max_n >= 6
    checks = 0
    pairs = 0
    for m in range(1, max_n):
        for q in range(1, max_n):
            if m + q + 1 > max_n:
                continue
            pairs += 1
            for n in range(max(3, m + q + 1), max_n + 1):
                a, b, d = unified_two_e_signature(m, q, n)
                mm, length, r = unified_parameters(m, q, n)
                assert (mm, r) == (m, n - q - 1)
                assert a + b + d == 2 * n - 2
                assert b + 2 * d == 2 * r + m - 3
                top_area = research.area(five_chains._word2(a, b, d))
                assert top_area == n * n - 2 * n + 2 * q + 2 - m
                assert top_area == mm + length - 1
                assert length == n * n + 1 - 2 * r - 2 * mm
                two_e_intervals.validate_signature(n + 1, a + 1, b, d + 1)
                checks += 1
    for n in range(6, max_n + 1):
        assert unified_two_e_top(4, 1, n) == five_chains._word2(n - 2, 3, n - 3)
        assert m4_top(n) == five_chains._word2(n - 1, 1, n - 2)
        assert research.area(m4_top(n)) == research.area(unified_two_e_top(4, 1, n))
        for q in range(1, n - 2):
            assert unified_two_e_top(2, q, n) == companion.companion_top(q, n)
    return {
        "max_n": max_n,
        "parameter_pairs": pairs,
        "endpoint_identity_checks": checks,
        "minimum_partition_order": "m+q+1",
        "slide_invariance_used_for_M4_top": True,
        "endpoint_identity_only_not_chain_existence": True,
        "finite_regression_not_general_proof": True,
    }


def verify_m4_extensions(max_n: int = 30) -> list[dict]:
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        a, b, d = n - 1, 1, n - 2
        sequence = m4_row_sequence(n)
        roots = previous.roots_for_row_sequence(n, a, b, d, sequence)
        coordinate_words = previous.extension_from_row_sequence(a, b, d, sequence)
        closed = m4_closed_extension(n)
        lower = "NE" + m4_top(n - 1)
        interval = five_chains.interval_from_roots(lower, roots)
        assert coordinate_words == closed == interval
        assert len(closed) == len(set(closed)) == 2 * n - 2
        assert closed[0] == lower and closed[-1] == m4_top(n)
        assert five_chains._added_roots(closed) == roots
        assert all(word.startswith("NN") for word in closed[1:])
        for low, high in zip(closed, closed[1:]):
            assert high in research.local_covers(low)
        areas = [research.area(word) for word in closed]
        assert areas == list(range(areas[0], areas[0] + len(areas)))
        reports.append({
            "n": n,
            "family": "M4_q1",
            "row_pattern": previous.row_pattern(sequence),
            "vertices": len(closed),
            "coordinate_and_root_algorithms_match": True,
            "closed_form_matches": True,
            "saturated": True,
            "NN_after_lower_endpoint": True,
        })
    return reports


def verify_m4_parameters(max_n: int = 30) -> list[dict]:
    assert max_n >= 6
    reports = []
    for n in range(6, max_n + 1):
        m, length, r = m4_parameters(n)
        assert research.area(m4_top(n)) == m + length - 1 == n * n - 2 * n
        assert length == n * n + 1 - 2 * r - 2 * m
        partition = [4] + [1] * (r - 4)
        assert partition == [4] + [1] * (n - 6)
        assert sum(partition) == r and partition[0] == m
        multiplicity = research.stable_zone_strings(n, r)[m, length]
        assert multiplicity >= 1
        same_parameters = [
            name for name, mm, ll, rr in expected_parameters(n)
            if (mm, ll, rr) == (m, length, r)
        ]
        assert same_parameters == ["M4_q1"]
        reports.append({
            "n": n,
            "m": m,
            "L": length,
            "r": r,
            "partition": partition,
            "top_area": research.area(m4_top(n)),
            "stable_formula_multiplicity": multiplicity,
            "specified_partition_realized": True,
            "joint_chains_with_same_parameters": same_parameters,
            "complete_stable_zone": False,
        })
    return reports


def order_six_stable_status() -> dict:
    expected = stable_zone.expected_stable_strings(6)
    realized = collections.Counter(
        (m, length) for _, m, length, r in expected_parameters(6) if r <= 4
    )
    remaining = collections.Counter({(3, 23): 1, (3, 25): 1})
    assert expected - realized == remaining
    assert sum(realized.values()) == 10 and sum(expected.values()) == 12
    assert realized <= expected and sum((expected & realized).values()) == 10
    return {
        "expected_stable_strings": 12,
        "stable_strings_realized": 10,
        "remaining_multiset": [
            {"m": m, "L": length, "multiplicity": multiplicity}
            for (m, length), multiplicity in sorted(remaining.items())
        ],
        "M4_partition_at_order_6": [4],
        "remaining_candidates": ["M3_q1", "M3_q2_parallel"],
        "complete_stable_zone": False,
    }


def reconstruct_m4_base() -> dict:
    previous_chains = previous.extended_chains(6)
    report = previous._reconstruct_base(M4_BASE_CHAIN, previous_chains, 4, True)
    assert report["available_paths"] == 545
    assert report["memoized_states"] == 21
    assert report["vertices"] == 21
    return {
        "M4_after_round_25_fifteen_at_order_6": report,
        "allocation_note": (
            "The old individual M4 base was not reused. This base was reconstructed "
            "in the exact path graph left by all fifteen final round-25 chains."
        ),
    }


def extended_case(n: int, enumerate_legal: bool = True) -> dict:
    assert n >= 6
    parameters = expected_parameters(n)
    chains = extended_chains(n)
    assert len(chains) == len(parameters) == expected_chain_count(n)
    reports = [
        five_chains._chain_report(name, chain, m, r)
        for chain, (name, m, length, r) in zip(chains, parameters)
    ]
    assert all(
        report["L"] == length
        for report, (_, _, length, _) in zip(reports, parameters)
    )
    legal = set(research.enumerate_paths(n)) if enumerate_legal else None
    if legal is not None:
        assert all(set(report["paths"]) <= legal for report in reports)
    intersections = {}
    for i, j in itertools.combinations(range(len(chains)), 2):
        left, right = reports[i], reports[j]
        overlap = set(left["paths"]) & set(right["paths"])
        assert not overlap, (n, left["name"], right["name"], sorted(overlap))
        intersections[left["name"] + "__" + right["name"]] = 0
    combined = sum(report["L"] for report in reports)
    assert combined == expected_coverage(n)
    if legal is not None:
        assert combined < len(legal)
    return {
        "n": n,
        "chains": reports,
        "pairwise_intersections": intersections,
        "pairwise_disjoint": True,
        "combined_vertices": combined,
        "total_paths": len(legal) if legal is not None else None,
        "complete_principal_companion_sequence": n == 6 or n >= 9,
        "additional_U2_partition_realized": True,
        "additional_M4_partition_realized": True,
        "complete_decomposition": False,
        "complete_stable_zone": False,
    }


def verify_introduction_scheme(max_n: int = 30) -> list[dict]:
    """Regression for lemma 28.5 after appending the M4 current tail."""
    assert max_n >= 10
    reports = []
    for n in range(10, max_n + 1):
        chains = extended_chains(n)
        new_base = companion.canonical_base(n)
        assert chains[-3] == new_base
        previous_chains = chains[:-3] + chains[-2:]
        m4_tail = set(m4_closed_extension(n))
        m4_maximum = 0
        for chain in previous_chains:
            for word in chain:
                if word.startswith("NE"):
                    continue
                assert word.startswith("NN") and word.count("E") in (0, 1, 2, 3)
                if word.count("E") in (2, 3):
                    first_block = len(word.split("E")[0])
                    assert first_block <= 2 * n - 5
                    if word in m4_tail:
                        m4_maximum = max(m4_maximum, first_block)
        assert m4_maximum == n - 1 <= 2 * n - 5
        assert all(word.startswith("NN") and word.count("E") >= 2 for word in new_base)
        for word in new_base:
            if word.count("E") <= 3:
                assert len(word.split("E")[0]) == 2 * n - 4
        assert all(not set(new_base) & set(chain) for chain in previous_chains)
        reports.append({
            "n": n,
            "introduced_q": n - 3,
            "M4_low_E_first_block_at_most": n - 1,
            "previous_two_or_three_E_first_block_at_most": 2 * n - 5,
            "new_low_E_first_block": 2 * n - 4,
            "pairwise_disjoint_from_previous": True,
            "finite_regression_not_general_proof": True,
        })
    return reports


def verify_closed_disjointness(max_n: int = 30) -> list[dict]:
    """Finite regression only; arbitrary-order disjointness uses N-block forms."""
    assert max_n >= 10
    reports = []
    for n in range(10, max_n + 1):
        case = extended_case(n, enumerate_legal=False)
        reports.append({
            "n": n,
            "chains": len(case["chains"]),
            "pairwise_intersections": len(case["pairwise_intersections"]),
            "combined_vertices": case["combined_vertices"],
            "pairwise_disjoint": True,
            "finite_regression_not_general_proof": True,
        })
    return reports


def _first_01_interval_screen(n: int, a: int, b: int, d: int) -> dict:
    """Enumerate a fixed top after the fixed round-25 family at the same order."""
    old = previous.extended_chains(n)
    occupied = set().union(*map(set, old))
    checked = feasible = 0
    best = len(occupied) + 1
    best_pattern = None
    best_words = None
    feasible_patterns = set()
    for sequence in previous._all_first_01_sequences(a, b, d):
        words = previous.extension_from_row_sequence(a, b, d, sequence)
        intersection = sorted(occupied.intersection(words))
        checked += 1
        feasible += not intersection
        if not intersection:
            feasible_patterns.add(previous.row_pattern(sequence))
        if len(intersection) < best:
            best = len(intersection)
            best_pattern = previous.row_pattern(sequence)
            best_words = intersection
    assert checked == two_e_intervals.linear_extension_count(n, a, b, d, first_01=True)
    return {
        "n": n,
        "signature": [a, b, d],
        "orders_exhausted": checked,
        "feasible": feasible,
        "minimum_intersection": best,
        "best_row_pattern": best_pattern,
        "best_intersection_words": best_words,
        "selected_M4_pattern_feasible": (
            previous.row_pattern(m4_row_sequence(n)) in feasible_patterns
            if (a, b, d) == (n - 1, 1, n - 2) else None
        ),
        "fixed_family_only_not_general_nonexistence": True,
    }


def _rows_from_roots(n: int, a: int, b: int, d: int, roots: list[tuple[int, int]]) -> tuple[int, ...]:
    chains = two_e_intervals.root_chains(n, a, b, d)
    location = {cell: row for row, chain in enumerate(chains) for cell in chain}
    return tuple(location[cell] for cell in roots)


def _simple_row_block_report(n: int, a: int, b: int, d: int) -> list[dict]:
    occupied = set().union(*map(set, previous.extended_chains(n)))
    reports = []
    for permutation in itertools.permutations(range(3)):
        roots = two_e_intervals.row_block_order(n, a, b, d, permutation)
        sequence = _rows_from_roots(n, a, b, d, roots)
        words = previous.extension_from_row_sequence(a, b, d, sequence)
        reports.append({
            "row_permutation": list(permutation),
            "row_pattern": previous.row_pattern(sequence),
            "intersection_size": len(occupied.intersection(words)),
        })
    return reports


def _parameterized_interleaving_screen(max_n: int = 15) -> dict:
    """Screen 0^u 2^v 1 0^(a-1-u) 2^(d-v), not just six block orders."""
    assert max_n >= 7
    common = None
    counts = []
    for n in range(7, max_n + 1):
        a, d = n - 1, n - 2
        occupied = set().union(*map(set, previous.extended_chains(n)))
        feasible = set()
        for u in range(1, a):
            for v in range(d + 1):
                sequence = (
                    (0,) * u + (2,) * v + (1,)
                    + (0,) * (a - 1 - u) + (2,) * (d - v)
                )
                words = previous.extension_from_row_sequence(a, 1, d, sequence)
                if not occupied.intersection(words):
                    feasible.add((u, v))
        common = feasible if common is None else common & feasible
        counts.append({"n": n, "feasible_parameter_pairs": len(feasible)})
    assert common == {(2, 2), (3, 2), (3, 3), (3, 4)}
    assert m4_row_sequence(7) == (0, 0, 2, 2, 1, 0, 0, 0, 2, 2, 2)
    return {
        "form": "0^u 2^v 1 0^(a-1-u) 2^(d-v)",
        "orders": list(range(7, max_n + 1)),
        "counts": counts,
        "common_feasible_u_v": [list(pair) for pair in sorted(common)],
        "selected_u_v": [2, 2],
        "selected_order_7_pattern": previous.row_pattern(m4_row_sequence(7)),
        "finite_screen_not_arbitrary_order_proof": True,
    }


def fixed_family_diagnostics() -> dict:
    """Precise obstacles and failed routes, all scoped to the fixed old family."""
    m3_screen = _first_01_interval_screen(7, 7, 0, 5)
    assert m3_screen["orders_exhausted"] == 252
    assert m3_screen["feasible"] == 0 and m3_screen["minimum_intersection"] == 1
    m4_screen = _first_01_interval_screen(7, 6, 1, 5)
    assert m4_screen["orders_exhausted"] == 1260 and m4_screen["feasible"] == 67
    assert m4_screen["selected_M4_pattern_feasible"] is True
    alternative_screen = _first_01_interval_screen(7, 4, 5, 3)
    assert alternative_screen["orders_exhausted"] == 2520
    assert alternative_screen["feasible"] == 60

    old6 = previous.extended_chains(6)
    occupied6 = set().union(*map(set, old6))
    m3_base, m3_states, available6 = fourteen_chains._find_base(
        five_chains._word2(6, 0, 4), 23, occupied6
    )
    assert m3_base is not None and m3_states == 23 and available6 == 545
    alternative_base, alternative_states, alternative_available = fourteen_chains._find_base(
        five_chains._word2(3, 5, 2), 21, occupied6
    )
    assert alternative_base is None
    assert alternative_states == 1 and alternative_available == 545

    occupancy = []
    for n in range(6, 10):
        top = five_chains._word2(n - 1, 4, n - 5)
        containing = [
            name for (name, *_), chain in zip(previous.expected_parameters(n), previous.extended_chains(n))
            if top in chain
        ]
        assert containing == ([] if n == 6 else ["K3_reallocated"])
        occupancy.append({
            "n": n,
            "top": top,
            "containing_round_25_chains": containing,
            "fixed_top_occupancy_only": True,
        })

    simple_m3 = _simple_row_block_report(7, 7, 0, 5)
    simple_m4 = _simple_row_block_report(7, 6, 1, 5)
    assert [row["intersection_size"] for row in simple_m3] == [2, 2, 2, 2, 2, 2]
    assert [row["intersection_size"] for row in simple_m4] == [3, 7, 1, 2, 8, 6]
    return {
        "scope": "fixed round-25 fifteen-chain family; not a general nonexistence theorem",
        "M3_q1_order_7_old_top": m3_screen,
        "M3_q1_order_6_individual_base": {
            "paths": m3_base,
            "vertices": 23,
            "available_paths": available6,
            "memoized_states": m3_states,
            "disjoint_from_fixed_fifteen_at_order_6": True,
            "joint_arbitrary_order_extension_claimed": False,
        },
        "M3_q2_old_top_occupancy": occupancy,
        "M4_order_7_old_top": m4_screen,
        "M4_order_7_slide_alternative": alternative_screen,
        "M4_order_6_slide_alternative_base_search": {
            "base_found": False,
            "available_paths": alternative_available,
            "memoized_states": alternative_states,
            "not_a_nonexistence_proof": True,
        },
        "simple_row_block_orders_at_order_7": {
            "M3_q1_old_top": simple_m3,
            "M4_q1_old_top": simple_m4,
            "all_twelve_fixed_top_attempts_collide": True,
        },
        "parameterized_interleaving": _parameterized_interleaving_screen(),
        "boundary": (
            "A fixed top being occupied, a fixed family exhausting to zero feasible intervals, "
            "or one DP search failing does not prove nonexistence. M3_q1 and M3_q2 remain open; "
            "the M4 alternative may still work under another allocation or base search."
        ),
    }


def build_analysis(max_n: int = 9, formula_max_n: int = 30, closed_max_n: int = 30) -> dict:
    assert max_n >= 9 and formula_max_n >= max_n and closed_max_n >= 10
    return {
        "metadata": {
            "witness_kind": "M4_companion",
            "general_recurrence_reads_target_coefficients": False,
            "solver_used": False,
            "discovery_provenance": (
                "The unified endpoint came from the recorded conjectural stable partition formula. "
                "The accepted M4 base was independently reconstructed after all fifteen final "
                "round-25 chains. Six simple row-block orders failed; a parameterized interleaving "
                "screen found the selected rule. Fixed recurrences use only explicit words and roots."
            ),
            "general_results": [
                "For lambda=(m,1^(r-m)), r=n-q-1, a unified two-E endpoint is [n+q-m+1,m-1,n-q-2]_2 with parameters (m,(n-1)^2+2(q+1-m),n-q-1).",
                "M4 has top [n-1,1,n-2]_2, row order 00 22 1 0^(n-4) 2^(n-4), and realizes lambda=(4,1^(n-6)).",
                "For every n>=9, n+10 explicit saturated chains are pairwise disjoint and cover n^3+9*n^2-24*n+4 vertices.",
                "At order six, ten of the twelve conjectural stable strings are jointly realized; only M3_q1 and M3_q2 remain.",
            ],
            "evidence_boundary": (
                "The general theorem rests on the root-coordinate/N-block proof and the canonical-base "
                "first-block bound, not regressions through order thirty. The endpoint identity alone "
                "does not produce bases or disjoint intervals. M3 failures are fixed-family diagnostics. "
                "No complete stable zone, path decomposition, stable formula proof, independent algebraic "
                "recomputation of order-five/six targets, or natural area partner is claimed."
            ),
        },
        "base_reconstruction": reconstruct_m4_base(),
        "unified_endpoint_regression": verify_unified_endpoints(formula_max_n),
        "M4_extension_regression": verify_m4_extensions(formula_max_n),
        "M4_parameter_regression": verify_m4_parameters(formula_max_n),
        "U2_parameter_regression": previous.verify_u2_parameters(formula_max_n),
        "order_six_stable_status": order_six_stable_status(),
        "fixed_family_diagnostics": fixed_family_diagnostics(),
        "introduction_scheme_regression": verify_introduction_scheme(max(formula_max_n, closed_max_n)),
        "closed_disjointness_regression": verify_closed_disjointness(closed_max_n),
        "cases": [extended_case(n) for n in range(6, max_n + 1)],
    }


def verify_witness(path: Path) -> dict:
    """Project-side path verification with explicit, optimization-safe failures."""
    require = research.require
    raw = json.loads(path.read_text())
    require(raw["metadata"]["witness_kind"] == "M4_companion", "witness kind")
    require(raw["metadata"]["general_recurrence_reads_target_coefficients"] is False,
            "general recurrence must not read target coefficients")
    require(raw["metadata"]["solver_used"] is False, "solver flag must be false")
    endpoint = raw["unified_endpoint_regression"]
    require(endpoint == verify_unified_endpoints(endpoint["max_n"]),
            "unified endpoint regression, including the explicit area formula")
    cases_checked = chains_checked = intersections_checked = vertices_checked = 0
    edges_checked = 0
    for case in raw["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        expected = {item[0]: item[1:] for item in expected_parameters(n)}
        require(len(case["chains"]) == len(expected) == expected_chain_count(n),
                (n, "chain count"))
        require([row["name"] for row in case["chains"]] == [row[0] for row in expected_parameters(n)],
                (n, "chain names or order"))
        sets = []
        for report in case["chains"]:
            chain = report["paths"]
            require(report["name"] in expected, (n, report["name"], "unknown chain"))
            m, length, r = expected[report["name"]]
            require((report["m"], report["L"], report["r"]) == (m, length, r),
                    (n, report["name"], "parameters"))
            require(len(chain) == len(set(chain)) == length,
                    (n, report["name"], "length or duplicate"))
            require(set(chain) <= legal, (n, report["name"], "illegal path"))
            require(chain[0] == report["bottom"] and chain[-1] == report["top"],
                    (n, report["name"], "endpoints"))
            for lower, upper in zip(chain, chain[1:]):
                require(upper in research.local_covers(lower, legal),
                        (n, report["name"], lower, upper))
                edges_checked += 1
            require([research.area(word) for word in chain] == list(range(m, m + length)),
                    (n, report["name"], "areas"))
            require(n * n + 1 - 2 * m - length == 2 * r,
                    (n, report["name"], "defect"))
            sets.append(set(chain))
            chains_checked += 1
            vertices_checked += len(chain)
        for i, j in itertools.combinations(range(len(sets)), 2):
            require(not sets[i] & sets[j], (n, i, j, "nonempty intersection"))
            intersections_checked += 1
        require(sum(map(len, sets)) == case["combined_vertices"] == expected_coverage(n),
                (n, "coverage"))
        require(case["pairwise_disjoint"] and not case["complete_decomposition"],
                (n, "decomposition flags"))
        require(not case["complete_stable_zone"], (n, "stable-zone flag"))
        require(case["additional_U2_partition_realized"], (n, "U2 flag"))
        require(case["additional_M4_partition_realized"], (n, "M4 flag"))
        complete_companion = n == 6 or n >= 9
        require(case["complete_principal_companion_sequence"] is complete_companion,
                (n, "companion-introduction flag"))
        cases_checked += 1
    stable = raw["order_six_stable_status"]
    require(stable["stable_strings_realized"] == 10 and stable["expected_stable_strings"] == 12,
            "order-six stable status")
    require(stable["remaining_multiset"] == [
        {"m": 3, "L": 23, "multiplicity": 1},
        {"m": 3, "L": 25, "multiplicity": 1},
    ], "order-six remaining strings")
    require(not stable["complete_stable_zone"], "complete stable zone must remain false")
    for row in raw["M4_parameter_regression"]:
        n = row["n"]
        require(row["partition"] == [4] + [1] * (n - 6), (n, "M4 partition"))
        require(row["specified_partition_realized"], (n, "M4 realization"))
        require(not row["complete_stable_zone"], (n, "M4 stable-zone overclaim"))
    for row in raw["U2_parameter_regression"]:
        n = row["n"]
        require(row["partition"] == [2, 2] + [1] * (n - 6), (n, "U2 partition"))
        require(not row["all_largest_part_two_multiplicities_completed"],
                (n, "largest-part-two overclaim"))
    diagnostics = raw["fixed_family_diagnostics"]
    require(diagnostics["M3_q1_order_7_old_top"]["fixed_family_only_not_general_nonexistence"],
            "M3 obstruction scope")
    require(diagnostics["M4_order_6_slide_alternative_base_search"]["not_a_nonexistence_proof"],
            "M4 alternative failure scope")
    return {
        "cases_checked": cases_checked,
        "chains_checked": chains_checked,
        "pairwise_intersections_checked": intersections_checked,
        "vertices_checked": vertices_checked,
        "edges_checked": edges_checked,
        "order_six_stable_strings_realized": 10,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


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
    output = args.output.expanduser().resolve()
    if output.exists() and not args.force:
        parser.error(f"refusing to overwrite existing file without --force: {output}")
    result = build_analysis(args.max_n, args.formula_max_n, args.closed_max_n)
    output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({
        "output": str(output),
        "orders": [case["n"] for case in result["cases"]],
        "chains_per_order": [len(case["chains"]) for case in result["cases"]],
        "covered": [case["combined_vertices"] for case in result["cases"]],
        "base_reconstruction": {
            key: {k: value[k] for k in ("available_paths", "memoized_states", "vertices")}
            for key, value in result["base_reconstruction"].items() if isinstance(value, dict)
        },
        "stable_at_order_six": result["order_six_stable_status"],
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
