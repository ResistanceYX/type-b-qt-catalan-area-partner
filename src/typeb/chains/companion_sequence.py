#!/usr/bin/env python3
"""Explicit staggered bases for the full principal companion sequence.

For K_n^(q)=[n+q-1,1,n-q-2]_2, the parameters are
(2,(n-1)^2+2*q-2,n-q-1), realizing lambda=(2,1^(r-2)) in the recorded stable
partition formula. The existing q=1,2 chains are retained. K3 delays its row-1
root by one further row-0 root, K4 starts from an explicit order-eight base and
uses 210, K5 starts from an explicit order-nine base, and every q>=6 starts from
a canonical column-descending base at order q+3 and uses 102 thereafter.

At orders six and seven there are fourteen chains, at order eight fifteen, and
at every order n>=9 there are n+8 pairwise disjoint saturated chains covering
n^3+7*n^2-20*n+6 vertices. This realizes every member q=1,...,n-3 of the
principal companion sequence for n>=9. It does not realize additional
partitions having the same largest part, complete the stable zone, decompose all
paths, or define a natural area partner. No target coefficients or solvers are
used by the fixed constructions.
"""

from __future__ import annotations

import argparse
import functools
import itertools
import json
from pathlib import Path

from typeb.chains import five_chains
from typeb.chains import fourteen_chains
from typeb.core import research
from typeb.chains import two_e_intervals


K4_BASE_CHAIN = ['NNEENENENENENENN', 'NNEENENENENENNEN', 'NNEENENENENENNNE', 'NNEENENENENENNNN', 'NNEENENENENNENNN', 'NNEENENENENNNENN', 'NNEENENENENNNNEN', 'NNEENENENENNNNNE', 'NNEENENENENNNNNN', 'NNEENENENNENNNNN', 'NNEENENENNNENNNN', 'NNEENENENNNNENNN', 'NNEENENENNNNNENN', 'NNEENENENNNNNNEN', 'NNEENENENNNNNNNE', 'NNEENENENNNNNNNN', 'NNEENENNENNNNNNN', 'NNEENENNNENNNNNN', 'NNEENENNNNENNNNN', 'NNEENENNNNNENNNN', 'NNEENENNNNNNENNN', 'NNEENENNNNNNNENN', 'NNEENENNNNNNNNEN', 'NNEENENNNNNNNNNE', 'NNEENNENNNNNNNNE', 'NNEENNNENNNNNNNE', 'NNEENNNNENNNNNNE', 'NNEENNNNNENNNNNE', 'NNEENNNNNNENNNNE', 'NNEENNNNNNNENNNE', 'NNEENNNNNNNNENNE', 'NNEENNNNNNNNNENE', 'NNEENNNNNNNNNNEE', 'NNENENNNNNNNNNEE', 'NNENNENNNNNNNNEE', 'NNENNNENNNNNNNEE', 'NNENNNNENNNNNNEE', 'NNENNNNNENNNNNEE', 'NNENNNNNNENNNNEE', 'NNENNNNNNNENNNEE', 'NNENNNNNNNNENNEE', 'NNENNNNNNNNNENEE', 'NNENNNNNNNNNENEN', 'NNENNNNNNNNNENNE', 'NNENNNNNNNNNENNN', 'NNENNNNNNNNNNENN', 'NNNENNNNNNNNNENN', 'NNNNENNNNNNNNENN', 'NNNNNENNNNNNNENN', 'NNNNNNENNNNNNENN', 'NNNNNNNENNNNNENN', 'NNNNNNNNENNNNENN', 'NNNNNNNNNENNNENN', 'NNNNNNNNNNENNENN', 'NNNNNNNNNNNENENN']

K5_BASE_CHAIN = ['NENENENENNEENENENN', 'NENENENENNEENENNEN', 'NENENENENNEENENNNE', 'NENENENENNEENENNNN', 'NENENENENNEENNENNN', 'NENENENENNEENNNENN', 'NENENENENNENENNENN', 'NENENENENNENENNNEN', 'NENENENENNENENNNNE', 'NENENENENNNEENNNNE', 'NENENENENNNENENNNE', 'NENENENENNNENNENNE', 'NENENENENNNENNNENE', 'NENENENENNNENNNNEE', 'NENENENENNNENNNNEN', 'NENENENENNNNENNNEN', 'NENENENENNNNNENNEN', 'NENENENNENNNNENNEN', 'NENENENNENNNNENNNE', 'NENENENNENNNNNENNE', 'NENENENNNENNNNENNE', 'NENENENNNENNNNNENE', 'NENENNENNENNNNNENE', 'NENENNENNNENNNNENE', 'NENENNENNNNENNNENE', 'NENENNENNNNNENNENE', 'NENENNENNNNNENNENN', 'NENENNENNNNNENNNEN', 'NENENNENNNNNENNNNE', 'NENENNENNNNNNENNNE', 'NENENNNENNNNNENNNE', 'NENENNNENNNNNNENNE', 'NENENNNNENNNNNENNE', 'NENENNNNENNNNNENNN', 'NENENNNNNENNNNENNN', 'NENENNNNNNENNNENNN', 'NENENNNNNNNENNENNN', 'NENNENNNNNNENNENNN', 'NENNENNNNNNENNNENN', 'NENNENNNNNNENNNNEN', 'NENNENNNNNNENNNNNE', 'NENNENNNNNNNENNNNE', 'NENNNENNNNNNENNNNE', 'NENNNENNNNNNNENNNE', 'NENNNENNNNNNNNENNE', 'NENNNENNNNNNNNNENE', 'NENNNENNNNNNNNNNEE', 'NENNNENNNNNNNNNNEN', 'NENNNENNNNNNNNNNNE', 'NENNNNENNNNNNNNNNE', 'NENNNNNENNNNNNNNNE', 'NENNNNNNENNNNNNNNE', 'NENNNNNNNENNNNNNNE', 'NENNNNNNNNENNNNNNE', 'NENNNNNNNNNENNNNNE', 'NENNNNNNNNNNENNNNE', 'NENNNNNNNNNNNENNNE', 'NENNNNNNNNNNNNENNE', 'NENNNNNNNNNNNNNENE', 'NNENNNNNNNNNNNNENE', 'NNENNNNNNNNNNNNENN', 'NNNENNNNNNNNNNNENN', 'NNNNENNNNNNNNNNENN', 'NNNNNENNNNNNNNNENN', 'NNNNNNENNNNNNNNENN', 'NNNNNNNENNNNNNNENN', 'NNNNNNNNENNNNNNENN', 'NNNNNNNNNENNNNNENN', 'NNNNNNNNNNENNNNENN', 'NNNNNNNNNNNENNNENN', 'NNNNNNNNNNNNENNENN', 'NNNNNNNNNNNNNENENN']


def companion_top(q: int, n: int) -> str:
    assert q >= 1 and n >= q + 3
    return five_chains._word2(n + q - 1, 1, n - q - 2)


def companion_parameters(q: int, n: int) -> tuple[int, int, int]:
    assert q >= 1 and n >= q + 3
    return 2, (n - 1) ** 2 + 2 * q - 2, n - q - 1


def root_count_word(a: int, d: int, x: int, y: int, z: int) -> str:
    """N-block word after x,y,z roots in rows 0,1,2 of a b=1 interval.

    The lower endpoint is [1,a-1,1,d-1]_3. The formula is valid for
    0<=x<a, y in {0,1}, 0<=z<=d; row 0 counts its roots from j=1 onward.
    """
    assert a >= 2 and d >= 1 and 0 <= x < a and y in (0, 1) and 0 <= z <= d
    w2, w3 = five_chains._word2, five_chains._word3
    if z < d:
        if y == 0:
            return w3(1 + x, a - 1 - x, 1 + z, d - 1 - z)
        return w3(1 + x, a - x, z, d - 1 - z)
    if y == 0:
        return w2(1 + x, a - 1 - x, d + 1)
    return w2(1 + x, a - x, d)


def canonical_base_roots(n: int) -> list[tuple[int, int]]:
    """Column-descending root order for the reverse-canonical base at order n."""
    assert n >= 4
    roots = [(0, 2)]
    for j in range(3, 2 * n - 4):
        height = min(j - 1, 2 * n - j - 1)
        roots.extend((i, j) for i in range(height, -1, -1))
    roots.extend((i, 2 * n - 4) for i in (3, 2, 1))
    roots.append((2, 2 * n - 3))
    assert len(roots) == n * n - 8
    return roots


def canonical_base_bottom(n: int) -> str:
    assert n >= 4
    return "NNENEE" + "NE" * (n - 3)


def canonical_base(n: int) -> list[str]:
    """A saturated chain of length n^2-7 from area 2 to [2n-4,1,1]_2."""
    assert n >= 4
    chain = five_chains.interval_from_roots(canonical_base_bottom(n), canonical_base_roots(n))
    assert len(chain) == n * n - 7
    assert chain[-1] == five_chains._word2(2 * n - 4, 1, 1)
    return chain


def canonical_low_e_suffix(n: int) -> list[str]:
    """The only four canonical-base words with at most three E's."""
    assert n >= 4
    prefix = "N" * (2 * n - 4)
    return [prefix + "EEEN", prefix + "EENE", prefix + "ENEE", prefix + "ENEN"]


def companion_roots(q: int, n: int) -> list[tuple[int, int]]:
    """Delayed 210 for q=3, 210 for q=4, and 102 for every q>=5."""
    assert q >= 3 and n >= q + 4
    a, d = n + q - 1, n - q - 2
    row0, row1, row2 = two_e_intervals.root_chains(n, a, 1, d)
    if q == 3:
        return [row0[0]] + row2 + row0[1:2] + row1 + row0[2:]
    if q == 4:
        return two_e_intervals.row_block_order(n, a, 1, d, (2, 1, 0))
    return two_e_intervals.row_block_order(n, a, 1, d, (1, 0, 2))


def companion_extension(q: int, n: int) -> list[str]:
    """Independent closed N/E word forms for the selected root orders."""
    assert q >= 3 and n >= q + 4
    a, d = n + q - 1, n - q - 2
    lower = "NE" + companion_top(q, n - 1)
    w2, w3 = five_chains._word2, five_chains._word3
    if q in (3, 4):
        moving_last_e = [w3(2, a - 2, 1 + h, d - 1 - h) for h in range(d)]
        if q == 4:
            two_e_finish = [w2(2, a - 2, d + 1), w2(2, a - 1, d)]
        else:
            # Delaying row 1 replaces [2,a-1,d] by [3,a-3,d+1].
            two_e_finish = [w2(2, a - 2, d + 1), w2(3, a - 3, d + 1)]
        moving_first_e = [w2(2 + k, a - 1 - k, d) for k in range(1, a - 1)]
        extension = [lower] + moving_last_e + two_e_finish + moving_first_e
    else:
        first = w3(2, a - 2, 1, d - 1)
        row1_then_row0 = [w3(2 + k, a - 1 - k, 0, d - 1) for k in range(a - 1)]
        last_column = [w3(a, 1, h, d - 1 - h) for h in range(1, d)]
        extension = [lower, first] + row1_then_row0 + last_column + [companion_top(q, n)]
    assert len(extension) == len(set(extension)) == 2 * n - 2
    assert extension[-1] == companion_top(q, n)
    return extension


def _grow(base: list[str], q: int, first_order: int, n: int) -> list[str]:
    chain = list(base)
    for order in range(first_order + 1, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + companion_extension(q, order)
    return chain


def modified_k3_chain(n: int) -> list[str]:
    assert n >= 6
    return _grow(fourteen_chains.K3_BASE_CHAIN, 3, 6, n)


def k4_chain(n: int) -> list[str]:
    assert n >= 8
    return _grow(K4_BASE_CHAIN, 4, 8, n)


def k5_chain(n: int) -> list[str]:
    assert n >= 9
    return _grow(K5_BASE_CHAIN, 5, 9, n)


def canonical_companion_chain(q: int, n: int) -> list[str]:
    assert q >= 6 and n >= q + 3
    return _grow(canonical_base(q + 3), q, q + 3, n)


def modified_fourteen_chains(n: int) -> list[list[str]]:
    assert n >= 6
    names = [item[0] for item in fourteen_chains.expected_parameters(n)]
    return [
        modified_k3_chain(n) if name == "K3" else chain
        for name, chain in zip(names, fourteen_chains.fourteen_chains(n))
    ]


def sequence_chains(n: int) -> list[list[str]]:
    assert n >= 6
    chains = modified_fourteen_chains(n)
    if n >= 8:
        chains.append(k4_chain(n))
    if n >= 9:
        chains.append(k5_chain(n))
        chains.extend(canonical_companion_chain(q, n) for q in range(6, n - 2))
    return chains


def expected_parameters(n: int) -> list[tuple[str, int, int, int]]:
    assert n >= 6
    result = [
        ("K3_delayed" if name == "K3" else name, m, length, r)
        for name, m, length, r in fourteen_chains.expected_parameters(n)
    ]
    if n >= 8:
        result.append(("K4",) + companion_parameters(4, n))
    if n >= 9:
        result.append(("K5",) + companion_parameters(5, n))
        result.extend(
            (f"K{q}",) + companion_parameters(q, n)
            for q in range(6, n - 2)
        )
    return result


def expected_coverage(n: int) -> int:
    assert n >= 6
    if n <= 7:
        return 14 * n * n - 26 * n + 6
    if n == 8:
        return 15 * n * n - 28 * n + 13
    return n ** 3 + 7 * n * n - 20 * n + 6


def verify_canonical_bases(max_n: int = 30) -> list[dict]:
    assert max_n >= 4
    reports = []
    for n in range(4, max_n + 1):
        chain = canonical_base(n)
        roots = canonical_base_roots(n)
        assert five_chains._added_roots(chain) == roots
        assert all(word.startswith("NN") for word in chain)
        assert [research.area(word) for word in chain] == list(range(2, n * n - 5))
        assert chain[-4:] == canonical_low_e_suffix(n)
        assert sum(word.count("E") <= 3 for word in chain) == 4
        layer_sizes = {
            e: sum(word.count("E") == e for word in chain) for e in range(2, n + 1)
        }
        assert layer_sizes[2] == 1 and layer_sizes[3] == 3
        assert layer_sizes[n] == n * (n - 1) // 2 - 1
        assert all(layer_sizes[e] == e + 1 for e in range(4, n))
        assert set(canonical_base_bottom(n)[:2]) == {"N"}
        reports.append({
            "n": n,
            "q_at_this_base_order": n - 3,
            "vertices": len(chain),
            "roots": len(roots),
            "area_bottom": 2,
            "area_top": n * n - 6,
            "top_signature": [2 * n - 4, 1, 1],
            "all_NN": True,
            "low_E_suffix_size": 4,
            "low_E_suffix_first_block": 2 * n - 4,
            "E_layer_sizes": {str(e): layer_sizes[e] for e in range(n, 1, -1)},
        })
    return reports


def verify_companion_parameters(max_n: int = 30) -> list[dict]:
    assert max_n >= 6
    reports = []
    for n in range(6, max_n + 1):
        present = [1, 2, 3]
        if n >= 8:
            present.append(4)
        if n >= 9:
            present.append(5)
            present.extend(range(6, n - 2))
        for q in present:
            m, length, r = companion_parameters(q, n)
            top = companion_top(q, n)
            assert research.area(top) == m + length - 1
            assert length == n * n + 1 - 2 * r - 2 * m
            stable = research.stable_zone_strings(n, r)
            assert stable[m, length] >= 1
            reports.append({
                "n": n,
                "q": q,
                "partition": [2] + [1] * (r - 2),
                "m": m,
                "L": length,
                "r": r,
                "stable_formula_multiplicity": stable[m, length],
                "specified_partition_realized": True,
            })
        if n >= 9:
            assert present == list(range(1, n - 2))
        reports.append({
            "n": n,
            "sequence_members_present": present,
            "missing_principal_companion_q": sorted(set(range(1, n - 2)) - set(present)),
            "complete_principal_companion_sequence": n >= 9 or n == 6,
        })
    return reports


def verify_extension_formulas(max_n: int = 30) -> list[dict]:
    assert max_n >= 7
    reports = []
    for q in range(3, max_n - 2):
        for n in range(q + 4, max_n + 1):
            extension = companion_extension(q, n)
            roots = companion_roots(q, n)
            a, d = n + q - 1, n - q - 2
            assert five_chains._added_roots(extension) == roots
            assert set(roots) == set(two_e_intervals.roots(n, n + q - 1, 1, n - q - 2))
            interval = five_chains.interval_from_roots("NE" + companion_top(q, n - 1), roots)
            assert interval == extension
            counts = [0, 0, 0]
            assert root_count_word(a, d, *counts) == interval[0]
            for root, word in zip(roots, interval[1:]):
                counts[root[0]] += 1
                assert root_count_word(a, d, *counts) == word
            for lower, upper in zip(extension, extension[1:]):
                assert upper in research.local_covers(lower)
            areas = [research.area(word) for word in extension]
            assert areas == list(range(areas[0], areas[0] + len(extension)))
            assert extension[0] == "NE" + companion_top(q, n - 1)
            assert all(word.startswith("NN") for word in extension[1:])
            reports.append({
                "q": q,
                "n": n,
                "rule": "delayed_210" if q == 3 else "210" if q == 4 else "102",
                "vertices": len(extension),
                "saturated": True,
                "root_coordinate_certificate": True,
                "root_count_states_checked": len(interval),
                "NN_after_lower_endpoint": True,
            })
    return reports


def verify_root_order_equivalence(max_n: int = 10) -> list[dict]:
    assert max_n >= 7
    reports = []
    for q in range(3, max_n - 2):
        for n in range(q + 4, max_n + 1):
            interval = five_chains.interval_from_roots(
                "NE" + companion_top(q, n - 1), companion_roots(q, n)
            )
            assert interval == companion_extension(q, n)
            reports.append({"q": q, "n": n, "matches_closed_form": True})
    return reports


def verify_k3_one_word_replacement(max_n: int = 30) -> list[dict]:
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        old = fourteen_chains.k3_extension(n)
        new = companion_extension(3, n)
        old_only = five_chains._word2(2, n + 1, n - 5)
        new_only = five_chains._word2(3, n - 1, n - 4)
        assert set(old) - set(new) == {old_only}
        assert set(new) - set(old) == {new_only}
        reports.append({
            "n": n,
            "removed": old_only,
            "added": new_only,
            "one_word_replacement": True,
        })
    return reports


def _reconstruct_base(base: list[str], previous: list[list[str]]) -> dict:
    """Reproduce an exceptional base by forward-lexicographic backward path DP."""
    n = len(base[0]) // 2
    legal = set(research.enumerate_paths(n))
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

    reconstructed = visit(base[-1], len(base) - 1)
    assert reconstructed is not None and list(reconstructed) == base
    assert len(base) == len(set(base)) and set(base) <= available
    for lower, upper in zip(base, base[1:]):
        assert upper in research.local_covers(lower, legal)
    assert [research.area(word) for word in base] == list(range(2, len(base) + 2))
    return {
        "method": "exact backward path-graph dynamic programming, forward-lexicographic predecessors",
        "order": n,
        "top": base[-1],
        "vertices": len(base),
        "previous_chain_count": len(previous),
        "available_paths": len(available),
        "memoized_states": visit.cache_info().currsize,
        "matches_hard_coded_base": True,
        "old_decomposition_paths_read": False,
        "target_file_read": False,
    }


def reconstruct_exceptional_bases() -> dict:
    k4 = _reconstruct_base(K4_BASE_CHAIN, modified_fourteen_chains(8))
    k5 = _reconstruct_base(K5_BASE_CHAIN, modified_fourteen_chains(9) + [k4_chain(9)])
    return {
        "K4_at_order_8": k4,
        "K5_after_K4_at_order_9": k5,
        "allocation_note": (
            "K4 has no fixed-fourteen order-seven base under the tested predecessor orders, so it is "
            "introduced at order eight. K5 is reconstructed only after the modified fourteen and K4. "
            "These are independent path reconstructions, not target-guided decompositions."
        ),
    }


def verify_introduction_scheme(max_n: int = 30) -> list[dict]:
    """Finite exceptional introductions plus the arbitrary-order suffix bound."""
    assert max_n >= 10
    reports = []
    for n in (8, 9):
        chains = sequence_chains(n)
        sets = [set(chain) for chain in chains]
        assert all(not sets[i] & sets[j] for i, j in itertools.combinations(range(len(sets)), 2))
        reports.append({
            "n": n,
            "chains_after_introduction": len(chains),
            "full_base_intersections_checked": len(chains) * (len(chains) - 1) // 2,
            "pairwise_disjoint": True,
            "finite_exception": True,
        })
    for n in range(10, max_n + 1):
        previous = sequence_chains(n)[:-1]
        new_base = canonical_base(n)
        assert sequence_chains(n)[-1] == new_base
        assert all(word.startswith("NN") for word in new_base)
        for chain in previous:
            for word in chain:
                if word.startswith("NE"):
                    continue
                assert word.startswith("NN") and word.count("E") in (0, 1, 2, 3)
                if word.count("E") in (2, 3):
                    assert len(word.split("E")[0]) <= 2 * n - 5
        assert all(word.count("E") >= 2 for word in new_base)
        for word in new_base:
            if word.count("E") <= 3:
                assert len(word.split("E")[0]) == 2 * n - 4
        assert all(not set(new_base) & set(chain) for chain in previous)
        reports.append({
            "n": n,
            "introduced_q": n - 3,
            "new_base_all_NN": True,
            "previous_NE_parts_separated_by_prefix": True,
            "previous_NN_tails_have_zero_to_three_E": True,
            "zero_or_one_E_words_separated_by_E_count": True,
            "previous_two_or_three_E_first_block_at_most": 2 * n - 5,
            "new_low_E_first_block": 2 * n - 4,
            "pairwise_disjoint": True,
            "finite_exception": False,
        })
    return reports


def sequence_case(n: int, enumerate_legal: bool = True) -> dict:
    assert n >= 6
    parameters = expected_parameters(n)
    chains = sequence_chains(n)
    assert len(chains) == len(parameters)
    reports = [
        five_chains._chain_report(name, chain, m, r)
        for chain, (name, m, length, r) in zip(chains, parameters)
    ]
    assert all(report["L"] == length for report, (_, _, length, _) in zip(reports, parameters))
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
    if n >= 9:
        assert len(chains) == n + 8
    if legal is not None:
        assert combined < len(legal)
    return {
        "n": n,
        "chains": reports,
        "pairwise_intersections": intersections,
        "pairwise_disjoint": True,
        "combined_vertices": combined,
        "total_paths": len(legal) if legal is not None else None,
        "complete_principal_companion_sequence": n >= 9 or n == 6,
        "complete_decomposition": False,
        "complete_stable_zone": False,
    }


def verify_closed_disjointness(max_n: int = 30) -> list[dict]:
    assert max_n >= 10
    reports = []
    for n in range(10, max_n + 1):
        case = sequence_case(n, enumerate_legal=False)
        reports.append({
            "n": n,
            "chains": len(case["chains"]),
            "pairwise_intersections": len(case["pairwise_intersections"]),
            "combined_vertices": case["combined_vertices"],
            "pairwise_disjoint": True,
            "complete_principal_companion_sequence": True,
        })
    return reports


def build_analysis(max_n: int = 9, formula_max_n: int = 30, closed_max_n: int = 30) -> dict:
    assert max_n >= 9 and formula_max_n >= max_n and closed_max_n >= 10
    return {
        "metadata": {
            "general_recurrence_reads_target_coefficients": False,
            "solver_used": False,
            "discovery_provenance": (
                "Endpoint parameters use the recorded stable partition formula. K4/K5 bases are "
                "independently reconstructed in the available path graph. All higher canonical bases "
                "and all recurrences use fixed root and word formulas without target data."
            ),
            "general_results": [
                "The canonical base has bottom NNENEE(NE)^(n-3), an explicit column-descending root order, length n^2-7, and top [2n-4,1,1]_2.",
                "Delayed K3 differs from universal 210 by removing [2,n+1,n-5]_2 and adding [3,n-1,n-4]_2.",
                "K4 uses 210 and every q>=5 uses 102; all selected current-order tails are pairwise disjoint from the established tails.",
                "For every n>=9, n+8 explicit saturated chains are pairwise disjoint and cover n^3+7*n^2-20*n+6 vertices.",
                "Every principal companion q=1,...,n-3 is present for n>=9, realizing lambda=(2,1^(r-2)).",
            ],
            "evidence_boundary": (
                "This is not a complete stable zone or path decomposition. Additional partitions with "
                "largest part two may contribute further strings not realized here. The stable formula "
                "remains conjectural and no natural area partner is claimed."
            ),
        },
        "exceptional_base_reconstruction": reconstruct_exceptional_bases(),
        "canonical_base_regression": verify_canonical_bases(formula_max_n),
        "companion_parameter_regression": verify_companion_parameters(formula_max_n),
        "extension_formula_regression": verify_extension_formulas(formula_max_n),
        "root_order_equivalence_regression": verify_root_order_equivalence(max(10, max_n)),
        "K3_one_word_replacement_regression": verify_k3_one_word_replacement(formula_max_n),
        "introduction_scheme_regression": verify_introduction_scheme(max(formula_max_n, closed_max_n)),
        "closed_disjointness_regression": verify_closed_disjointness(closed_max_n),
        "cases": [sequence_case(n) for n in range(6, max_n + 1)],
    }


def verify_witness(path: Path) -> dict:
    raw = json.loads(path.read_text())
    assert raw["metadata"]["general_recurrence_reads_target_coefficients"] is False
    assert raw["metadata"]["solver_used"] is False
    cases_checked = chains_checked = intersections_checked = 0
    for case in raw["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        chains = []
        expected = {item[0]: item[1:] for item in expected_parameters(n)}
        assert len(case["chains"]) == len(expected)
        for report in case["chains"]:
            chain = report["paths"]
            assert report["name"] in expected
            m, length, r = expected[report["name"]]
            assert (report["m"], report["L"], report["r"]) == (m, length, r)
            assert len(chain) == len(set(chain)) == length
            assert set(chain) <= legal
            assert chain[0] == report["bottom"] and chain[-1] == report["top"]
            for lower, upper in zip(chain, chain[1:]):
                assert upper in research.local_covers(lower, legal)
            assert [research.area(word) for word in chain] == list(range(m, m + length))
            assert n * n + 1 - 2 * m - length == 2 * r
            chains.append(set(chain))
            chains_checked += 1
        for i, j in itertools.combinations(range(len(chains)), 2):
            assert not chains[i] & chains[j]
            intersections_checked += 1
        assert sum(map(len, chains)) == case["combined_vertices"] == expected_coverage(n)
        assert case["pairwise_disjoint"] and not case["complete_decomposition"]
        assert case["complete_principal_companion_sequence"] == (n >= 9 or n == 6)
        cases_checked += 1
    canonical_checked = 0
    for row in raw["canonical_base_regression"]:
        n = row["n"]
        chain = canonical_base(n)
        assert len(chain) == row["vertices"] == n * n - 7
        assert chain[-1] == companion_top(n - 3, n)
        assert chain[-4:] == canonical_low_e_suffix(n)
        canonical_checked += 1
    return {
        "cases_checked": cases_checked,
        "chains_checked": chains_checked,
        "pairwise_intersections_checked": intersections_checked,
        "canonical_bases_checked": canonical_checked,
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
    if args.output.exists() and not args.force:
        parser.error(f"refusing to overwrite existing file without --force: {args.output}")
    result = build_analysis(args.max_n, args.formula_max_n, args.closed_max_n)
    args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({
        "output": str(args.output),
        "orders": [case["n"] for case in result["cases"]],
        "chains_per_order": [len(case["chains"]) for case in result["cases"]],
        "covered": [case["combined_vertices"] for case in result["cases"]],
        "closed_orders_checked": len(result["closed_disjointness_regression"]),
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
