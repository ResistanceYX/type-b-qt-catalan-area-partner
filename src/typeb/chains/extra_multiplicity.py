#!/usr/bin/env python3
"""A jointly allocated U2 chain and a reallocated companion family.

The general root-count coordinate is valid for every b.  K3 is reallocated at
orders seven and eight and uses one explicit row order from order nine onward.
U2 starts from an independently reconstructed order-six base, has top
[n-2,5,n-5]_2 and parameters (2,(n-1)^2,n-2), and uses explicit piecewise row
orders.  K4 and K5 use new finite bases and retain their old 210/102 extensions;
all q>=6 canonical chains are unchanged.

There are 15 chains at orders six and seven, 16 at order eight, and n+9 at every
order n>=9.  Their coverage is respectively 15*n^2-28*n+7, 16*n^2-30*n+14 at
n=8, and n^3+8*n^2-22*n+7.  U2 realizes lambda=(2,2,1^(r-4)); only at n=6 is
this just (2,2).  The general result is the root-coordinate/N-block proof in
the documentation.  Finite regressions, including those through order thirty,
are not substitutes for that proof.  No target coefficients or solvers are
used.  This is not a complete stable zone, path decomposition, or natural
area partner.
"""

from __future__ import annotations

import argparse
import collections
import functools
import itertools
import json
from pathlib import Path

from typeb.chains import companion_sequence as companion
from typeb.chains import five_chains
from typeb.chains import fourteen_chains
from typeb.core import research
from typeb.core import stable_zone
from typeb.chains import two_e_intervals


K4_REALLOCATED_BASE_CHAIN = ['NENNEENENENENENN', 'NENNEENENENENNEN', 'NENNEENENENENNNE', 'NENNEENENENENNNN', 'NENNEENENENNENNN', 'NENNEENENENNNENN', 'NENNEENENENNNNEN', 'NENNEENENENNNNNE', 'NENNEENENENNNNNN', 'NENNEENENNENNNNN', 'NENNEENENNNENNNN', 'NENNEENENNNNENNN', 'NENNEENENNNNNENN', 'NENNEENENNNNNNEN', 'NENNEENENNNNNNNE', 'NENNEENNENNNNNNE', 'NENNEENNNENNNNNE', 'NENNEENNNNENNNNE', 'NENNEENNNNNENNNE', 'NENNEENNNNNNENNE', 'NENNEENNNNNNNENE', 'NENNENENNNNNNENE', 'NENNENNENNNNNENE', 'NENNENNNENNNNENE', 'NENNENNNNENNNENE', 'NENNENNNNNENNENE', 'NENNENNNNNENNENN', 'NENNENNNNNENNNEN', 'NENNENNNNNENNNNE', 'NENNENNNNNNENNNE', 'NENNNENNNNNENNNE', 'NENNNNENNNNENNNE', 'NENNNNENNNNNENNE', 'NENNNNENNNNNENNN', 'NENNNNNENNNNENNN', 'NENNNNNNENNNENNN', 'NENNNNNNNENNENNN', 'NNENNNNNNENNENNN', 'NNENNNNNNENNNENN', 'NNENNNNNNENNNNEN', 'NNENNNNNNENNNNNE', 'NNENNNNNNNENNNNE', 'NNENNNNNNNNENNNE', 'NNENNNNNNNNENNNN', 'NNENNNNNNNNNENNN', 'NNENNNNNNNNNNENN', 'NNNENNNNNNNNNENN', 'NNNNENNNNNNNNENN', 'NNNNNENNNNNNNENN', 'NNNNNNENNNNNNENN', 'NNNNNNNENNNNNENN', 'NNNNNNNNENNNNENN', 'NNNNNNNNNENNNENN', 'NNNNNNNNNNENNENN', 'NNNNNNNNNNNENENN']
K5_REALLOCATED_BASE_CHAIN = ['NENENENENNEENENENN', 'NENENENENNEENENNEN', 'NENENENENNEENENNNE', 'NENENENENNEENENNNN', 'NENENENENNEENNENNN', 'NENENENENNEENNNENN', 'NENENENENNENENNENN', 'NENENENENNENENNNEN', 'NENENENENNENENNNNE', 'NENENENENNNEENNNNE', 'NENENENENNNENENNNE', 'NENENENENNNENNENNE', 'NENENENENNNENNNENE', 'NENENENENNNENNNNEE', 'NENENENENNNENNNNEN', 'NENENENENNNNENNNEN', 'NENENENENNNNNENNEN', 'NENENENNENNNNENNEN', 'NENENENNENNNNENNNE', 'NENENENNNENNNENNNE', 'NENENENNNENNNENNNN', 'NENENNENNENNNENNNN', 'NENENNENNENNNNENNN', 'NENENNENNENNNNNENN', 'NENENNENNENNNNNNEN', 'NENENNENNENNNNNNNE', 'NENENNENNNENNNNNNE', 'NENENNNENNENNNNNNE', 'NENENNNENNNENNNNNE', 'NENENNNENNNENNNNNN', 'NENENNNENNNNENNNNN', 'NENENNNNENNNENNNNN', 'NENNENNNENNNENNNNN', 'NENNENNNENNNNENNNN', 'NENNENNNENNNNNENNN', 'NENNENNNENNNNNNENN', 'NENNENNNENNNNNNNEN', 'NENNENNNENNNNNNNNE', 'NENNENNNNENNNNNNNE', 'NENNNENNNENNNNNNNE', 'NENNNENNNNENNNNNNE', 'NENNNENNNNNENNNNNE', 'NENNNENNNNNNENNNNE', 'NENNNNENNNNNENNNNE', 'NENNNNENNNNNNENNNE', 'NENNNNNENNNNNENNNE', 'NENNNNNNENNNNENNNE', 'NENNNNNNNENNNENNNE', 'NENNNNNNNNENNENNNE', 'NENNNNNNNNENNNENNE', 'NENNNNNNNNENNNNENE', 'NENNNNNNNNENNNNNEE', 'NENNNNNNNNENNNNNEN', 'NENNNNNNNNENNNNNNE', 'NENNNNNNNNNENNNNNE', 'NENNNNNNNNNNENNNNE', 'NENNNNNNNNNNNENNNE', 'NENNNNNNNNNNNNENNE', 'NENNNNNNNNNNNNNENE', 'NNENNNNNNNNNNNNENE', 'NNENNNNNNNNNNNNENN', 'NNNENNNNNNNNNNNENN', 'NNNNENNNNNNNNNNENN', 'NNNNNENNNNNNNNNENN', 'NNNNNNENNNNNNNNENN', 'NNNNNNNENNNNNNNENN', 'NNNNNNNNENNNNNNENN', 'NNNNNNNNNENNNNNENN', 'NNNNNNNNNNENNNNENN', 'NNNNNNNNNNNENNNENN', 'NNNNNNNNNNNNENNENN', 'NNNNNNNNNNNNNENENN']
U2_BASE_CHAIN = ['NNEENENNEENE', 'NNENEENNEENE', 'NNNEEENNEENE', 'NNNEENENEENE', 'NNNENEENEENE', 'NNNENENEEENE', 'NNNENNEEEENE', 'NNNENNEEENEE', 'NNNENNEENEEE', 'NNNENNENEEEE', 'NNNENNNEEEEE', 'NNNENNNEEEEN', 'NNNENNNEEENE', 'NNNENNNEENEE', 'NNNENNNENEEE', 'NNNENNNENEEN', 'NNNENNNENENE', 'NNNENNNENNEE', 'NNNENNNNENEE', 'NNNENNNNNEEE', 'NNNENNNNNEEN', 'NNNENNNNNENE', 'NNNENNNNNNEE', 'NNNNENNNNNEE', 'NNNNENNNNNEN']


def u2_top(n: int) -> str:
    assert n >= 6
    return five_chains._word2(n - 2, 5, n - 5)


def u2_parameters(n: int) -> tuple[int, int, int]:
    assert n >= 6
    return 2, (n - 1) ** 2, n - 2


def root_count_word(a: int, b: int, d: int, x: int, y: int, z: int) -> str:
    """Word after x,y,z roots in rows 0,1,2, for arbitrary b.

    The lower endpoint is [1,a-1,b,d-1]_3.  Valid coordinates are
    0<=x<a, 0<=y<=b and 0<=z<=d.  No selected row order is assumed.
    """
    assert a >= 2 and b >= 0 and d >= 1
    assert 0 <= x < a and 0 <= y <= b and 0 <= z <= d
    if z < d:
        return five_chains._word3(
            1 + x, a - 1 - x + y, b - y + z, d - 1 - z
        )
    return five_chains._word2(1 + x, a - 1 - x + y, b - y + d)


def roots_for_row_sequence(
    n: int, a: int, b: int, d: int, sequence: tuple[int, ...]
) -> list[tuple[int, int]]:
    chains = two_e_intervals.root_chains(n, a, b, d)
    counts = [0, 0, 0]
    answer = []
    for row in sequence:
        assert row in (0, 1, 2) and counts[row] < len(chains[row])
        answer.append(chains[row][counts[row]])
        counts[row] += 1
    assert counts == list(map(len, chains))
    return answer


def extension_from_row_sequence(
    a: int, b: int, d: int, sequence: tuple[int, ...]
) -> list[str]:
    counts = [0, 0, 0]
    answer = [root_count_word(a, b, d, *counts)]
    for row in sequence:
        counts[row] += 1
        answer.append(root_count_word(a, b, d, *counts))
    return answer


def row_pattern(sequence: tuple[int, ...]) -> str:
    return "".join(map(str, sequence))


def k3_row_sequence(n: int) -> tuple[int, ...]:
    assert n >= 7
    if n == 7:
        return (0, 2, 1) + (0,) * 4 + (2,) + (0,) * 3
    if n == 8:
        return (0, 2, 1, 2) + (0,) * 5 + (2,) + (0,) * 3
    return (
        (0, 2, 0, 1) + (2,) * (n - 7) + (0,) * (n - 4)
        + (2,) + (0,) * 3
    )


def u2_row_sequence(n: int) -> tuple[int, ...]:
    assert n >= 7
    shift = max(0, n - 8)
    a, d = n - 2, n - 5
    return (
        (0, 0) + (1,) * 4 + (0,) * shift + (2,) * d + (1,)
        + (0,) * (a - 3 - shift)
    )


def k3_closed_extension(n: int) -> list[str]:
    """Piecewise finite cases and the general N-block form for n>=9."""
    assert n >= 7
    a, b, d = n + 2, 1, n - 5
    if n <= 8:
        return extension_from_row_sequence(a, b, d, k3_row_sequence(n))
    w2, w3 = five_chains._word2, five_chains._word3
    return (
        [root_count_word(a, b, d, 0, 0, 0)]
        + [w3(2, n, 1, n - 6), w3(2, n, 2, n - 7),
           w3(3, n - 1, 2, n - 7), w3(3, n, 1, n - 7)]
        + [w3(3, n, z, n - 6 - z) for z in range(2, n - 5)]
        + [w3(x + 1, n + 2 - x, n - 6, 0) for x in range(3, n - 1)]
        + [w2(n - 1, 4, n - 5)]
        + [w2(x + 1, n + 2 - x, n - 5) for x in range(n - 1, n + 2)]
    )


def u2_closed_extension(n: int) -> list[str]:
    """Piecewise finite cases and the general N-block form for n>=9."""
    assert n >= 7
    a, b, d = n - 2, 5, n - 5
    if n <= 8:
        return extension_from_row_sequence(a, b, d, u2_row_sequence(n))
    w2, w3 = five_chains._word2, five_chains._word3
    return (
        [root_count_word(a, b, d, 0, 0, 0)]
        + [w3(x + 1, n - 3 - x, 5, n - 6) for x in (1, 2)]
        + [w3(3, n - 5 + y, 5 - y, n - 6) for y in range(1, 5)]
        + [w3(x + 1, n + 1 - x, 1, n - 6) for x in range(3, n - 5)]
        + [w3(n - 5, 7, 1 + z, n - 6 - z) for z in range(1, n - 5)]
        + [w2(n - 5, 7, n - 4), w2(n - 5, 8, n - 5)]
        + [w2(x + 1, n + 2 - x, n - 5) for x in range(n - 5, n - 2)]
    )


def _grow(base: list[str], first_order: int, extension, n: int) -> list[str]:
    chain = list(base)
    for order in range(first_order + 1, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + extension(order)
    return chain


def reallocated_k3_chain(n: int) -> list[str]:
    assert n >= 6
    return _grow(fourteen_chains.K3_BASE_CHAIN, 6, k3_closed_extension, n)


def reallocated_k4_chain(n: int) -> list[str]:
    assert n >= 8
    return _grow(
        K4_REALLOCATED_BASE_CHAIN, 8,
        lambda order: companion.companion_extension(4, order), n,
    )


def reallocated_k5_chain(n: int) -> list[str]:
    assert n >= 9
    return _grow(
        K5_REALLOCATED_BASE_CHAIN, 9,
        lambda order: companion.companion_extension(5, order), n,
    )


def u2_chain(n: int) -> list[str]:
    assert n >= 6
    return _grow(U2_BASE_CHAIN, 6, u2_closed_extension, n)


def reallocated_fourteen_chains(n: int) -> list[list[str]]:
    assert n >= 6
    names = [item[0] for item in companion.expected_parameters(n)[:14]]
    return [
        reallocated_k3_chain(n) if name == "K3_delayed" else chain
        for name, chain in zip(names, companion.modified_fourteen_chains(n))
    ]


def extended_chains(n: int) -> list[list[str]]:
    assert n >= 6
    chains = reallocated_fourteen_chains(n)
    if n >= 8:
        chains.append(reallocated_k4_chain(n))
    if n >= 9:
        chains.append(reallocated_k5_chain(n))
        chains.extend(
            companion.canonical_companion_chain(q, n) for q in range(6, n - 2)
        )
    chains.append(u2_chain(n))
    return chains


def expected_parameters(n: int) -> list[tuple[str, int, int, int]]:
    assert n >= 6
    renamed = {
        "K3_delayed": "K3_reallocated",
        "K4": "K4_reallocated",
        "K5": "K5_reallocated",
    }
    result = [
        (renamed.get(name, name), m, length, r)
        for name, m, length, r in companion.expected_parameters(n)
    ]
    result.append(("U2",) + u2_parameters(n))
    return result


def expected_coverage(n: int) -> int:
    assert n >= 6
    if n <= 7:
        return 15 * n * n - 28 * n + 7
    if n == 8:
        return 16 * n * n - 30 * n + 14
    return n ** 3 + 8 * n * n - 22 * n + 7


def verify_root_count_coordinates(max_n: int = 8) -> list[dict]:
    """Check every coordinate ideal, not merely the selected row sequences."""
    assert max_n >= 3
    reports = []
    for n in range(3, max_n + 1):
        states = 0
        signatures = 0
        for order, a, b, d in two_e_intervals.admissible_signatures(max_n):
            if order != n:
                continue
            lower, upper = two_e_intervals.lower_upper(n, a, b, d)
            low_cells = research.path_cells(lower)
            rows = two_e_intervals.root_chains(n, a, b, d)
            for x in range(a):
                for y in range(b + 1):
                    for z in range(d + 1):
                        word = root_count_word(a, b, d, x, y, z)
                        expected = low_cells | set(rows[0][:x]) | set(rows[1][:y]) | set(rows[2][:z])
                        assert research.path_cells(word) == expected
                        states += 1
            assert root_count_word(a, b, d, 0, 0, 0) == lower
            assert root_count_word(a, b, d, a - 1, b, d) == upper
            signatures += 1
        reports.append({"n": n, "signatures": signatures, "coordinate_states": states})
    return reports


def verify_selected_extensions(max_n: int = 30) -> list[dict]:
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        for name, a, b, d, sequence, closed, top in (
            ("K3_reallocated", n + 2, 1, n - 5, k3_row_sequence(n),
             k3_closed_extension(n), companion.companion_top(3, n)),
            ("U2", n - 2, 5, n - 5, u2_row_sequence(n),
             u2_closed_extension(n), u2_top(n)),
        ):
            roots = roots_for_row_sequence(n, a, b, d, sequence)
            coordinate_words = extension_from_row_sequence(a, b, d, sequence)
            lower = "NE" + (companion.companion_top(3, n - 1) if name.startswith("K3") else u2_top(n - 1))
            interval = five_chains.interval_from_roots(lower, roots)
            assert coordinate_words == closed == interval
            assert len(closed) == len(set(closed)) == 2 * n - 2
            assert closed[0] == lower and closed[-1] == top
            assert five_chains._added_roots(closed) == roots
            assert all(word.startswith("NN") for word in closed[1:])
            for low, high in zip(closed, closed[1:]):
                assert high in research.local_covers(low)
            areas = [research.area(word) for word in closed]
            assert areas == list(range(areas[0], areas[0] + len(areas)))
            reports.append({
                "n": n, "family": name, "row_pattern": row_pattern(sequence),
                "vertices": len(closed), "coordinate_and_root_algorithms_match": True,
                "closed_form_matches": True, "saturated": True,
            })
    return reports


def _reconstruct_base(
    base: list[str], previous: list[list[str]], m: int, reverse: bool
) -> dict:
    """Exact backward path-graph DP in the final available-path graph."""
    n = len(base[0]) // 2
    legal = set(research.enumerate_paths(n))
    occupied = set().union(*(set(chain) for chain in previous))
    available = legal - occupied
    assert set(base) <= available
    predecessors = {word: [] for word in available}
    for word in sorted(available):
        for upper in research.local_covers(word, legal):
            if upper in available:
                predecessors[upper].append(word)
    for lower_list in predecessors.values():
        lower_list.sort(reverse=reverse)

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
    assert len(base) == len(set(base))
    for lower, upper in zip(base, base[1:]):
        assert upper in research.local_covers(lower, legal)
    assert [research.area(word) for word in base] == list(range(m, m + len(base)))
    return {
        "method": "exact backward path-graph dynamic programming in final occupied complement",
        "predecessor_order": "reverse lexicographic" if reverse else "forward lexicographic",
        "order": n, "top": base[-1], "vertices": len(base),
        "previous_chain_count": len(previous), "available_paths": len(available),
        "memoized_states": visit.cache_info().currsize,
        "matches_hard_coded_base": True,
        "old_decomposition_paths_read": False, "target_file_read": False,
    }


def reconstruct_bases() -> dict:
    u2_previous = companion.modified_fourteen_chains(6)
    k4_previous = reallocated_fourteen_chains(8) + [u2_chain(8)]
    k5_previous = (
        reallocated_fourteen_chains(9) + [reallocated_k4_chain(9)]
        + [companion.canonical_companion_chain(6, 9)] + [u2_chain(9)]
    )
    return {
        "U2_at_order_6": _reconstruct_base(U2_BASE_CHAIN, u2_previous, 2, True),
        "K4_at_order_8": _reconstruct_base(K4_REALLOCATED_BASE_CHAIN, k4_previous, 2, False),
        "K5_after_final_other_seventeen_at_order_9": _reconstruct_base(
            K5_REALLOCATED_BASE_CHAIN, k5_previous, 2, False
        ),
        "allocation_note": (
            "U2 is allocated after the fourteen order-six chains. K4 is reconstructed after "
            "the reallocated fourteen and U2 at order eight. K5 is reconstructed after all "
            "other seventeen final chains at order nine. The K4/K5 prototypes were found in "
            "intermediate allocations and then independently reconstructed in these final "
            "occupied complements; the reported counts are from the final reconstruction."
        ),
    }


def verify_u2_parameters(max_n: int = 30) -> list[dict]:
    assert max_n >= 6
    reports = []
    for n in range(6, max_n + 1):
        m, length, r = u2_parameters(n)
        assert research.area(u2_top(n)) == m + length - 1
        assert length == n * n + 1 - 2 * r - 2 * m
        stable = research.stable_zone_strings(n, r)
        assert stable[m, length] >= 2
        partition = [2, 2] + [1] * (r - 4)
        assert sum(partition) == r and partition[0] == m
        same_parameters = [
            name for name, mm, ll, rr in expected_parameters(n)
            if (mm, ll, rr) == (m, length, r)
        ]
        assert same_parameters == ["modified_stable_missing", "U2"]
        reports.append({
            "n": n, "m": m, "L": length, "r": r, "partition": partition,
            "stable_formula_multiplicity": stable[m, length],
            "specified_second_partition_realized": True,
            "joint_chains_with_same_parameters": same_parameters,
            "all_largest_part_two_multiplicities_completed": False,
        })
    return reports


def order_six_stable_status() -> dict:
    expected = stable_zone.expected_stable_strings(6)
    realized = collections.Counter(
        (m, length) for _, m, length, r in expected_parameters(6) if r <= 4
    )
    assert expected - realized == collections.Counter({(3, 23): 1, (3, 25): 1, (4, 21): 1})
    # Six of the fifteen chains are non-stable at order six (r>4).
    assert sum(realized.values()) == 9 and sum(expected.values()) == 12
    assert realized <= expected and sum((expected & realized).values()) == 9
    return {
        "expected_stable_strings": sum(expected.values()),
        "stable_strings_realized": sum((expected & realized).values()),
        "remaining_multiset": [
            {"m": m, "L": length, "multiplicity": multiplicity}
            for (m, length), multiplicity in sorted((expected - realized).items())
        ],
        "U2_partition_at_order_6": [2, 2],
        "complete_stable_zone": False,
    }


def verify_introduction_scheme(max_n: int = 30) -> list[dict]:
    """Finite introductions plus the arbitrary-order canonical-base bound."""
    assert max_n >= 10
    reports = []
    for n in range(10, max_n + 1):
        chains = extended_chains(n)
        # The last chain is U2; the new canonical base immediately precedes it.
        new_base = companion.canonical_base(n)
        assert chains[-2] == new_base
        previous = chains[:-2] + chains[-1:]  # include U2, exclude only the new base
        for chain in previous:
            for word in chain:
                if word.startswith("NE"):
                    continue
                assert word.startswith("NN") and word.count("E") in (0, 1, 2, 3)
                if word.count("E") in (2, 3):
                    assert len(word.split("E")[0]) <= 2 * n - 5
        assert all(word.startswith("NN") and word.count("E") >= 2 for word in new_base)
        for word in new_base:
            if word.count("E") <= 3:
                assert len(word.split("E")[0]) == 2 * n - 4
        assert all(not set(new_base) & set(chain) for chain in previous)
        reports.append({
            "n": n, "introduced_q": n - 3,
            "previous_NE_parts_separated_by_prefix": True,
            "previous_NN_tails_have_zero_to_three_E": True,
            "previous_two_or_three_E_first_block_at_most": 2 * n - 5,
            "new_low_E_first_block": 2 * n - 4,
            "pairwise_disjoint_from_previous": True,
        })
    return reports


def extended_case(n: int, enumerate_legal: bool = True) -> dict:
    assert n >= 6
    parameters = expected_parameters(n)
    chains = extended_chains(n)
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
        assert len(chains) == n + 9
    if legal is not None:
        assert combined < len(legal)
    return {
        "n": n, "chains": reports, "pairwise_intersections": intersections,
        "pairwise_disjoint": True, "combined_vertices": combined,
        "total_paths": len(legal) if legal is not None else None,
        "complete_principal_companion_sequence": n >= 9 or n == 6,
        "additional_U2_partition_realized": True,
        "complete_decomposition": False, "complete_stable_zone": False,
    }


def verify_closed_disjointness(max_n: int = 30) -> list[dict]:
    """Regression only; arbitrary-order disjointness is proved by N-block forms."""
    assert max_n >= 10
    reports = []
    for n in range(10, max_n + 1):
        case = extended_case(n, enumerate_legal=False)
        reports.append({
            "n": n, "chains": len(case["chains"]),
            "pairwise_intersections": len(case["pairwise_intersections"]),
            "combined_vertices": case["combined_vertices"], "pairwise_disjoint": True,
            "finite_regression_not_general_proof": True,
        })
    return reports


def _all_first_01_sequences(a: int, b: int, d: int):
    total = a - 2 + b + d
    for ones_tuple in itertools.combinations(range(1, total + 1), b):
        ones = set(ones_tuple)
        rest = [position for position in range(1, total + 1) if position not in ones]
        for twos_tuple in itertools.combinations(rest, d):
            twos = set(twos_tuple)
            yield (0,) + tuple(
                1 if position in ones else 2 if position in twos else 0
                for position in range(1, total + 1)
            )


def exhaust_fixed_u2_orders(max_n: int = 9) -> list[dict]:
    """Reproduce the fixed-round-24 obstruction; not a nonexistence claim."""
    assert 7 <= max_n <= 9
    reports = []
    for n in range(7, max_n + 1):
        occupied = set().union(*map(set, companion.sequence_chains(n)))
        a, b, d = n - 2, 5, n - 5
        checked = feasible = 0
        best = len(occupied) + 1
        best_pattern = None
        best_words = None
        for sequence in _all_first_01_sequences(a, b, d):
            words = extension_from_row_sequence(a, b, d, sequence)
            intersection = sorted(occupied.intersection(words))
            checked += 1
            feasible += not intersection
            if len(intersection) < best:
                best = len(intersection)
                best_pattern = row_pattern(sequence)
                best_words = intersection
        assert checked == two_e_intervals.linear_extension_count(n, a, b, d, first_01=True)
        assert feasible == 0 and best == (1 if n == 7 else 2)
        assert u2_top(n) in best_words
        reports.append({
            "n": n, "orders_exhausted": checked, "feasible": feasible,
            "minimum_intersection": best, "best_row_pattern": best_pattern,
            "best_intersection_words": best_words,
            "fixed_family_only_not_general_nonexistence": True,
        })
    return reports


def exhaust_order_seven_joint_allocation() -> dict:
    """Enumerate all first-01 K3/U2 pairs after the other thirteen chains."""
    n = 7
    names = [item[0] for item in companion.expected_parameters(n)[:14]]
    old = companion.modified_fourteen_chains(n)
    other = [chain for name, chain in zip(names, old) if name != "K3_delayed"]
    occupied = set().union(*map(set, other))

    def candidates(a, b, d, history):
        answer = {}
        for sequence in _all_first_01_sequences(a, b, d):
            chain = history + extension_from_row_sequence(a, b, d, sequence)
            if not occupied.intersection(chain):
                answer[sequence] = set(chain)
        return answer

    k3 = candidates(n + 2, 1, n - 5, ["NE" + w for w in fourteen_chains.K3_BASE_CHAIN[:-1]])
    u2 = candidates(n - 2, 5, n - 5, ["NE" + w for w in U2_BASE_CHAIN[:-1]])
    pairs = sum(not left & right for left in k3.values() for right in u2.values())
    assert (len(k3), len(u2), pairs) == (140, 368, 6620)
    selected_k3, selected_u2 = k3_row_sequence(7), u2_row_sequence(7)
    assert not k3[selected_k3] & u2[selected_u2]
    return {
        "K3_candidates_avoiding_other_chains": len(k3),
        "U2_candidates_avoiding_other_chains": len(u2),
        "jointly_compatible_pairs": pairs,
        "selected_K3": row_pattern(selected_k3),
        "selected_U2": row_pattern(selected_u2),
        "selected_pair_verified_disjoint": True,
    }


def build_analysis(max_n: int = 9, formula_max_n: int = 30, closed_max_n: int = 30) -> dict:
    assert max_n >= 9 and formula_max_n >= max_n and closed_max_n >= 10
    fixed_u2_obstruction = exhaust_fixed_u2_orders(9)
    order_seven_joint = exhaust_order_seven_joint_allocation()
    return {
        "metadata": {
            "general_recurrence_reads_target_coefficients": False,
            "solver_used": False,
            "discovery_provenance": (
                "U2 parameters came from the recorded conjectural stable partition formula. "
                "All accepted bases are independently reconstructed in exact path graphs. "
                "Fixed recurrences use only explicit root coordinates and N/E words. K4/K5 "
                "prototypes were found during intermediate allocations and reconstructed again "
                "under the final occupied sets before acceptance."
            ),
            "general_results": [
                "For arbitrary b, root counts (x,y,z) determine [1+x,a-1-x+y,b-y+z,d-1-z]_3 when z<d and [1+x,a-1-x+y,b-y+d]_2 when z=d.",
                "K3 is reallocated by explicit piecewise row sequences; K4/K5 retain 210/102 after new finite bases.",
                "U2 has top [n-2,5,n-5]_2, parameters (2,(n-1)^2,n-2), and realizes lambda=(2,2,1^(r-4)).",
                "For every n>=9, n+9 explicit saturated chains are pairwise disjoint and cover n^3+8*n^2-22*n+7 vertices.",
                "At order six, nine of the twelve conjectural stable strings are jointly realized.",
            ],
            "finite_search_diagnostics": {
                "fixed_round_24_family_U2_first_01": fixed_u2_obstruction,
                "minimum_intersection_explanation": (
                    "The old K3 always occupies the U2 top. At the displayed best orders for "
                    "n=8,9 it also occupies the NE lower endpoint, giving a second intersection. "
                    "An earlier intermediate note incorrectly recorded minimum one at every order; "
                    "the exhaustive recomputation above corrects it without affecting the new family."
                ),
                "order_7_joint_reallocation": order_seven_joint,
                "selected_order_9_pair": {
                    "K3": row_pattern(k3_row_sequence(9)),
                    "U2": row_pattern(u2_row_sequence(9)),
                },
                "boundary": (
                    "These exhaustive searches apply only to the stated fixed chains and row-order "
                    "models. Zero feasible orders there is not a nonexistence theorem for U2; the "
                    "accepted construction reallocates K3 and the exceptional K4/K5 bases."
                ),
            },
            "evidence_boundary": (
                "The general theorem rests on the coordinate and N-block proof, not the regression "
                "through order thirty. U2 is only the second specified largest-part-two partition; "
                "further partitions such as (2,2,2) remain. M3_q1, M3_q2_parallel and M4_q1 are "
                "not jointly added. No complete stable zone, path decomposition, stable formula "
                "proof or natural area partner is claimed."
            ),
        },
        "base_reconstruction": reconstruct_bases(),
        "root_count_coordinate_regression": verify_root_count_coordinates(8),
        "selected_extension_regression": verify_selected_extensions(formula_max_n),
        "U2_parameter_regression": verify_u2_parameters(formula_max_n),
        "order_six_stable_status": order_six_stable_status(),
        "introduction_scheme_regression": verify_introduction_scheme(max(formula_max_n, closed_max_n)),
        "closed_disjointness_regression": verify_closed_disjointness(closed_max_n),
        "cases": [extended_case(n) for n in range(6, max_n + 1)],
    }


def verify_witness(path: Path) -> dict:
    """Verify saved paths through this module's original independent entry point.

    This is intentionally distinct from ``测试/只读验证.py``: the latter uses
    only the standard library and imports no project module.  Checks here use
    explicit exceptions so ``python -O`` cannot silently disable them.
    """
    require = research.require
    raw = json.loads(path.read_text())
    require(raw["metadata"]["general_recurrence_reads_target_coefficients"] is False,
            "general recurrence must not read target coefficients")
    require(raw["metadata"]["solver_used"] is False, "solver flag must be false")
    cases_checked = chains_checked = intersections_checked = vertices_checked = 0
    for case in raw["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        expected = {item[0]: item[1:] for item in expected_parameters(n)}
        require(len(case["chains"]) == len(expected), (n, "chain count"))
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
        require(not case["complete_stable_zone"] and case["additional_U2_partition_realized"],
                (n, "stable/U2 flags"))
        cases_checked += 1
    stable = raw["order_six_stable_status"]
    require(stable["stable_strings_realized"] == 9 and stable["expected_stable_strings"] == 12,
            "order-six stable status")
    require(not stable["complete_stable_zone"], "complete stable zone must remain false")
    for row in raw["U2_parameter_regression"]:
        n = row["n"]
        require(row["partition"] == [2, 2] + [1] * (n - 6), (n, "U2 partition"))
        require(row["specified_second_partition_realized"], (n, "U2 realization"))
        require(not row["all_largest_part_two_multiplicities_completed"],
                (n, "largest-part-two overclaim"))
    return {
        "cases_checked": cases_checked,
        "chains_checked": chains_checked,
        "pairwise_intersections_checked": intersections_checked,
        "vertices_checked": vertices_checked,
        "order_six_stable_strings_realized": 9,
        "natural_area_partner_claimed": False,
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
        "base_reconstruction": {
            key: {k: value[k] for k in ("available_paths", "memoized_states", "vertices")}
            for key, value in result["base_reconstruction"].items() if isinstance(value, dict)
        },
        "stable_at_order_six": result["order_six_stable_status"],
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
