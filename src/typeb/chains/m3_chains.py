#!/usr/bin/env python3
"""Joint M3_q1/M3_q2 chains and the round-27 eighteen-chain family.

Two new chains have tops [n,0,n-2]_2 and [n,2,n-4]_2, with parameters
(3,(n-1)^2-2,n-2) and (3,(n-1)^2,n-3).  Their six-order bases, together with
five reallocated old bases, are explicit finite words.  From order seven the
new chains and the second modifications of S and M4 use fixed row orders.
K4/K5 have newly reconstructed finite bases at orders eight/nine.

There are 18 chains at orders six and seven, 19 at order eight, and n+12 at
every n>=9.  Coverage is 18*n^2-34*n+4, 19*n^2-36*n+11 at n=8, and
n^3+11*n^2-28*n+4.  All twelve conjectural order-six stable string parameters
are jointly realized, but the stable-zone formula and complete path coverage
remain unproved.

The arbitrary-order disjointness proof uses explicit N-block forms, exact
rational affine elimination at n>=10, NE/NN prefix induction, and the canonical
base first-block bound.  Finite MILP searches were discovery diagnostics only;
the fixed constructor and witness verification call no solver and read no
target coefficients.  No natural area partner or complete decomposition is
claimed.
"""

from __future__ import annotations

import argparse
import collections
import itertools
import json
from pathlib import Path

from typeb.chains import affine_disjointness as affine
from typeb.chains import companion_sequence as companion
from typeb.chains import extra_multiplicity as previous
from typeb.chains import five_chains
from typeb.chains import m4_chain
from typeb.core import research
from typeb.core import stable_zone
from typeb.chains.m3_base_chains import (
    K4_FINAL_BASE_CHAIN,
    K5_FINAL_BASE_CHAIN,
    ORDER_SIX_CHANGED_AND_NEW,
)


M4_ORDER_SEVEN_SEQUENCE = (0, 0, 0, 2, 2, 1, 0, 2, 2, 2, 0)
SPECIAL_TAILS = {
    "M3_q1", "M3_q2", "modified_stable_missing", "M4_q1",
}


def m3q1_top(n):
    assert n >= 6
    return five_chains._word2(n, 0, n - 2)


def m3q2_top(n):
    assert n >= 6
    return five_chains._word2(n, 2, n - 4)


def m3q1_parameters(n):
    assert n >= 6
    return 3, (n - 1) ** 2 - 2, n - 2


def m3q2_parameters(n):
    assert n >= 6
    return 3, (n - 1) ** 2, n - 3


def m3q1_row_sequence(n):
    assert n >= 7
    return (0,) * (n - 1) + (2,) * (n - 2)


def m3q2_row_sequence(n):
    assert n >= 7
    return ((0,) + (2,) * 2 + (0,) * (n - 5) + (1,) * 2
            + (2,) * (n - 6) + (0,) * 3)


def modified_s_row_sequence(n):
    assert n >= 7
    return (0,) * (n - 2) + (2,) * 3 + (1,) + (0,) + (2,) * (n - 6)


def modified_m4_row_sequence(n):
    assert n >= 7
    if n == 7:
        return M4_ORDER_SEVEN_SEQUENCE
    return ((0,) * 2 + (2,) * 2 + (0,) + (2,) * (n - 4)
            + (1,) + (0,) * (n - 5))


def m3q1_closed_extension(n):
    """Full current interval for 0^(n-1) 2^(n-2), including its lower end."""
    assert n >= 7
    w2, w3 = five_chains._word2, five_chains._word3
    return (
        [previous.root_count_word(n, 0, n - 2, 0, 0, 0)]
        + [w3(k + 1, n - 1 - k, 0, n - 3) for k in range(1, n)]
        + [w3(n, 0, k, n - 3 - k) for k in range(1, n - 2)]
        + [w2(n, 0, n - 2)]
    )


def m3q2_closed_extension(n):
    """Full interval for 0 2^2 0^(n-5) 1^2 2^(n-6) 0^3."""
    assert n >= 7
    w2, w3 = five_chains._word2, five_chains._word3
    return (
        [previous.root_count_word(n, 2, n - 4, 0, 0, 0)]
        + [w3(2, n - 2, k + 2, n - 5 - k) for k in range(3)]
        + [w3(k + 1, n - 1 - k, 4, n - 7) for k in range(2, n - 3)]
        + [w3(n - 3, 3 + k, 4 - k, n - 7) for k in range(1, 3)]
        + [w3(n - 3, 5, k, n - 5 - k) for k in range(3, n - 4)]
        + [w2(n - 3, 5, n - 4)]
        + [w2(k + 1, n + 1 - k, n - 4) for k in range(n - 3, n)]
    )


def modified_s_closed_extension(n):
    """Second modified S interval, from 0^(n-2) 2^3 1 0 2^(n-6)."""
    assert n >= 7
    w2, w3 = five_chains._word2, five_chains._word3
    return (
        [previous.root_count_word(n, 1, n - 3, 0, 0, 0)]
        + [w3(k + 1, n - 1 - k, 1, n - 4) for k in range(1, n - 1)]
        + [w3(n - 1, 1, k, n - 3 - k) for k in range(2, 5)]
        + [w3(n - 1, 2, 3, n - 7), w3(n, 1, 3, n - 7)]
        + [w3(n, 1, k, n - 4 - k) for k in range(4, n - 3)]
        + [w2(n, 1, n - 3)]
    )


def modified_m4_closed_extension(n):
    """Modified M4 interval; only order seven uses the exceptional row order."""
    assert n >= 7
    if n == 7:
        return previous.extension_from_row_sequence(
            n - 1, 1, n - 2, M4_ORDER_SEVEN_SEQUENCE
        )
    w2, w3 = five_chains._word2, five_chains._word3
    return (
        [previous.root_count_word(n - 1, 1, n - 2, 0, 0, 0)]
        + [
            w3(2, n - 3, 1, n - 3),
            w3(3, n - 4, 1, n - 3),
            w3(3, n - 4, 2, n - 4),
            w3(3, n - 4, 3, n - 5),
            w3(4, n - 5, 3, n - 5),
        ]
        + [w3(4, n - 5, k, n - 2 - k) for k in range(4, n - 1)]
        + [w2(4, n - 5, n - 1), w2(4, n - 4, n - 2)]
        + [w2(k + 1, n - 1 - k, n - 2) for k in range(4, n - 1)]
    )


def special_extension(name, n):
    return {
        "M3_q1": m3q1_closed_extension,
        "M3_q2": m3q2_closed_extension,
        "modified_stable_missing": modified_s_closed_extension,
        "M4_q1": modified_m4_closed_extension,
    }[name](n)


def expected_parameters(n):
    assert n >= 6
    return m4_chain.expected_parameters(n) + [
        ("M3_q1",) + m3q1_parameters(n),
        ("M3_q2",) + m3q2_parameters(n),
    ]


def expected_chain_count(n):
    assert n >= 6
    if n <= 7:
        return 18
    if n == 8:
        return 19
    return n + 12


def expected_coverage(n):
    assert n >= 6
    if n <= 7:
        return 18 * n * n - 34 * n + 4
    if n == 8:
        return 19 * n * n - 36 * n + 11
    return n ** 3 + 11 * n * n - 28 * n + 4


def _old_extension(name, n, current, old_previous):
    """Reuse only an unchanged old current tail, never its old finite base."""
    current_chain = current[name]
    previous_chain = old_previous[name]
    extension = current_chain[len(previous_chain) - 1:]
    expected_length = 2 * n if name == "principal" else 2 * n - 2
    research.require(len(extension) == expected_length,
                     (n, name, "old extension length"))
    research.require(extension[0] == "NE" + previous_chain[-1],
                     (n, name, "old extension lower endpoint"))
    return list(extension)


def extended_chains(n):
    """Fixed target-independent constructor; no enumeration or solver."""
    assert n >= 6
    names = [row[0] for row in expected_parameters(n)]
    if n == 6:
        old = m4_chain.extended_chains(6)
        chain_map = {
            row[0]: list(chain)
            for row, chain in zip(m4_chain.expected_parameters(6), old)
        }
        for name, chain in ORDER_SIX_CHANGED_AND_NEW.items():
            chain_map[name] = list(chain)
        return [chain_map[name] for name in names]

    previous_names = [row[0] for row in expected_parameters(n - 1)]
    previous_chains = dict(zip(previous_names, extended_chains(n - 1)))
    current_old = dict(zip(
        [row[0] for row in m4_chain.expected_parameters(n)],
        m4_chain.extended_chains(n),
    ))
    old_previous = dict(zip(
        [row[0] for row in m4_chain.expected_parameters(n - 1)],
        m4_chain.extended_chains(n - 1),
    ))
    chain_map = {}
    for name in names:
        if name not in previous_chains:
            if name == "K4_reallocated":
                research.require(n == 8, "K4 final base is introduced only at n=8")
                chain_map[name] = list(K4_FINAL_BASE_CHAIN)
            elif name == "K5_reallocated":
                research.require(n == 9, "K5 final base is introduced only at n=9")
                chain_map[name] = list(K5_FINAL_BASE_CHAIN)
            else:
                # A new canonical base is already an arbitrary-order explicit formula.
                chain_map[name] = list(current_old[name])
            continue
        old_chain = previous_chains[name]
        extension = (special_extension(name, n) if name in SPECIAL_TAILS
                     else _old_extension(name, n, current_old, old_previous))
        chain_map[name] = ["NE" + word for word in old_chain[:-1]] + extension
    return [chain_map[name] for name in names]


def extended_case(n, enumerate_legal=True):
    assert n >= 6
    parameters = expected_parameters(n)
    chains = extended_chains(n)
    research.require(len(chains) == len(parameters) == expected_chain_count(n),
                     (n, "chain count"))
    reports = [
        five_chains._chain_report(name, chain, m, r)
        for chain, (name, m, length, r) in zip(chains, parameters)
    ]
    for report, (_, _, length, _) in zip(reports, parameters):
        research.require(report["L"] == length, (n, report["name"], "length"))
    legal = set(research.enumerate_paths(n)) if enumerate_legal else None
    if legal is not None:
        for report in reports:
            research.require(set(report["paths"]) <= legal,
                             (n, report["name"], "illegal path"))
    intersections = {}
    for i, j in itertools.combinations(range(len(chains)), 2):
        left, right = reports[i], reports[j]
        overlap = set(left["paths"]) & set(right["paths"])
        research.require(not overlap, (n, left["name"], right["name"], sorted(overlap)))
        intersections[left["name"] + "__" + right["name"]] = 0
    combined = sum(report["L"] for report in reports)
    research.require(combined == expected_coverage(n), (n, "coverage"))
    if legal is not None:
        research.require(combined < len(legal), (n, "not a complete decomposition"))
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
        "additional_M3_q1_partition_realized": True,
        "additional_M3_q2_partition_realized": True,
        "complete_decomposition": False,
        "complete_stable_zone": False,
    }


def order_six_stable_status():
    expected = stable_zone.expected_stable_strings(6)
    realized = collections.Counter(
        (m, length) for _, m, length, r in expected_parameters(6) if r <= 4
    )
    research.require(realized == expected,
                     (expected, realized, "order-six stable string multiset"))
    research.require(sum(realized.values()) == 12, "twelve stable strings")
    return {
        "expected_stable_strings": 12,
        "stable_strings_realized": 12,
        "remaining_multiset": [],
        "M3_q1_partition_at_order_6": [3, 1],
        "M3_q2_partition_at_order_6": [3],
        "M4_partition_at_order_6": [4],
        "parameter_multiset_only": True,
        "stable_partition_formula_proved": False,
        "complete_stable_zone": False,
    }


def verify_extensions(max_n=30):
    """Cross-check roots, root-count coordinates and explicit N-block forms."""
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        specifications = (
            ("M3_q1", n, 0, n - 2, m3q1_row_sequence(n),
             m3q1_closed_extension(n), m3q1_top(n)),
            ("M3_q2", n, 2, n - 4, m3q2_row_sequence(n),
             m3q2_closed_extension(n), m3q2_top(n)),
            ("modified_stable_missing", n, 1, n - 3, modified_s_row_sequence(n),
             modified_s_closed_extension(n), five_chains._word2(n, 1, n - 3)),
            ("M4_q1", n - 1, 1, n - 2, modified_m4_row_sequence(n),
             modified_m4_closed_extension(n), m4_chain.m4_top(n)),
        )
        for name, a, b, d, sequence, closed, top in specifications:
            roots = previous.roots_for_row_sequence(n, a, b, d, sequence)
            coordinates = previous.extension_from_row_sequence(a, b, d, sequence)
            interval = five_chains.interval_from_roots(closed[0], roots)
            research.require(coordinates == closed == interval,
                             (n, name, "coordinate/root/closed forms"))
            research.require(len(closed) == len(set(closed)) == 2 * n - 2,
                             (n, name, "interval length or duplicate"))
            research.require(closed[-1] == top, (n, name, "top"))
            research.require(five_chains._added_roots(closed) == roots,
                             (n, name, "added roots"))
            research.require(all(word.startswith("NN") for word in closed[1:]),
                             (n, name, "NN tail"))
            for lower, upper in zip(closed, closed[1:]):
                research.require(upper in research.local_covers(lower),
                                 (n, name, lower, upper))
            areas = [research.area(word) for word in closed]
            research.require(areas == list(range(areas[0], areas[0] + len(areas))),
                             (n, name, "areas"))
            reports.append({
                "n": n,
                "family": name,
                "row_pattern": previous.row_pattern(sequence),
                "vertices": len(closed),
                "coordinate_and_root_algorithms_match": True,
                "closed_form_matches": True,
                "saturated": True,
                "NN_after_lower_endpoint": True,
            })
    return reports


def verify_m3_parameters(max_n=30):
    """Check the two added parameter hooks; the stable formula stays conjectural."""
    assert max_n >= 6
    reports = []
    for n in range(6, max_n + 1):
        specifications = (
            ("M3_q1", m3q1_parameters(n), m3q1_top(n),
             [3] + [1] * (n - 5)),
            ("M3_q2", m3q2_parameters(n), m3q2_top(n),
             [3] + [1] * (n - 6)),
        )
        for name, (m, length, r), top, partition in specifications:
            top_area = research.area(top)
            research.require(top_area == m + length - 1, (n, name, "top area"))
            research.require(length == n * n + 1 - 2 * r - 2 * m,
                             (n, name, "central defect"))
            research.require(sum(partition) == r and partition[0] == m,
                             (n, name, "partition"))
            multiplicity = research.stable_zone_strings(n, r)[m, length]
            research.require(multiplicity >= 1, (n, name, "stable parameter"))
            same_parameters = [
                other for other, mm, ll, rr in expected_parameters(n)
                if (mm, ll, rr) == (m, length, r)
            ]
            research.require(same_parameters == [name],
                             (n, name, same_parameters, "duplicate parameters"))
            reports.append({
                "n": n, "family": name, "m": m, "L": length, "r": r,
                "partition": partition, "top_area": top_area,
                "stable_formula_multiplicity": multiplicity,
                "specified_partition_realized": True,
                "joint_chains_with_same_parameters": same_parameters,
                "stable_partition_formula_proved": False,
                "complete_stable_zone": False,
            })
    return reports


def verify_segment_transcription(max_n=15):
    """Expand every affine segment against actual tails at orders 10--max_n.

    This detects transcription errors.  It is not the arbitrary-order proof;
    that proof is the exact real-infeasibility certificate for every segment pair.
    """
    assert max_n >= 10
    reports = []
    for n in range(10, max_n + 1):
        names = [row[0] for row in expected_parameters(n)]
        chains = dict(zip(names, extended_chains(n)))
        tails = {
            name: [word for word in chain if word.startswith("NN")]
            for name, chain in chains.items()
        }
        segments_expanded = words_compared = 0
        for segments in (affine.new_segments(), affine.old_segments()):
            groups = collections.defaultdict(list)
            for segment in segments:
                groups[segment.family].append(segment)
            for family, family_segments in groups.items():
                expected = []
                for segment in family_segments:
                    expected.extend(affine.expand_segment(segment, n))
                    segments_expanded += 1
                if family == "102":
                    actual = []
                    for q in range(5, n - 3):
                        name = "K5_reallocated" if q == 5 else f"K{q}"
                        actual.extend(tails[name])
                    research.require(
                        collections.Counter(expected) == collections.Counter(actual)
                        and len(expected) == len(actual) == len(set(actual)),
                        (n, family, "102 segment transcription"),
                    )
                else:
                    actual = tails[family]
                    research.require(expected == actual,
                                     (n, family, "ordered segment transcription"))
                words_compared += len(actual)
        reports.append({
            "n": n,
            "segments_expanded": segments_expanded,
            "words_compared": words_compared,
            "exact_ordered_match_except_102_multiset": True,
            "finite_transcription_check_not_general_proof": True,
        })
    return reports


def reconstruct_final_bases():
    """Reconstruct K4/K5 in the complement of every other final finite chain."""
    reports = {}
    for n, name, base in (
        (8, "K4_reallocated", K4_FINAL_BASE_CHAIN),
        (9, "K5_reallocated", K5_FINAL_BASE_CHAIN),
    ):
        names = [row[0] for row in expected_parameters(n)]
        chains = extended_chains(n)
        index = names.index(name)
        others = chains[:index] + chains[index + 1:]
        reports[f"{name}_at_order_{n}"] = previous._reconstruct_base(
            base, others, 2, False
        )
    k4 = reports["K4_reallocated_at_order_8"]
    k5 = reports["K5_reallocated_at_order_9"]
    research.require(
        (k4["previous_chain_count"], k4["available_paths"],
         k4["memoized_states"], k4["vertices"]) == (18, 11986, 109, 55),
        "K4 final-complement reconstruction counts",
    )
    research.require(
        (k5["previous_chain_count"], k5["available_paths"],
         k5["memoized_states"], k5["vertices"]) == (20, 47320, 150, 72),
        "K5 final-complement reconstruction counts",
    )
    reports["allocation_note"] = (
        "K4 and K5 are not inherited from the old occupied complements. Each displayed "
        "base is reconstructed again after every other chain of the final round-27 "
        "family at the same order. These are finite path witnesses only."
    )
    return reports


def fixed_family_diagnostics():
    """Recorded finite discovery results; none is a general nonexistence claim."""
    return {
        "scope": (
            "Order-six fixed occupancies, fixed tops and the explicitly listed candidate "
            "chains only. Infeasible, timeout and zero-search-success statuses are not "
            "general nonexistence theorems."
        ),
        "fixed_fourteen_joint_models": [
            {
                "label": "original_old_M3_q1_top",
                "M3_q1_signature": [6, 0, 4],
                "variables": 2243, "constraints": 5081, "status": "infeasible",
            },
            {
                "label": "independently_reduced_old_M3_q1_top",
                "M3_q1_signature": [6, 0, 4],
                "variables": 1632, "constraints": 3725, "status": "infeasible",
            },
            {
                "label": "area_preserving_slide_M3_q1_top",
                "M3_q1_signature": [3, 6, 1],
                "variables": 1640, "constraints": 3734, "status": "infeasible",
            },
        ],
        "single_fixed_chain_release": {
            "old_top_feasible_releases": [
                "hybrid_boundary", "F", "H2", "K3_reallocated",
            ],
            "slid_top_feasible_releases": [],
            "released_chain_also_reallocated": {
                "hybrid_boundary": "feasible",
                "F": "feasible",
                "H2": "infeasible",
                "K3_reallocated": "infeasible",
            },
        },
        "rejected_intermediate_joint_allocations": [
            {
                "reallocated_old": ["K3_reallocated", "M4_q1", "U2",
                                    "modified_stable_missing"],
                "variables": 3298, "constraints": 7242, "status": "infeasible",
            },
            {
                "reallocated_old": ["F", "K3_reallocated", "M4_q1",
                                    "modified_stable_missing"],
                "variables": 3246, "constraints": 7150, "status": "infeasible",
            },
            {
                "reallocated_old": ["K3_reallocated", "M4_q1", "hybrid_boundary",
                                    "modified_stable_missing"],
                "variables": 3248, "constraints": 7142, "status": "infeasible",
            },
        ],
        "randomized_backtracking": {
            "fixed_seed_trials": 300, "successful_trials": 0,
            "scope": "M3_q1 old top only; not an exhaustive or general obstruction",
        },
        "final_order_six_joint_allocation": {
            "fixed_unchanged": [
                "principal", "hybrid_boundary", "A", "modified_B", "C", "D",
                "E", "G", "H2", "J", "K2",
            ],
            "reallocated_old": [
                "modified_stable_missing", "F", "K3_reallocated", "U2", "M4_q1",
            ],
            "new": ["M3_q1", "M3_q2"],
            "variables": 3952, "constraints": 8605, "status": "feasible",
            "result_checked_again_as_explicit_paths": True,
        },
        "solver_provenance": (
            "Finite discovery used SciPy MILP/HiGHS after OR-Tools was found unavailable. "
            "No dependency was installed. The fixed general constructor and all witness "
            "verification use explicit words, roots, exact DP and rational arithmetic only."
        ),
        "deterministic_first_solution_warning": (
            "Forty-eight variable/order first-solution failures were not interpreted as "
            "joint infeasibility; only the full joint model decided the listed fixed cases."
        ),
        "coherent_top_correction": (
            "The NDN-coherent order-seven image of [3,6,1]_2 is [4,6,2]_2, not "
            "[3,8,1]_2. That route was not used in the final family."
        ),
        "discovery_only_not_general_proof": True,
    }


def verify_introduction_scheme(max_n=30):
    """Regression for the canonical-base first-block separation after round 27."""
    assert max_n >= 10
    reports = []
    for n in range(10, max_n + 1):
        names = [row[0] for row in expected_parameters(n)]
        chains = dict(zip(names, extended_chains(n)))
        introduced_name = f"K{n - 3}"
        new_base = chains[introduced_name]
        research.require(new_base == companion.canonical_base(n),
                         (n, "canonical base identity"))
        previous_chains = [chain for name, chain in chains.items()
                           if name != introduced_name]
        special_maximum = 0
        for name, chain in chains.items():
            if name == introduced_name:
                continue
            for word in chain:
                if word.startswith("NE"):
                    continue
                research.require(word.startswith("NN") and word.count("E") in (0, 1, 2, 3),
                                 (n, name, word, "NN/E shape"))
                if word.count("E") in (2, 3):
                    first_block = len(word.split("E")[0])
                    research.require(first_block <= 2 * n - 5,
                                     (n, name, word, "old low-E first block"))
                    if name in SPECIAL_TAILS:
                        special_maximum = max(special_maximum, first_block)
        research.require(special_maximum == n <= 2 * n - 5,
                         (n, "changed/new low-E first-block bound"))
        research.require(all(word.startswith("NN") and word.count("E") >= 2
                             for word in new_base),
                         (n, "canonical NN/E shape"))
        for word in new_base:
            if word.count("E") <= 3:
                research.require(len(word.split("E")[0]) == 2 * n - 4,
                                 (n, word, "canonical low-E first block"))
        research.require(all(not set(new_base) & set(chain) for chain in previous_chains),
                         (n, "canonical base intersection"))
        reports.append({
            "n": n, "introduced_q": n - 3,
            "changed_new_low_E_first_block_at_most": special_maximum,
            "previous_two_or_three_E_first_block_at_most": 2 * n - 5,
            "new_low_E_first_block": 2 * n - 4,
            "pairwise_disjoint_from_previous": True,
            "finite_regression_not_general_proof": True,
        })
    return reports


def verify_closed_disjointness(max_n=30):
    """Full finite regression; the general theorem uses the affine certificate."""
    assert max_n >= 10
    reports = []
    for n in range(10, max_n + 1):
        case = extended_case(n, enumerate_legal=False)
        reports.append({
            "n": n, "chains": len(case["chains"]),
            "pairwise_intersections": len(case["pairwise_intersections"]),
            "combined_vertices": case["combined_vertices"],
            "pairwise_disjoint": True,
            "finite_regression_not_general_proof": True,
        })
    return reports


def build_analysis(max_n=9, formula_max_n=30, closed_max_n=30):
    assert max_n == 9 and formula_max_n >= max_n and closed_max_n >= 10
    certificate = affine.prove_all_disjoint(minimum_n=10)
    return {
        "metadata": {
            "witness_kind": "M3_joint",
            "general_recurrence_reads_target_coefficients": False,
            "solver_used": False,
            "finite_discovery_solver_used": True,
            "discovery_provenance": (
                "The two missing hooks came from the recorded conjectural stable partition "
                "formula. Fixed-family joint MILP models diagnosed the old allocations and "
                "discovered explicit finite bases. The accepted constructor freezes those "
                "words and four row orders; it reads no target and calls no solver. K4/K5 "
                "were reconstructed again in their final occupied complements."
            ),
            "general_results": [
                "M3_q1 has top [n,0,n-2]_2, parameters (3,(n-1)^2-2,n-2), and realizes (3,1^(n-5)).",
                "M3_q2 has top [n,2,n-4]_2, parameters (3,(n-1)^2,n-3), and realizes (3,1^(n-6)).",
                "For every n>=9, n+12 explicit saturated chains are pairwise disjoint and cover n^3+11*n^2-28*n+4 vertices.",
                "At order six, the parameter multiset of all twelve conjectural stable strings is jointly realized.",
                "Exact rational affine elimination proves all 1008 same-E new/new and new/unchanged segment pairs real-infeasible for every n>=10.",
            ],
            "evidence_boundary": (
                "The arbitrary-order theorem uses N-block coordinates, exact rational "
                "Fourier--Motzkin elimination, NE/NN prefix induction and the canonical "
                "first-block lemma. Orders six through nine are finite path witnesses and "
                "orders ten through thirty are regressions, not the general proof. MILP "
                "infeasibility applies only to the recorded fixed finite models. The stable "
                "partition formula remains conjectural; no complete stable zone, complete "
                "path decomposition, independent target recomputation or natural area "
                "partner is claimed."
            ),
        },
        "base_reconstruction": reconstruct_final_bases(),
        "unified_endpoint_regression": m4_chain.verify_unified_endpoints(formula_max_n),
        "extension_regression": verify_extensions(formula_max_n),
        "segment_transcription_regression": verify_segment_transcription(15),
        "affine_disjointness_certificate": certificate,
        "M3_parameter_regression": verify_m3_parameters(formula_max_n),
        "M4_parameter_regression": m4_chain.verify_m4_parameters(formula_max_n),
        "U2_parameter_regression": previous.verify_u2_parameters(formula_max_n),
        "order_six_stable_status": order_six_stable_status(),
        "fixed_family_diagnostics": fixed_family_diagnostics(),
        "introduction_scheme_regression": verify_introduction_scheme(
            max(formula_max_n, closed_max_n)
        ),
        "closed_disjointness_regression": verify_closed_disjointness(closed_max_n),
        "cases": [extended_case(n) for n in range(6, max_n + 1)],
    }


def verify_witness(path: Path):
    """Project-side recomputation with explicit, optimization-safe failures."""
    require = research.require
    raw = json.loads(path.read_text())
    metadata = raw.get("metadata", {})
    require(metadata.get("witness_kind") == "M3_joint", "witness kind")
    require(metadata.get("general_recurrence_reads_target_coefficients") is False,
            "general recurrence must not read target coefficients")
    require(metadata.get("solver_used") is False, "general solver flag must be false")
    require(metadata.get("finite_discovery_solver_used") is True,
            "finite discovery provenance must remain visible")

    endpoint = raw["unified_endpoint_regression"]
    require(endpoint == m4_chain.verify_unified_endpoints(endpoint["max_n"]),
            "unified endpoint regression")
    extensions = raw["extension_regression"]
    require(extensions and extensions[0]["n"] == 7, "extension regression start")
    require(extensions == verify_extensions(extensions[-1]["n"]),
            "root/coordinate/N-block extension regression")
    transcription = raw["segment_transcription_regression"]
    require(transcription == verify_segment_transcription(transcription[-1]["n"]),
            "affine segment transcription")
    certificate = raw["affine_disjointness_certificate"]
    require(certificate == affine.prove_all_disjoint(certificate["minimum_n"]),
            "exact arbitrary-order affine certificate")
    require(certificate["same_E_segment_pairs"] == 1008
            and certificate["new_new_same_E_pairs"] == 157
            and certificate["new_unchanged_same_E_pairs"] == 851
            and certificate["all_real_infeasible"] is True,
            "affine certificate counts or scope")
    m3_rows = raw["M3_parameter_regression"]
    require(m3_rows == verify_m3_parameters(m3_rows[-1]["n"]),
            "M3 parameter and partition regression")
    m4_rows = raw["M4_parameter_regression"]
    require(m4_rows == m4_chain.verify_m4_parameters(m4_rows[-1]["n"]),
            "M4 parameter regression")
    u2_rows = raw["U2_parameter_regression"]
    require(u2_rows == previous.verify_u2_parameters(u2_rows[-1]["n"]),
            "U2 parameter regression")
    require(raw["order_six_stable_status"] == order_six_stable_status(),
            "order-six stable parameter status")
    require(raw["base_reconstruction"] == reconstruct_final_bases(),
            "K4/K5 final-complement reconstruction")
    diagnostics = raw["fixed_family_diagnostics"]
    require(diagnostics == fixed_family_diagnostics()
            and diagnostics["discovery_only_not_general_proof"] is True,
            "fixed-family discovery diagnostics or scope")
    introductions = raw["introduction_scheme_regression"]
    require(introductions == verify_introduction_scheme(introductions[-1]["n"]),
            "canonical introduction regression")
    closed = raw["closed_disjointness_regression"]
    require(closed == verify_closed_disjointness(closed[-1]["n"]),
            "closed disjointness regression")

    require([case["n"] for case in raw["cases"]] == [6, 7, 8, 9],
            "finite path cases must be exactly orders six through nine")
    cases_checked = chains_checked = intersections_checked = 0
    vertices_checked = edges_checked = 0
    for case in raw["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        parameters = expected_parameters(n)
        expected = {item[0]: item[1:] for item in parameters}
        require(len(case["chains"]) == len(expected) == expected_chain_count(n),
                (n, "chain count"))
        require([row["name"] for row in case["chains"]]
                == [row[0] for row in parameters], (n, "chain names or order"))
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
            require([research.area(word) for word in chain]
                    == list(range(m, m + length)), (n, report["name"], "areas"))
            require(n * n + 1 - 2 * m - length == 2 * r,
                    (n, report["name"], "defect"))
            sets.append(set(chain))
            chains_checked += 1
            vertices_checked += len(chain)
        expected_pair_keys = []
        for i, j in itertools.combinations(range(len(sets)), 2):
            require(not sets[i] & sets[j], (n, i, j, "nonempty intersection"))
            expected_pair_keys.append(parameters[i][0] + "__" + parameters[j][0])
            intersections_checked += 1
        require(case["pairwise_intersections"] == dict.fromkeys(expected_pair_keys, 0),
                (n, "saved pairwise intersections"))
        require(sum(map(len, sets)) == case["combined_vertices"] == expected_coverage(n),
                (n, "coverage"))
        require(case["pairwise_disjoint"] is True
                and case["complete_decomposition"] is False
                and case["complete_stable_zone"] is False,
                (n, "decomposition flags"))
        for flag in ("additional_U2_partition_realized",
                     "additional_M4_partition_realized",
                     "additional_M3_q1_partition_realized",
                     "additional_M3_q2_partition_realized"):
            require(case[flag] is True, (n, flag))
        require(case["complete_principal_companion_sequence"] is (n == 6 or n >= 9),
                (n, "companion-introduction flag"))
        cases_checked += 1
    require((cases_checked, chains_checked, vertices_checked, edges_checked,
             intersections_checked) == (4, 76, 3407, 3331, 687),
            "aggregate finite witness counts")
    return {
        "cases_checked": cases_checked,
        "chains_checked": chains_checked,
        "pairwise_intersections_checked": intersections_checked,
        "vertices_checked": vertices_checked,
        "edges_checked": edges_checked,
        "affine_segment_pairs_checked": 1008,
        "order_six_stable_strings_realized": 12,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main():
    if not __debug__:
        raise RuntimeError("Do not use python -O: internal construction assertions must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path,
        help="new JSON output; never overwritten unless --force is explicitly given",
    )
    parser.add_argument("--force", action="store_true")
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
        "affine_same_E_segment_pairs": result["affine_disjointness_certificate"][
            "same_E_segment_pairs"
        ],
        "stable_at_order_six": result["order_six_stable_status"],
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
