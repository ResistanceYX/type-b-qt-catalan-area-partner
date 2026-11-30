#!/usr/bin/env python3
"""Twelve explicit pairwise disjoint chains for every n>=6.

The q=1 stable b=0 chain J has top [n+1,0,n-3]_2 and parameters
(1,(n-1)^2+2,n-2).  Its order-six base is reconstructed after the established
eleven chains.  With the original stable-missing interval S retained, every
linear extension of the q=1 NDN interval meets S: the (n-1)-st row-0 root
forces one of n-2 explicit cut vertices.  A joint modification of S removes
exactly one old interval word and adds one new word; together with the universal
021 interval for J, this gives twelve pairwise disjoint chains for all n>=6.

Parameter discovery used the recorded stable all-ones string.  The explicit
base reconstruction and fixed general recurrences read no target file and use
no solver.  The twelve chains cover 12*n^2-22*n-2 vertices, not a decomposition.
"""

from __future__ import annotations

import argparse
import functools
import itertools
import json
from pathlib import Path

from typeb.chains import eleven_chains
from typeb.chains import five_chains
from typeb.core import research
from typeb.core import stable_zone
from typeb.chains import triple_chains
from typeb.chains import two_e_intervals


Q1_BASE_CHAIN = [
    "NNEENENENENE",
    "NNEENENENNEE",
    "NNEENENNENEE",
    "NNEENENNNEEE",
    "NNEENENNNEEN",
    "NNEENENNNENE",
    "NNEENENNNNEE",
    "NNEENNENNNEE",
    "NNEENNNENNEE",
    "NNEENNNNENEE",
    "NNEENNNNNEEE",
    "NNEENNNNNEEN",
    "NNEENNNNNENE",
    "NNENENNNNENE",
    "NNENNENNNENE",
    "NNENNNENNENE",
    "NNENNNNENENE",
    "NNENNNNNEENE",
    "NNNENNNNEENE",
    "NNNNENNNEENE",
    "NNNNNENNEENE",
    "NNNNNNENEENE",
    "NNNNNNNEEENE",
    "NNNNNNNEEENN",
    "NNNNNNNEENEN",
    "NNNNNNNEENNE",
    "NNNNNNNEENNN",
]


def q1_top(n: int) -> str:
    assert n >= 6
    return five_chains._word2(n + 1, 0, n - 3)


def q1_extension(n: int) -> list[str]:
    """Universal 021 at q=1, with all n+1 row-0 roots before row 2."""
    assert n >= 7
    extension = two_e_intervals.extension_021(n, n + 1, 0, n - 3)
    assert extension[0] == "NE" + q1_top(n - 1)
    assert extension[-1] == q1_top(n)
    assert len(extension) == 2 * n - 2
    return extension


def q1_roots(n: int) -> list[tuple[int, int]]:
    assert n >= 7
    return (
        [(0, j) for j in range(1, n + 1)]
        + [(2, j) for j in range(n + 1, 2 * n - 2)]
    )


def q1_chain(n: int) -> list[str]:
    assert n >= 6
    chain = list(Q1_BASE_CHAIN)
    for order in range(7, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + q1_extension(order)
    return chain


def modified_stable_missing_extension(n: int) -> list[str]:
    """Delay the sole row-1 root behind just the first row-2 root.

    Relative to the original diagonal S interval, this removes V_0 and adds A#:
        V_0=[n,1,0,n-4]_3, A#=[n,0,2,n-5]_3.
    All other interval words are retained, with their order adjusted accordingly.
    """
    assert n >= 7
    w3 = five_chains._word3
    lower = w3(1, n - 1, 1, n - 4)
    moving_first_e = [w3(t, n - t, 1, n - 4) for t in range(2, n + 1)]
    first_row2 = w3(n, 0, 2, n - 5)
    delayed_row1 = w3(n, 1, 1, n - 5)
    remaining_row2 = [w3(n, 1, h, n - 4 - h) for h in range(2, n - 3)]
    extension = (
        [lower]
        + moving_first_e
        + [first_row2, delayed_row1]
        + remaining_row2
        + [stable_zone.missing_top(n)]
    )
    assert len(extension) == 2 * n - 2
    assert extension[0] == "NE" + stable_zone.missing_top(n - 1)
    return extension


def modified_stable_missing_roots(n: int) -> list[tuple[int, int]]:
    assert n >= 7
    return (
        [(0, j) for j in range(1, n)]
        + [(2, n + 1), (1, n)]
        + [(2, j) for j in range(n + 2, 2 * n - 2)]
    )


def modified_stable_missing_chain(n: int) -> list[str]:
    """Keep the established order-six base; use the joint rule from order seven."""
    assert n >= 6
    chain = triple_chains.explicit_stable_missing_chain(6)
    for order in range(7, n + 1):
        chain = ["NE" + word for word in chain[:-1]] + modified_stable_missing_extension(order)
    return chain


def twelve_chains(n: int) -> list[list[str]]:
    assert n >= 6
    old = eleven_chains.eleven_chains(n)
    return old[:2] + [modified_stable_missing_chain(n)] + old[3:] + [q1_chain(n)]


def expected_parameters(n: int) -> list[tuple[str, int, int, int]]:
    assert n >= 6
    old = eleven_chains.expected_parameters(n)
    replaced = list(old)
    replaced[2] = ("modified_stable_missing", 2, (n - 1) ** 2, n - 2)
    return replaced + [("J", 1, (n - 1) ** 2 + 2, n - 2)]


def _reconstruct_q1_base() -> dict:
    """Exact backward path-graph DP after removing all eleven established bases."""
    legal = set(research.enumerate_paths(6))
    previous = eleven_chains.eleven_chains(6)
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

    reconstructed = visit(q1_top(6), len(Q1_BASE_CHAIN) - 1)
    assert reconstructed is not None
    assert list(reconstructed) == Q1_BASE_CHAIN
    assert len(Q1_BASE_CHAIN) == len(set(Q1_BASE_CHAIN)) == 27
    assert set(Q1_BASE_CHAIN) <= available
    for lower, upper in zip(Q1_BASE_CHAIN, Q1_BASE_CHAIN[1:]):
        assert upper in research.local_covers(lower, legal)
    areas = [research.area(word) for word in Q1_BASE_CHAIN]
    assert areas == list(range(1, 28))
    return {
        "method": "exact backward path-graph dynamic programming",
        "previous_chain_count": 11,
        "available_paths": len(available),
        "memoized_states": visit.cache_info().currsize,
        "reconstructed_vertices": len(reconstructed),
        "area_bottom": areas[0],
        "area_top": areas[-1],
        "top": q1_top(6),
        "matches_hard_coded_base": True,
        "old_decomposition_paths_read": False,
        "target_file_read": False,
        "disjoint_from_all_eleven_bases": True,
        "parameter_provenance": (
            "The endpoint and length are the recorded stable all-ones string at r=n-2. "
            "The path base is independently reconstructed after the eleven chains."
        ),
    }


def _all_linear_extensions(lower: str, upper: str, legal: set[str]) -> tuple[tuple[str, ...], ...]:
    """Independent exhaustive cover DFS inside a root ideal, used only at n=7."""
    high = research.path_cells(upper)
    assert research.path_cells(lower) <= high

    @functools.lru_cache(None)
    def extend(word: str):
        if word == upper:
            return ((word,),)
        out = []
        for nxt in research.local_covers(word, legal):
            if research.path_cells(nxt) <= high:
                for tail in extend(nxt):
                    out.append((word,) + tail)
        return tuple(out)

    return extend(lower)


def original_s_cutset_vertices(n: int) -> list[str]:
    """The n-2 vertices forming a chain cutset for every q=1 linear extension."""
    assert n >= 7
    vertices = [
        five_chains._word3(n, 1, k, n - 4 - k)
        for k in range(n - 3)
    ] + [stable_zone.missing_top(n)]
    assert vertices == triple_chains.stable_missing_extension(n)[-(n - 2):]
    return vertices


def verify_cutset_formulas(max_n: int = 20) -> list[dict]:
    """Check the explicit cut words against the original S closed form."""
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        vertices = original_s_cutset_vertices(n)
        assert len(vertices) == n - 2
        lower_cells = research.path_cells("NE" + q1_top(n - 1))
        row0 = {(0, j) for j in range(1, n)}
        for k, vertex in enumerate(vertices):
            row2 = {(2, j) for j in range(n + 1, n + 1 + k)}
            assert research.path_cells(vertex) == lower_cells | row0 | row2
        for lower, upper in zip(vertices, vertices[1:]):
            assert upper in research.local_covers(lower)
        reports.append({
            "n": n,
            "cut_vertices": n - 2,
            "lie_on_original_S_extension": True,
            "root_set_from_J_and_k_verified": True,
            "saturated_subchain": True,
        })
    return reports


def joint_interval_screen() -> dict:
    """Exhaust all 330 q=1 and 2310 S intervals at order seven.

    The first part certifies the original-S cutset.  The second performs joint
    allocation against the other ten established full chains.  Counts are exact
    finite evidence; the selected general rules are verified separately.
    """
    legal7 = set(research.enumerate_paths(7))
    q1_extensions = _all_linear_extensions("NE" + q1_top(6), q1_top(7), legal7)
    s_extensions = _all_linear_extensions(
        "NE" + stable_zone.missing_top(6), stable_zone.missing_top(7), legal7
    )
    assert len(q1_extensions) == 330
    assert len(s_extensions) == 2310
    assert len(q1_extensions) == two_e_intervals.linear_extension_count(7, 8, 0, 4)
    assert len(s_extensions) == two_e_intervals.linear_extension_count(7, 7, 1, 4)

    original_s = set(triple_chains.stable_missing_extension(7))
    q1_sets = [set(extension) for extension in q1_extensions]
    s_sets = [set(extension) for extension in s_extensions]
    assert all(vertices & original_s for vertices in q1_sets)
    cutset = original_s_cutset_vertices(7)
    hit_distribution = [sum(vertex in vertices for vertices in q1_sets) for vertex in cutset]
    assert hit_distribution == [5, 28, 84, 168, 210]

    unrestricted = []
    for i, s_vertices in enumerate(s_sets):
        good = [j for j, q_vertices in enumerate(q1_sets) if not s_vertices & q_vertices]
        if good:
            unrestricted.append((i, good))
    unrestricted_pairs = sum(len(good) for _, good in unrestricted)
    assert len(unrestricted) == 1848 and unrestricted_pairs == 105435

    old7 = eleven_chains.eleven_chains(7)
    fixed = old7[:2] + old7[3:]
    fixed_sets = [set(chain) for chain in fixed]
    q1_prefix = ["NE" + word for word in Q1_BASE_CHAIN[:-1]]
    old_s6 = eleven_chains.eleven_chains(6)[2]
    s_prefix = ["NE" + word for word in old_s6[:-1]]

    q1_full = [q1_prefix + list(extension) for extension in q1_extensions]
    s_full = [s_prefix + list(extension) for extension in s_extensions]
    q1_good = [
        j for j, chain in enumerate(q1_full)
        if all(not (set(chain) & occupied) for occupied in fixed_sets)
    ]
    s_good = [
        i for i, chain in enumerate(s_full)
        if all(not (set(chain) & occupied) for occupied in fixed_sets)
    ]
    assert len(q1_good) == 140 and len(s_good) == 685

    compatible = []
    for i in s_good:
        s_vertices = set(s_full[i])
        good = [j for j in q1_good if not s_vertices & set(q1_full[j])]
        if good:
            compatible.append((i, good))
    joint_pairs = sum(len(good) for _, good in compatible)
    assert len(compatible) == 503 and joint_pairs == 16254

    selected_s = modified_stable_missing_chain(7)
    selected_q1 = q1_chain(7)
    fixed_occupied = set().union(*fixed_sets)
    assert not set(selected_s) & fixed_occupied
    assert not set(selected_q1) & fixed_occupied
    assert not set(selected_s) & set(selected_q1)
    assert selected_s[24:] == list(s_extensions[1])
    assert selected_q1[26:] == list(q1_extensions[0])
    return {
        "n": 7,
        "q1_linear_extensions": len(q1_extensions),
        "original_S_linear_extensions": len(s_extensions),
        "q1_extensions_meeting_original_S": len(q1_extensions),
        "original_S_cut_vertices": cutset,
        "extensions_hitting_each_cut_vertex": hit_distribution,
        "S_intervals_with_a_disjoint_q1_interval_without_other_constraints": len(unrestricted),
        "unconstrained_disjoint_S_q1_pairs": unrestricted_pairs,
        "q1_full_chains_avoiding_the_other_ten": len(q1_good),
        "S_full_chains_avoiding_the_other_ten": len(s_good),
        "modified_S_intervals_with_a_joint_q1_choice": len(compatible),
        "joint_pairs_avoiding_the_other_ten": joint_pairs,
        "selected_general_rule_pair_verified": True,
        "boundary": (
            "Exhaustion is only at order seven. The original-S cutset theorem and the "
            "selected twelve-chain disjointness are proved separately for arbitrary n."
        ),
    }


def verify_extension_formulas(max_n: int = 20) -> list[dict]:
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        q1 = q1_extension(n)
        expected_q1 = (
            [five_chains._word3(1 + k, n - k, 0, n - 4) for k in range(n + 1)]
            + [five_chains._word3(n + 1, 0, h, n - 4 - h) for h in range(1, n - 3)]
            + [q1_top(n)]
        )
        assert q1 == expected_q1
        assert five_chains._added_roots(q1) == q1_roots(n)

        modified = modified_stable_missing_extension(n)
        original = triple_chains.stable_missing_extension(n)
        old_only = five_chains._word3(n, 1, 0, n - 4)
        new_only = five_chains._word3(n, 0, 2, n - 5)
        assert set(original) - set(modified) == {old_only}
        assert set(modified) - set(original) == {new_only}
        assert five_chains._added_roots(modified) == modified_stable_missing_roots(n)

        for family, extension in (("J", q1), ("modified_stable_missing", modified)):
            assert len(extension) == len(set(extension)) == 2 * n - 2
            for lower, upper in zip(extension, extension[1:]):
                assert upper in research.local_covers(lower)
            areas = [research.area(word) for word in extension]
            assert areas == list(range(areas[0], areas[0] + len(extension)))
            reports.append({
                "n": n,
                "family": family,
                "vertices": len(extension),
                "saturated": True,
                "root_coordinate_certificate": True,
                "closed_word_form": True,
            })
    return reports


def verify_root_order_equivalence(max_n: int = 9) -> list[dict]:
    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        q1_interval = five_chains.interval_from_roots("NE" + q1_top(n - 1), q1_roots(n))
        assert q1_interval == q1_extension(n)
        modified_interval = five_chains.interval_from_roots(
            "NE" + stable_zone.missing_top(n - 1), modified_stable_missing_roots(n)
        )
        assert modified_interval == modified_stable_missing_extension(n)
        for family in ("J", "modified_stable_missing"):
            reports.append({"n": n, "family": family, "matches_root_interval": True})
    return reports


def stable_q1_regression(max_n: int = 20) -> list[dict]:
    """J realizes lambda=(1^(n-2)) in the conjectural stable-zone formula."""
    assert max_n >= 6
    reports = []
    for n in range(6, max_n + 1):
        r = n - 2
        length = (n - 1) ** 2 + 2
        assert length == n * n + 1 - 2 * r - 2
        stable = research.stable_zone_strings(n, r)
        assert stable[1, length] == 1
        reports.append({
            "n": n,
            "partition": [1] * r,
            "m": 1,
            "L": length,
            "r": r,
            "stable_formula_multiplicity": 1,
        })
    return reports


def twelve_case(n: int, enumerate_legal: bool = True) -> dict:
    assert n >= 6
    parameters = expected_parameters(n)
    reports = [
        five_chains._chain_report(name, chain, m, r)
        for chain, (name, m, length, r) in zip(twelve_chains(n), parameters)
    ]
    assert all(report["L"] == length for report, (_, _, length, _) in zip(reports, parameters))
    legal = set(research.enumerate_paths(n)) if enumerate_legal else None
    if legal is not None:
        assert all(set(report["paths"]) <= legal for report in reports)
    intersections = {}
    for i, j in itertools.combinations(range(12), 2):
        left, right = reports[i], reports[j]
        overlap = set(left["paths"]) & set(right["paths"])
        assert not overlap, (n, left["name"], right["name"], sorted(overlap))
        intersections[left["name"] + "__" + right["name"]] = 0
    combined = sum(report["L"] for report in reports)
    assert combined == 12 * n * n - 22 * n - 2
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


def verify_additional_disjointness(max_n: int = 30) -> list[dict]:
    """Closed-form-only checks; no all-path enumeration is used here."""
    assert max_n >= 10
    reports = []
    for n in range(10, max_n + 1):
        case = twelve_case(n, enumerate_legal=False)
        reports.append({
            "n": n,
            "chains": 12,
            "pairwise_intersections": 66,
            "combined_vertices": case["combined_vertices"],
            "pairwise_disjoint": True,
        })
    return reports


def build_analysis(max_n: int = 9, formula_max_n: int = 20) -> dict:
    assert max_n >= 7 and formula_max_n >= max_n
    return {
        "metadata": {
            "general_recurrence_reads_target_coefficients": False,
            "solver_used": False,
            "discovery_provenance": (
                "J uses the recorded stable all-ones endpoint parameters. Its base is independently "
                "reconstructed after the eleven established bases. The joint S modification was found "
                "by exhaustive order-seven interval allocation. The fixed general word rules read no targets."
            ),
            "general_results": [
                "With original S, every q=1 NDN linear extension meets one of n-2 explicit S cut vertices.",
                "Modified S differs from original S by deleting [n,1,0,n-4]_3 and adding [n,0,2,n-5]_3.",
                "J has top [n+1,0,n-3]_2 and parameters (1,(n-1)^2+2,n-2).",
                "Modified S and universal-021 J extend the eleven bases to twelve disjoint chains for every n>=6.",
            ],
            "evidence_boundary": (
                "The twelve chains cover 12*n^2-22*n-2 vertices, not a complete decomposition. "
                "The original-S obstruction does not rule out other interval allocations. The stable "
                "formula remains conjectural; no complete stable zone or natural area partner is claimed."
            ),
        },
        "base_reconstruction": _reconstruct_q1_base(),
        "joint_interval_screen": joint_interval_screen(),
        "stable_q1_regression": stable_q1_regression(formula_max_n),
        "cutset_formula_regression": verify_cutset_formulas(formula_max_n),
        "extension_formula_regression": verify_extension_formulas(formula_max_n),
        "root_order_equivalence_regression": verify_root_order_equivalence(max_n),
        "cases": [twelve_case(n) for n in range(6, max_n + 1)],
    }


def verify_witness(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    cases_checked = 0
    chains_checked = 0
    for case in data["cases"]:
        n = case["n"]
        legal = set(research.enumerate_paths(n))
        occupied = set()
        assert len(case["chains"]) == 12
        for chain, (name, m, length, r) in zip(case["chains"], expected_parameters(n)):
            assert chain["name"] == name
            report = five_chains._chain_report(name, chain["paths"], m, r)
            assert report["L"] == length == chain["L"]
            assert report["top"] == chain["top"]
            assert set(chain["paths"]) <= legal
            assert not occupied & set(chain["paths"])
            occupied.update(chain["paths"])
            chains_checked += 1
        assert len(occupied) == case["combined_vertices"] == 12 * n * n - 22 * n - 2
        assert len(occupied) < len(legal)
        assert not case["complete_decomposition"]
        assert len(case["pairwise_intersections"]) == 66
        assert set(case["pairwise_intersections"].values()) == {0}
        cases_checked += 1
    return {"cases_checked": cases_checked, "chains_checked": chains_checked}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)
    verify_parser = subparsers.add_parser("verify")
    verify_parser.add_argument("--max-n", type=int, default=9)
    verify_parser.add_argument("--formula-max-n", type=int, default=20)
    verify_parser.add_argument("--disjointness-max-n", type=int, default=30)
    analyze_parser = subparsers.add_parser("analyze")
    analyze_parser.add_argument("--max-n", type=int, default=9)
    analyze_parser.add_argument("--formula-max-n", type=int, default=20)
    analyze_parser.add_argument("--save", type=Path)
    witness_parser = subparsers.add_parser("verify-witness")
    witness_parser.add_argument("--witness", type=Path, required=True)
    args = parser.parse_args()

    if args.command == "verify":
        result = build_analysis(args.max_n, args.formula_max_n)
        additional = verify_additional_disjointness(args.disjointness_max_n)
        print(json.dumps({
            "base_reconstruction": result["base_reconstruction"],
            "joint_interval_screen": result["joint_interval_screen"],
            "stable_q1_rows": len(result["stable_q1_regression"]),
            "cutset_rows": len(result["cutset_formula_regression"]),
            "formula_rows": len(result["extension_formula_regression"]),
            "root_order_rows": len(result["root_order_equivalence_regression"]),
            "additional_closed_form_disjointness_rows": len(additional),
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
            "stable_q1_rows": len(result["stable_q1_regression"]),
            "cutset_rows": len(result["cutset_formula_regression"]),
            "formula_rows": len(result["extension_formula_regression"]),
            "root_order_rows": len(result["root_order_equivalence_regression"]),
        }, indent=2))
    else:
        print(json.dumps(verify_witness(args.witness), indent=2))


if __name__ == "__main__":
    main()
