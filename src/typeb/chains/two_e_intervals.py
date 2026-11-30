#!/usr/bin/env python3
"""The exact three-chain root model for every NDN-admissible two-E top.

For an upper top [a,b,d]_2, the NDN root difference consists of three chains
in rows 0,1,2, with increasing j inside each chain and no cross-row relations.
Consequently every shuffle is a saturated interval, and the number of linear
extensions is (2n-3)!/((a-1)!*b!*d!).  Two universal word formulas implement the
row-block orders 021 and 210 and specialize to the D and E chains.

The general theorem is proved in the documentation.  This module performs finite
regressions only; it does not supply base chains, a complete decomposition or a
natural area partner, and never reads target coefficients or calls a solver.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from pathlib import Path

from typeb.chains import five_chains
from typeb.core import research


def validate_signature(n: int, a: int, b: int, d: int) -> None:
    """Legal NE*T <= N*T*N with two-E top T and NDN upper [a,b,d]_2."""
    assert n >= 3
    assert a >= 2 and b >= 0 and d >= 1
    assert a + b + d == 2 * n - 2
    assert a + b >= 3


def lower_upper(n: int, a: int, b: int, d: int) -> tuple[str, str]:
    validate_signature(n, a, b, d)
    old_top = five_chains._word2(a - 1, b, d - 1)
    return "NE" + old_top, "N" + old_top + "N"


def root_chains(n: int, a: int, b: int, d: int) -> tuple[list[tuple[int, int]], ...]:
    validate_signature(n, a, b, d)
    return (
        [(0, j) for j in range(1, a)],
        [(1, j) for j in range(a, a + b)],
        [(2, j) for j in range(a + b, 2 * n - 2)],
    )


def roots(n: int, a: int, b: int, d: int) -> list[tuple[int, int]]:
    return [cell for chain in root_chains(n, a, b, d) for cell in chain]


def linear_extension_count(n: int, a: int, b: int, d: int, first_01: bool = False) -> int:
    chains = root_chains(n, a, b, d)
    if not first_01:
        return math.factorial(2 * n - 3) // math.prod(
            math.factorial(len(chain)) for chain in chains
        )
    assert chains[0][0] == (0, 1) and len(chains[0]) >= 1
    remaining = (len(chains[0]) - 1, len(chains[1]), len(chains[2]))
    return math.factorial(2 * n - 4) // math.prod(math.factorial(size) for size in remaining)


def row_block_order(
    n: int, a: int, b: int, d: int, row_permutation: tuple[int, int, int]
) -> list[tuple[int, int]]:
    """Any row block order, with the mandatory intra-row increasing-j order.

    Root (0,1) is pulled to the front even if row 0 is not the first block.  This
    makes every word after the lower endpoint start with NN.
    """
    assert sorted(row_permutation) == [0, 1, 2]
    chains = root_chains(n, a, b, d)
    remaining = [cell for row in row_permutation for cell in chains[row] if cell != (0, 1)]
    return [(0, 1)] + remaining


def extension_021(n: int, a: int, b: int, d: int) -> list[str]:
    """Universal closed word form for row blocks 0,2,1."""
    lower, upper = lower_upper(n, a, b, d)
    moving_first_e = [
        five_chains._word3(1 + k, a - 1 - k, b, d - 1)
        for k in range(1, a)
    ]
    moving_last_e = [
        five_chains._word3(a, 0, b + h, d - 1 - h)
        for h in range(1, d)
    ]
    two_e_finish = [
        five_chains._word2(a, ell, b + d - ell)
        for ell in range(b + 1)
    ]
    extension = [lower] + moving_first_e + moving_last_e + two_e_finish
    assert len(extension) == 2 * n - 2 and extension[-1] == upper
    return extension


def extension_210(n: int, a: int, b: int, d: int) -> list[str]:
    """Universal closed word form for row blocks 2,1,0."""
    lower, upper = lower_upper(n, a, b, d)
    moving_last_e = [
        five_chains._word3(2, a - 2, b + h, d - 1 - h)
        for h in range(d)
    ]
    two_e_middle = [
        five_chains._word2(2, a - 2 + ell, b + d - ell)
        for ell in range(b + 1)
    ]
    moving_first_e = [
        five_chains._word2(2 + k, a - 2 + b - k, d)
        for k in range(1, a - 1)
    ]
    extension = [lower] + moving_last_e + two_e_middle + moving_first_e
    assert len(extension) == 2 * n - 2 and extension[-1] == upper
    return extension


def admissible_signatures(max_n: int = 9) -> list[tuple[int, int, int, int]]:
    assert max_n >= 3
    out = []
    for n in range(3, max_n + 1):
        for a in range(2, 2 * n - 1):
            for b in range(0, 2 * n - 1 - a):
                d = 2 * n - 2 - a - b
                if d >= 1 and a + b >= 3:
                    out.append((n, a, b, d))
    return out


def _verify_signature(n: int, a: int, b: int, d: int) -> dict:
    lower, upper = lower_upper(n, a, b, d)
    expected_roots = set(roots(n, a, b, d))
    assert research.path_cells(upper) - research.path_cells(lower) == expected_roots
    for permutation in itertools.permutations(range(3)):
        order = row_block_order(n, a, b, d, permutation)
        interval = five_chains.interval_from_roots(lower, order)
        assert interval[-1] == upper
        areas = [research.area(word) for word in interval]
        assert areas == list(range(areas[0], areas[0] + len(interval)))
    for permutation, closed_form in (((0, 2, 1), extension_021), ((2, 1, 0), extension_210)):
        order = row_block_order(n, a, b, d, permutation)
        closed = closed_form(n, a, b, d)
        assert five_chains._added_roots(closed) == order
        assert five_chains.interval_from_roots(lower, order) == closed
    return {
        "n": n,
        "a": a,
        "b": b,
        "d": d,
        "roots": 2 * n - 3,
        "linear_extensions": linear_extension_count(n, a, b, d),
        "first_01_linear_extensions": linear_extension_count(n, a, b, d, first_01=True),
        "six_row_block_orders_verified": True,
        "closed_forms_021_and_210_verified": True,
    }


def _enumerated_linear_extension_count(lower: str, upper: str) -> tuple[int, int]:
    """Independent subset DP over all roots, without using the three-chain formula."""
    low, high = research.path_cells(lower), research.path_cells(upper)
    assert low <= high
    roots_list = tuple(sorted(high - low))
    assert len(roots_list) <= 20
    ideals = {research.path_cells(word): word for word in research.enumerate_paths(len(lower) // 2)}
    valid = {0: low}
    for mask in range(1, 1 << len(roots_list)):
        bits = mask
        while bits:
            bit = bits & -bits
            previous = mask ^ bit
            bits ^= bit
            if previous not in valid:
                continue
            cells = valid[previous] | {roots_list[bit.bit_length() - 1]}
            if cells in ideals:
                valid[mask] = cells
                break
    full = (1 << len(roots_list)) - 1
    assert full in valid and valid[full] == high
    ways = {mask: 0 for mask in valid}
    ways[0] = 1
    for mask in sorted(valid):
        for i in range(len(roots_list)):
            bit = 1 << i
            new_mask = mask | bit
            if not mask & bit and new_mask in valid:
                ways[new_mask] += ways[mask]
    return ways[full], len(valid)


def selected_n7_count_regression() -> list[dict]:
    """Enumerate seven established tops independently of the multinomial formula."""
    from typeb.chains import eight_chains
    from typeb.chains import six_chains
    from typeb.core import stable_zone

    families = [
        ("A", five_chains.a_top),
        ("B", five_chains.b_top),
        ("C", six_chains.c_top),
        ("D", eight_chains.d_top),
        ("E", eight_chains.e_top),
        ("H", stable_zone.boundary_top),
        ("S", stable_zone.missing_top),
    ]
    expected = {
        "A": (462, 42),
        "B": (2310, 70),
        "C": (55, 30),
        "D": (4620, 84),
        "E": (1980, 72),
        "H": (6930, 90),
        "S": (2310, 70),
    }
    reports = []
    for name, top_function in families:
        upper = top_function(7)
        old_top = top_function(6)
        lower = "NE" + old_top
        assert "N" + old_top + "N" == upper
        parts = upper.split("E")
        assert len(parts) == 3
        a, b, d = (len(part) for part in parts)
        count, states = _enumerated_linear_extension_count(lower, upper)
        assert count == linear_extension_count(7, a, b, d)
        assert (count, states) == expected[name]
        reports.append({
            "n": 7,
            "family": name,
            "signature": [a, b, d],
            "enumerated_linear_extensions": count,
            "valid_ideal_states": states,
            "multinomial_formula_matches": True,
        })
    return reports


def specialization_regression(max_n: int = 20) -> list[dict]:
    """The universal 021 and 210 formulas specialize exactly to D and E."""
    from typeb.chains import eight_chains

    assert max_n >= 7
    reports = []
    for n in range(7, max_n + 1):
        for family, signature, universal, selected in (
            ("D", (n - 3, 2, n - 1), extension_021, eight_chains.d_extension),
            ("E", (n - 4, 2, n), extension_210, eight_chains.e_extension),
        ):
            a, b, d = signature
            assert universal(n, a, b, d) == selected(n)
            reports.append({"n": n, "family": family, "matches_universal_closed_form": True})
    return reports


def build_analysis(max_n: int = 9, formula_max_n: int = 20) -> dict:
    assert max_n >= 3 and formula_max_n >= 7
    signatures = [_verify_signature(*signature) for signature in admissible_signatures(max_n)]
    if max_n >= 9:
        assert len(signatures) == 301
    return {
        "metadata": {
            "construction_reads_target_coefficients": False,
            "solver_used": False,
            "general_results": [
                "Every NDN-admissible two-E upper top [a,b,d]_2 has three explicit root rows.",
                "The rows are chains with increasing j and are pairwise incomparable across rows.",
                "Every shuffle is a saturated interval; the exact linear-extension count is multinomial.",
                "Universal 021 and 210 word formulas specialize to the D and E recurrences.",
            ],
            "evidence_boundary": (
                "The three-chain theorem is general; path and root computations are finite regressions. "
                "Choosing an interval does not construct its old base chain. No complete decomposition "
                "or natural area partner is claimed."
            ),
        },
        "signature_regression": signatures,
        "selected_n7_count_regression": selected_n7_count_regression(),
        "specialization_regression": specialization_regression(formula_max_n),
    }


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
    args = parser.parse_args()

    result = build_analysis(args.max_n, args.formula_max_n)
    if args.command == "analyze" and args.save:
        text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
        args.save.write_text(text, encoding="utf-8")
    print(json.dumps({
        "signatures_checked": len(result["signature_regression"]),
        "row_block_checks": 6 * len(result["signature_regression"]),
        "universal_closed_form_checks": 2 * len(result["signature_regression"]),
        "independent_n7_counts": len(result["selected_n7_count_regression"]),
        "specialization_rows": len(result["specialization_regression"]),
        "total_linear_extensions_of_checked_signatures": sum(
            row["linear_extensions"] for row in result["signature_regression"]
        ),
    }, indent=2))


if __name__ == "__main__":
    main()
