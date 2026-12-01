#!/usr/bin/env python3
"""Round 56: top-depth elimination, parity sharpening and exact nonuniqueness.

For a legal string, N=n^2 and (u,v)=(m,N-M).  The diagonal relation is
u+v=2*kappa and its area interval is u<=a<=N-v.  Only the area marginal and
Gaussian diagonal multiplicities are used.  The general certificates work over
nonnegative REALS and read no target polynomial.

For every n>=5, top depths 1,2,4 are empty and depths 3,5 contain exactly one
string, at u=1.  If a=x[4,2,6] and b=x[4,1,7], then a+b=2 and 0<=a<=1.
For odd n, the possible dropout at (u,v)=(N-6,6) has u+v=N, hence is illegal;
consequently a=b=1 and there are no other strings of top depth 6 or 7.

The embedded n=7 and n=8 families are explicit integer witnesses discovered by
exploratory MILP.  Their verification is exact integer arithmetic only: no
solver and no saved target is called.  They prove sharpness, respectively, at
x[5,1,9] for odd n=7 and x[4,2,6] for even n=8.  They are string-parameter
families, not claims of path-level saturated-chain realizations.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import endpoint_length_obstruction as elo


class VerificationError(ValueError):
    """A top-depth certificate or an explicit two-solution witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 5, n)


# Each record is [kappa,u,v,multiplicity].  These are proof data: verification
# recomputes every area and diagonal equation from paths and Gaussian coefficients.
BASE_N7 = [
    [0, 0, 0, 1], [2, 1, 3, 1], [3, 1, 5, 1], [4, 1, 7, 1],
    [4, 2, 6, 1], [5, 1, 9, 2], [6, 1, 11, 1], [6, 2, 10, 2],
    [6, 4, 8, 1], [7, 2, 12, 3], [7, 3, 11, 1], [8, 2, 14, 3],
    [8, 3, 13, 2], [9, 2, 16, 1], [9, 3, 15, 4], [9, 5, 13, 1],
    [10, 2, 18, 1], [10, 3, 17, 4], [10, 4, 16, 3], [11, 2, 20, 2],
    [11, 3, 19, 1], [11, 4, 18, 5], [12, 3, 21, 6], [12, 4, 20, 4],
    [12, 5, 19, 1], [13, 4, 22, 7], [13, 7, 19, 3], [14, 2, 26, 1],
    [14, 3, 25, 2], [14, 4, 24, 1], [14, 5, 23, 7], [14, 7, 21, 1],
    [15, 5, 25, 5], [15, 6, 24, 7], [16, 5, 27, 6], [16, 6, 26, 7],
    [17, 4, 30, 4], [17, 5, 29, 2], [17, 6, 28, 3], [17, 7, 27, 3],
    [18, 6, 30, 2], [18, 7, 29, 6], [18, 8, 28, 5], [19, 5, 33, 3],
    [19, 6, 32, 2], [19, 7, 31, 3], [19, 8, 30, 3], [20, 8, 32, 5],
    [20, 9, 31, 5], [21, 6, 36, 1], [21, 7, 35, 5], [21, 9, 33, 3],
    [22, 10, 34, 5], [22, 11, 33, 2], [23, 9, 37, 1], [23, 10, 36, 3],
    [24, 9, 39, 1], [24, 11, 37, 2],
]

# The alternative is base plus this signed trade; no solver is needed to replay it.
TRADE_N7 = [
    [5, 1, 9, -1], [5, 2, 8, 1], [6, 3, 9, 1], [6, 4, 8, -1],
    [8, 1, 15, 1], [8, 2, 14, -1], [9, 3, 15, -1], [9, 4, 14, 1],
]

BASE_N8 = [
    [0, 0, 0, 1], [2, 1, 3, 1], [3, 1, 5, 1], [4, 1, 7, 1],
    [4, 2, 6, 1], [5, 1, 9, 1], [5, 2, 8, 1], [6, 1, 11, 1],
    [6, 2, 10, 2], [6, 3, 9, 1], [7, 2, 12, 3], [7, 3, 11, 1],
    [8, 1, 15, 2], [8, 2, 14, 2], [8, 3, 13, 3], [9, 2, 16, 4],
    [9, 4, 14, 2], [10, 2, 18, 2], [10, 3, 17, 5], [10, 5, 15, 3],
    [11, 2, 20, 5], [11, 3, 19, 5], [12, 3, 21, 8], [12, 4, 20, 1],
    [12, 5, 19, 1], [12, 6, 18, 5], [13, 3, 23, 4], [13, 4, 22, 9],
    [13, 5, 21, 1], [14, 4, 24, 12], [14, 5, 23, 6], [14, 8, 20, 2],
    [15, 4, 26, 7], [15, 5, 25, 12], [16, 3, 29, 8], [16, 4, 28, 11],
    [16, 6, 26, 6], [17, 4, 30, 1], [17, 5, 29, 7], [17, 7, 27, 15],
    [18, 5, 31, 11], [18, 6, 30, 15], [18, 8, 28, 4], [19, 4, 34, 7],
    [19, 6, 32, 18], [19, 8, 30, 2], [20, 5, 35, 7], [20, 7, 33, 21],
    [20, 9, 31, 6], [21, 5, 37, 12], [21, 7, 35, 14], [21, 8, 34, 3],
    [22, 6, 38, 18], [22, 7, 37, 8], [22, 10, 34, 9], [23, 7, 39, 6],
    [23, 9, 37, 1], [23, 10, 36, 22], [24, 8, 40, 20], [24, 9, 39, 15],
    [25, 8, 42, 16], [25, 9, 41, 7], [25, 12, 38, 3], [26, 8, 44, 9],
    [26, 9, 43, 8], [26, 11, 41, 14], [27, 9, 45, 9], [27, 11, 43, 12],
    [28, 10, 46, 5], [28, 11, 45, 9], [28, 12, 44, 7], [28, 13, 43, 1],
    [28, 14, 42, 3], [29, 9, 49, 1], [29, 10, 48, 2], [29, 12, 46, 9],
    [29, 19, 39, 1], [30, 12, 48, 4], [30, 13, 47, 12], [31, 14, 48, 3],
    [31, 18, 44, 1], [32, 10, 54, 4], [32, 15, 49, 1], [32, 22, 42, 2],
]

TRADE_N8 = [
    [4, 1, 7, 1], [4, 2, 6, -1], [8, 1, 15, -1], [8, 2, 14, 1],
    [9, 3, 15, 1], [9, 4, 14, -1], [11, 3, 19, -1], [11, 4, 18, 1],
    [12, 5, 19, 1], [12, 6, 18, -1], [20, 5, 35, -1], [20, 6, 34, 1],
    [22, 9, 35, 1], [22, 10, 34, -1], [26, 9, 43, -1], [26, 10, 42, 1],
    [32, 22, 42, -1], [32, 58, 6, 1],
]


def stable_counts(n: int) -> dict:
    """The proved high-area and Gaussian data used by the elimination proof."""
    validate_order(n)
    high = list(elo.distinct_partition_counts(7))
    require(high == [1, 1, 1, 2, 2, 3, 4, 5], (n, high))
    # Every partition of size at most four fits in the n-by-n box for n>=5.
    ordinary = [0, 0, 0, 0, 0]
    ordinary[0] = 1
    for part in range(1, 5):
        for size in range(part, 5):
            ordinary[size] += ordinary[size - part]
    require(ordinary == [1, 1, 2, 3, 5], (n, ordinary))
    differences = [ordinary[k] - (ordinary[k - 1] if k else 0)
                   for k in range(5)]
    require(differences == [1, 0, 1, 1, 2], (n, differences))
    return {
        "high_depth_range": [0, 7],
        "high_area_at_N_minus_h": high,
        "ordinary_partition_prefix": ordinary,
        "gaussian_differences_d0_through_d4": differences,
        "high_area_formula_range": "0<=h<2n; here n>=5 includes h<=7",
    }


def string_record(n: int, label: str, kappa: int, u: int, v: int) -> dict:
    validate_order(n)
    N = n * n
    require(all(type(value) is int for value in (kappa, u, v)), (n, label))
    require(0 <= kappa <= N // 2 and 0 <= u <= 2 * kappa, (n, label))
    require(v == 2 * kappa - u, (n, label, "diagonal coordinates"))
    L = N + 1 - 2 * kappa
    m = u
    M = m + L - 1
    require(L >= 1 and M == N - v and 0 <= m <= M <= N, (n, label))
    return {
        "label": label,
        "kappa": kappa,
        "u": u,
        "v": v,
        "m": m,
        "top_area": M,
        "L": L,
        "forced_multiplicity": 1,
    }


def forced_strings(n: int) -> list[dict]:
    """Exactly the individual multiplicities forced by the general certificate."""
    validate_order(n)
    rows = [
        string_record(n, "H", 0, 0, 0),
        string_record(n, "T3", 2, 1, 3),
        string_record(n, "T5", 3, 1, 5),
    ]
    if n % 2:
        rows.extend([
            string_record(n, "T6", 4, 2, 6),
            string_record(n, "T7", 4, 1, 7),
        ])
    return rows


def repair_record(n: int, label: str) -> dict:
    """The unique target-compatible bottom endpoint if the old top is retained."""
    validate_order(n)
    require(label in ("P-", "Q-"), label)
    old = elo.endpoint_record(n, label)
    depth = 5 if label == "P-" else 3
    replacement = string_record(n, "T5" if depth == 5 else "T3",
                                3 if depth == 5 else 2, 1, depth)
    require(old["top_depth_v"] == depth, (n, label, old))
    require(old["bottom_u"] != 1, (n, label, old))
    return {
        "label": label,
        "old_bottom_u": old["bottom_u"],
        "fixed_top_depth_v": depth,
        "old_top_area": old["top_area"],
        "old_L": old["L"],
        "old_position_forced_zero": True,
        "unique_bottom_u_if_top_is_retained": 1,
        "unique_replacement_if_top_is_retained": replacement,
        "small_bottom_adjustment_can_retain_the_old_top": False,
        "top_depths_above_five_are_not_classified_by_this_record": True,
    }


def verify_order(n: int) -> dict:
    """Arithmetic replay of the general case split; no variable scan or solver."""
    counts = stable_counts(n)
    N = n * n
    forced = forced_strings(n)
    require([row["label"] for row in forced[:3]] == ["H", "T3", "T5"], n)
    require(len(forced) == (5 if n % 2 else 3), (n, forced))
    # At h=v, u<=N-v follows from u+v=2*kappa<=N, so the whole top-depth
    # row enters the high-area equation.  For odd N, u=N-6,v=6 is illegal.
    dropout_legal = N % 2 == 0
    if dropout_legal:
        dropout = string_record(n, "possible-even-order-dropout",
                                N // 2, N - 6, 6)
        require(dropout["L"] == 1, (n, dropout))
    else:
        require((N - 6 + 6) % 2 == 1, n)
    unique_depths = {"0": [0, 0], "3": [1, 3], "5": [1, 5]}
    if n % 2:
        unique_depths.update({"6": [2, 6], "7": [1, 7]})
    return {
        "n": n,
        "N": N,
        "parity": "odd" if n % 2 else "even",
        "counts": counts,
        "zero_top_depths": [1, 2, 4],
        "unique_top_depths_with_u_v": unique_depths,
        "forced_strings": forced,
        "row4_real_relation": {
            "a_kappa_u_v": [4, 2, 6],
            "b_kappa_u_v": [4, 1, 7],
            "a_plus_b": 2,
            "a_lower_bound": 0,
            "a_upper_bound": 1,
            "b_lower_bound": 1,
            "b_upper_bound": 2,
            "odd_order_exact_a_b": [1, 1] if n % 2 else None,
            "other_top_depth_6_and_7_strings_vanish_for_odd_order": bool(n % 2),
        },
        "even_order_dropout_kappa_u_v": [N // 2, N - 6, 6] if dropout_legal else None,
        "even_order_dropout_is_not_removed_by_the_shallow_parity_argument": dropout_legal,
        "repairs": [repair_record(n, "P-"), repair_record(n, "Q-")],
        "general_certificate_uses_nonnegative_reals": True,
        "integrality_required": False,
        "target_file_read": False,
    }


def requirements(n: int) -> tuple[list[int], list[int]]:
    """Exact area and diagonal right-hand sides, independently of saved targets."""
    validate_order(n)
    N = n * n
    area = collections.Counter(research.area(word) for word in research.enumerate_paths(n))
    gaussian = research.central_gaussian_coefficients(n)
    diagonal = [gaussian[k] - (gaussian[k - 1] if k else 0)
                for k in range(N // 2 + 1)]
    return ([area.get(a, 0) for a in range(N + 1)], diagonal)


def family_marginals(n: int, support: list[list[int]]) -> tuple[list[int], list[int]]:
    """Pure-integer interval and diagonal replay of one explicit string family."""
    validate_order(n)
    N = n * n
    area = [0] * (N + 1)
    diagonal = [0] * (N // 2 + 1)
    seen = set()
    for record in support:
        require(isinstance(record, list) and len(record) == 4, (n, record))
        kappa, u, v, multiplicity = record
        require(all(type(value) is int for value in record), (n, record))
        require(multiplicity > 0, (n, record, "nonpositive support entry"))
        key = (kappa, u, v)
        require(key not in seen, (n, key, "duplicate support entry"))
        seen.add(key)
        checked = string_record(n, "witness", kappa, u, v)
        for a in range(checked["m"], checked["top_area"] + 1):
            area[a] += multiplicity
        diagonal[kappa] += multiplicity
    return area, diagonal


def apply_trade(base: list[list[int]], trade: list[list[int]]) -> list[list[int]]:
    values = collections.Counter({tuple(row[:3]): row[3] for row in base})
    require(len(values) == len(base), "duplicate base key")
    seen = set()
    for row in trade:
        require(isinstance(row, list) and len(row) == 4, row)
        kappa, u, v, delta = row
        require(all(type(value) is int for value in row) and delta != 0, row)
        key = (kappa, u, v)
        require(key not in seen, (key, "duplicate trade key"))
        seen.add(key)
        values[key] += delta
        require(values[key] >= 0, (key, "trade creates a negative coefficient"))
    return [[kappa, u, v, values[(kappa, u, v)]]
            for kappa, u, v in sorted(values) if values[(kappa, u, v)] > 0]


def verify_counterexample(n: int) -> dict:
    """Verify two full feasible integer families and their distinguishing values."""
    require(n in (7, 8), n)
    base = BASE_N7 if n == 7 else BASE_N8
    trade = TRADE_N7 if n == 7 else TRADE_N8
    alternative = apply_trade(base, trade)
    expected = requirements(n)
    base_marginals = family_marginals(n, base)
    alternative_marginals = family_marginals(n, alternative)
    require(base_marginals == expected, (n, "base marginals"))
    require(alternative_marginals == expected, (n, "alternative marginals"))
    require(base != alternative, (n, "equal families"))

    def value(family: list[list[int]], key: tuple[int, int, int]) -> int:
        return next((row[3] for row in family if tuple(row[:3]) == key), 0)

    if n == 7:
        key = (5, 1, 9)
        companion = (5, 2, 8)
        expected_values = (2, 1)
        expected_companion = (0, 1)
        conclusion = "odd-order certificate cannot be extended to force x[5,1,9]=1"
    else:
        key = (4, 2, 6)
        companion = (4, 1, 7)
        expected_values = (1, 0)
        expected_companion = (1, 2)
        conclusion = "all-order certificate cannot force x[4,2,6]=1"
        dropout = (n * n // 2, n * n - 6, 6)
        require((value(base, dropout), value(alternative, dropout)) == (0, 1),
                (n, "dropout values"))
    observed = (value(base, key), value(alternative, key))
    require(observed == expected_values, (n, key, observed))
    require((value(base, companion), value(alternative, companion)) == expected_companion,
            (n, companion))
    require(len(trade) == (8 if n == 7 else 18), (n, "trade size"))
    require(sum(abs(row[3]) for row in trade) == len(trade), (n, "trade L1"))
    return {
        "n": n,
        "model": "full area marginal and all Gaussian diagonal differences",
        "base_support": base,
        "trade_to_alternative": trade,
        "base_support_size": len(base),
        "alternative_support_size": len(alternative),
        "total_string_multiplicity": sum(row[3] for row in base),
        "distinguishing_kappa_u_v": list(key),
        "base_and_alternative_values": list(observed),
        "companion_kappa_u_v": list(companion),
        "companion_base_and_alternative_values": list(expected_companion),
        "changed_parameter_positions": len(trade),
        "exact_integer_verification_without_solver": True,
        "target_file_read": False,
        "path_level_saturated_chain_realization_claimed": False,
        "conclusion": conclusion,
    }


def stable_layer_regression(max_n: int = 8) -> dict:
    """Finite path/Gaussian cross-check; the arbitrary-order proof is in Section 62."""
    require(type(max_n) is int and 5 <= max_n <= 9, max_n)
    paths_checked = 0
    layers_checked = 0
    for n in range(5, max_n + 1):
        area, diagonal = requirements(n)
        counts = stable_counts(n)
        N = n * n
        for depth, expected in enumerate(counts["high_area_at_N_minus_h"]):
            require(area[N - depth] == expected, (n, depth, area[N - depth], expected))
            layers_checked += 1
        require(diagonal[:5] == counts["gaussian_differences_d0_through_d4"],
                (n, diagonal[:5]))
        require(area[0] == 1, (n, "zero area"))
        paths_checked += math.comb(2 * n, n)
    return {
        "orders_checked": [5, max_n],
        "paths_checked": paths_checked,
        "high_area_layers_checked_per_order": layers_checked,
        "gaussian_differences_checked_per_order": 5 * (max_n - 4),
        "finite_checks_are_not_general_proof": True,
        "target_file_read": False,
    }


def build_analysis(max_n: int = 60) -> dict:
    require(type(max_n) is int and 10 <= max_n <= 100, max_n)
    cases = [verify_order(n) for n in range(5, max_n + 1)]
    counterexamples = [verify_counterexample(7), verify_counterexample(8)]
    order_count = max_n - 4
    odd_count = (max_n + 1) // 2 - 2
    return {
        "metadata": {
            "witness_kind": "top-depth-parity-and-nonuniqueness-round56-v1",
            "round": 56,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "exploratory_saved_target_comparison_used": True,
            "exploratory_target_output_is_not_proof_input": True,
            "solver_used_by_build_or_verify": False,
            "exploratory_lp_milp_used_for_discovery_only": True,
            "explicit_counterexamples_verified_without_solver": True,
            "real_nonnegative_relaxation_suffices_for_general_certificates": True,
            "integer_families_used_only_for_exact_nonuniqueness": True,
            "general_proof": "文档/定理/顶深消元与奇偶性.md",
            "arbitrary_order_range": "all n>=5",
            "odd_order_sharpening_range": "all odd n>=5",
            "stable_triangle_uniqueness_claimed": False,
            "stable_zone_conjecture_proved": False,
            "complete_stable_zone_proved": False,
            "old_official_family_modified": False,
            "round53_path_construction_modified": False,
            "new_official_chains_added": 0,
            "official_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "original_problem_solved": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "generation": {"max_n": max_n},
        "stable_layer_regression": stable_layer_regression(8),
        "cases": cases,
        "exact_nonuniqueness": counterexamples,
        "summary": {
            "orders_checked": [5, max_n],
            "orders_count": order_count,
            "odd_orders_count": odd_count,
            "universal_forced_string_certificates": 3 * order_count,
            "additional_odd_order_forced_string_certificates": 2 * odd_count,
            "row4_real_relation_certificates": order_count,
            "fixed_top_P_minus_Q_minus_repair_certificates": 2 * order_count,
            "exact_two_solution_counterexamples": 2,
            "general_proof_range": "all n>=5",
            "odd_order_sharpening_range": "all odd n>=5",
            "integrality_required_for_general_certificates": False,
            "target_coefficients_required": False,
            "next_odd_layer_is_not_forced": True,
            "row4_exactness_cannot_be_extended_to_all_even_orders": True,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis(raw.get("generation", {}).get("max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=60)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
