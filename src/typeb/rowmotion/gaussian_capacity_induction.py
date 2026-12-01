#!/usr/bin/env python3
"""Round 54: arbitrary-order Gaussian capacities for the augmented cover.

Let R(a,b)=[a+b choose a]_q and let D(a,b;k) be its consecutive coefficient
difference at rank k.  q-Pascal gives

  D(n,n;k)=D(n,n-1;k)+D(n-1,n-1;k-n)+D(n,n-2;k-2*n).

Iterating this identity at k=beta_n-s, beta_n=n(n-1)/2, harvests two strictly
positive differences per step.  Sylvester's unimodality theorem and Dhand's
strict-difference theorem (Discrete Math. 335 (2014), Theorem 1.1) are cited
external mathematical inputs.  Finite coefficient computations are exact base
cases and regressions, not substitutes for the arbitrary-order proof.

The construction and this witness never read target coefficients.  Capacity is
only a necessary diagonal condition, not full target-string compatibility.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from functools import lru_cache
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import external_integral_augmentation as eia


class VerificationError(ValueError):
    """A Gaussian identity, capacity certificate, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_digest(records: object) -> str:
    text = json.dumps(records, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 5, n)


def triangular(r: int) -> int:
    require(type(r) is int and r >= 0, r)
    return r * (r + 1) // 2


def beta(n: int) -> int:
    validate_order(n)
    return n * (n - 1) // 2


def alpha(n: int) -> int:
    """The isolated start rank of the augmented A*C3 path."""
    return beta(n) - n + 2


@lru_cache(maxsize=None)
def rectangle_coefficients(a: int, b: int) -> tuple[int, ...]:
    """Coefficients of R(a,b), computed by q-Pascal with zero extensions."""
    require(type(a) is int and type(b) is int and a >= 0 and b >= 0, (a, b))
    if a == 0 or b == 0:
        return (1,)
    left = rectangle_coefficients(a - 1, b)
    right = rectangle_coefficients(a, b - 1)
    out = [0] * (a * b + 1)
    for i, value in enumerate(left):
        out[i] += value
    for i, value in enumerate(right):
        out[i + a] += value
    return tuple(out)


def coefficient(a: int, b: int, k: int) -> int:
    require(type(k) is int, (a, b, k))
    if k < 0 or k > a * b:
        return 0
    return rectangle_coefficients(a, b)[k]


def difference(a: int, b: int, k: int) -> int:
    return coefficient(a, b, k) - coefficient(a, b, k - 1)


def square_difference(n: int, k: int) -> int:
    coefficients = research.central_gaussian_coefficients(n)
    value = coefficients[k] if 0 <= k <= n * n else 0
    previous = coefficients[k - 1] if 0 <= k - 1 <= n * n and k - 1 >= 0 else 0
    return value - previous


def binary_rectangle_coefficients(a: int, b: int) -> tuple[int, ...]:
    """Independent inversion enumeration on binary words, for small base cases."""
    require(type(a) is int and type(b) is int and 0 <= a and 0 <= b and a + b <= 13,
            (a, b))
    out = [0] * (a * b + 1)
    for north_positions in itertools.combinations(range(a + b), a):
        north = set(north_positions)
        rank = 0
        north_seen = 0
        for position in range(a + b):
            if position in north:
                north_seen += 1
            else:
                rank += north_seen
        out[rank] += 1
    return tuple(out)


def verify_combinatorial_pascal(max_n: int = 6) -> dict:
    """Cross-check the two q-Pascal uses against independent word enumeration."""
    require(type(max_n) is int and 2 <= max_n <= 6, max_n)
    identities = 0
    coefficients_checked = 0
    for n in range(2, max_n + 1):
        rectangles = [(n, n), (n, n - 1), (n - 1, n - 1), (n, n - 2)]
        independent = {pair: binary_rectangle_coefficients(*pair) for pair in rectangles}
        for pair, values in independent.items():
            require(rectangle_coefficients(*pair) == values, (n, pair, "q-Pascal mismatch"))
            coefficients_checked += len(values)
        G, H, previous, B = (independent[pair] for pair in rectangles)
        require(len(G) == n * n + 1 and len(H) == n * (n - 1) + 1,
                (n, "polynomial degrees"))
        for k in range(n * n + 1):
            h = H[k] if k < len(H) else 0
            h_shift = H[k - n] if 0 <= k - n < len(H) else 0
            require(G[k] == h + h_shift, (n, k, "G=(1+q^n)H"))
        for k in range(n * (n - 1) + 1):
            old = previous[k] if k < len(previous) else 0
            shifted = B[k - n] if 0 <= k - n < len(B) else 0
            require(H[k] == old + shifted, (n, k, "H=G_previous+q^n B"))
        identities += 2 * (n * n + 1 + n * (n - 1) + 1)
    return {
        "orders_checked": [2, max_n],
        "polynomial_identity_coefficients_checked": identities,
        "rectangle_coefficients_checked": coefficients_checked,
        "method": "independent balanced-binary-word inversion enumeration",
        "finite_checks_are_not_general_proof": True,
    }


def verify_difference_recurrence(max_n: int = 30) -> dict:
    """Regression for the exact three-term difference recurrence."""
    require(type(max_n) is int and 2 <= max_n <= 60, max_n)
    checks = 0
    for n in range(2, max_n + 1):
        for k in range(n * n + 1):
            actual = difference(n, n, k)
            expected = (difference(n, n - 1, k)
                        + difference(n - 1, n - 1, k - n)
                        + difference(n, n - 2, k - 2 * n))
            require(actual == expected, (n, k, actual, expected))
            checks += 1
    return {
        "orders_checked": [2, max_n],
        "difference_identities_checked": checks,
        "identity": "D(n,n;k)=D(n,n-1;k)+D(n-1,n-1;k-n)+D(n,n-2;k-2n)",
        "finite_checks_are_not_general_proof": True,
    }


def ceil_sqrt(value: int) -> int:
    require(type(value) is int and value > 0, value)
    return math.isqrt(value - 1) + 1


def cutoff(n: int) -> int:
    """A nonminimal but uniform cutoff used in the arbitrary-order induction."""
    require(type(n) is int and n >= 15, n)
    return max(10, ceil_sqrt(2 * n + 6) + 2)


def induction_certificate(n: int, include_actual: bool = True) -> dict:
    """Arithmetic certificate for d_beta>=n-3 when n>=15.

    At current r, put s=n-r.  The H-rank is T_r-n and the B-rank is
    T_(r-2)-1-n.  Dhand's d=1 theorem applies to both throughout r=m,...,n.
    The final G(m-1) difference is nonnegative by ordinary unimodality.
    """
    require(type(n) is int and n >= 15, n)
    m = cutoff(n)
    steps = n - m + 1
    require(10 <= m <= n, (n, m, "cutoff range"))
    require(triangular(m - 2) >= n + 3, (n, m, "triangular cutoff"))
    # The displayed square-root cutoff and n>=15 imply this; check exactly.
    require(2 * steps >= n - 3, (n, m, "linear bound"))
    require(triangular(m - 1) - n >= 0, (n, m, "negative remainder rank"))
    require(triangular(m - 1) - n <= (m - 1) * (m - 2) // 2,
            (n, m, "remainder beyond the lower half"))

    steps_records = []
    for r in range(n, m - 1, -1):
        h_rank = triangular(r) - n
        b_rank = triangular(r - 2) - 1 - n
        require(2 <= h_rank <= r * (r - 1) // 2, (n, r, "H rank", h_rank))
        require(2 <= b_rank <= r * (r - 2) // 2, (n, r, "B rank", b_rank))
        require(r >= 10 and r - 2 >= 8, (n, r, "Dhand side bounds"))
        steps_records.append({"r": r, "s": n - r, "H_rank": h_rank, "B_rank": b_rank})
    actual = square_difference(n, beta(n)) if include_actual else None
    if actual is not None:
        require(actual >= 2 * steps >= n - 3, (n, actual, 2 * steps, n - 3))
    return {
        "n": n,
        "beta": beta(n),
        "cutoff_m": m,
        "iteration_steps": steps,
        "triangular_cutoff_lhs": triangular(m - 2),
        "triangular_cutoff_rhs": n + 3,
        "proved_harvested_lower_bound": 2 * steps,
        "required_lower_bound": n - 3,
        "remainder_rectangle": [m - 1, m - 1],
        "remainder_rank": triangular(m - 1) - n,
        "remainder_dropped_by_unimodality": True,
        "strict_dhand_d": 1,
        "strict_difference_side_minimum": 8,
        "all_H_and_B_rank_hypotheses_verified": True,
        "steps_records": steps_records,
        "actual_d_beta": actual,
        "actual_regression_is_not_the_general_proof": True,
    }


def rank_records(n: int) -> list[dict]:
    """Apply the capacity theorem to the frozen Round-53 rank groups."""
    validate_order(n)
    owners = eia.expected_rank_owners(n)
    coefficients = research.central_gaussian_coefficients(n)
    rows = []
    for kappa, labels in sorted(owners.items()):
        capacity = coefficients[kappa] - (coefficients[kappa - 1] if kappa else 0)
        rows.append({
            "kappa": kappa,
            "labels": labels,
            "demand": len(labels),
            "capacity": capacity,
            "compatible": len(labels) <= capacity,
        })
    require(sum(row["demand"] for row in rows) == 2 * n - 3, (n, "path demand total"))
    return rows


def exact_case(n: int) -> dict:
    rows = rank_records(n)
    b = beta(n)
    by_rank = {int(row["kappa"]): row for row in rows}
    u_max = (n - 1) // 2
    upper = [by_rank[b + u] for u in range(1, u_max + 1)]
    excess = [{"kappa": row["kappa"], "labels": row["labels"],
               "demand": row["demand"], "capacity": row["capacity"],
               "excess": row["demand"] - row["capacity"]}
              for row in rows if not row["compatible"]]
    return {
        "n": n,
        "beta": b,
        "alpha": alpha(n),
        "d_alpha": by_rank[alpha(n)]["capacity"],
        "d_beta": by_rank[b]["capacity"],
        "main_rank_demand": n - 3,
        "minimum_upper_capacity": min(int(row["capacity"]) for row in upper),
        "all_upper_demands_at_most": 2,
        "rank_records": rows,
        "excess": excess,
        "residual_diagonal_compatible": not excess,
        "target_file_read": False,
    }


def verify_demand_two_theorem(n: int) -> dict:
    """Dhand d=2 applies to every non-H, non-main shared rank for n>=16."""
    require(type(n) is int and n >= 16, n)
    b = beta(n)
    checked = []
    for row in rank_records(n):
        kappa = int(row["kappa"])
        if kappa in (0, b):
            continue
        require(4 <= kappa <= n * n // 2, (n, kappa, "Dhand d=2 rank range"))
        require(n >= 8 * 2, (n, "Dhand d=2 side range"))
        require(int(row["capacity"]) >= 2, (n, kappa, "actual regression"))
        checked.append(kappa)
    require(alpha(n) in checked and b + 1 in checked, (n, "missing capacity rank"))
    return {
        "n": n,
        "strict_dhand_d": 2,
        "rectangle_sides": [n, n],
        "minimum_side_required": 16,
        "checked_nonmain_ranks": checked,
        "all_have_capacity_at_least_two_by_theorem": True,
        "actual_values_are_regression_only": True,
    }


def build_analysis(max_n: int = 60) -> dict:
    require(type(max_n) is int and 16 <= max_n <= 80, max_n)
    cases = [exact_case(n) for n in range(5, max_n + 1)]
    require([row["n"] for row in cases if not row["residual_diagonal_compatible"]] == [5, 6],
            "unexpected low-order obstruction set")
    for row in cases:
        require(row["d_beta"] >= row["main_rank_demand"],
                (row["n"], "main rank actual lower bound"))
        if 7 <= row["n"] <= 15:
            require(row["d_alpha"] >= 1 and row["minimum_upper_capacity"] >= 2,
                    (row["n"], "exact nonmain base"))
    induction = [induction_certificate(n, include_actual=False)
                 for n in range(15, max_n + 1)]
    demand_two = [verify_demand_two_theorem(n) for n in range(16, max_n + 1)]
    return {
        "metadata": {
            "witness_kind": "gaussian-capacity-induction-round54-v1",
            "round": 54,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "matching_enumeration_used": False,
            "old_official_family_modified": False,
            "round53_path_construction_modified": False,
            "general_proof": "文档/定理/高斯容量的差分归纳.md",
            "external_theorem_sylvester_unimodality": True,
            "external_theorem_dhand_2014_theorem_1_1": True,
            "external_theorem_reference": "Vivek Dhand, Discrete Mathematics 335 (2014), 20--24, arXiv:1402.1199",
            "arbitrary_order_main_rank_lower_bound": "d_beta>=n-3 for all n>=5",
            "arbitrary_order_augmented_cover_capacity_proved_for_n_at_least": 7,
            "exact_residual_obstruction_orders": [5, 6],
            "gaussian_capacity_implies_full_target_compatibility": False,
            "postconstruction_saved_target_audit_in_this_witness": False,
            "complete_E_n_cover": False,
            "new_official_chains_added": 0,
            "official_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "generation": {"max_n": max_n},
        "combinatorial_pascal_regression": verify_combinatorial_pascal(6),
        "difference_recurrence_regression": verify_difference_recurrence(30),
        "exact_cases": cases,
        "main_rank_induction_certificates": induction,
        "demand_two_theorem_regression": demand_two,
        "summary": {
            "orders_checked": [5, max_n],
            "orders_count": max_n - 4,
            "capacity_groups_checked": sum(len(row["rank_records"]) for row in cases),
            "main_rank_lower_bound_passed_everywhere": True,
            "residual_obstruction_orders": [5, 6],
            "residual_passing_orders": [7, max_n],
            "all_orders_from_7_through_max_n_pass": True,
            "arbitrary_order_proof_range": "all n>=5 for main rank; all n>=7 for the whole augmented family",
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
