#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 017."""
from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
import json
import math
from pathlib import Path
import sys


def require(condition, message) -> None:
    if not condition:
        raise RuntimeError(message)


def fibonacci(maximum: int) -> list[int]:
    values = [1, 1]
    while len(values) <= maximum:
        values.append(values[-1] + values[-2])
    return values[:maximum + 1]


def type_dominates(m: int, d: int, r: int) -> bool:
    weights = fibonacci(d)
    return math.comb(r, m) >= weights[d] * math.comb(r, m - d)


def uniform_dominates(m: int, r: int) -> bool:
    weights = fibonacci(m)
    periodic = math.comb(r, m)
    return all(weights[d] * math.comb(r, m - d) <= periodic
               for d in range(1, m + 1))


def golden_upper(m: int) -> int:
    k = math.isqrt(5 * m * m) + 1
    return (3 * m + k + 1) // 2


def first_d2(m: int) -> int:
    # Independent direct positive-root replay; no binary-search code reused.
    discriminant = 8 * m * m - 8 * m + 1
    s = max(0, (math.isqrt(discriminant) - 3) // 2 - 1)
    while (s + 2) * (s + 1) < 2 * m * (m - 1):
        s += 1
    while s > 0 and (s + 1) * s >= 2 * m * (m - 1):
        s -= 1
    return m + s


def first_uniform(m: int) -> int:
    low, high = m - 1, golden_upper(m)
    require(uniform_dominates(m, high), (m, high))
    while high - low > 1:
        middle = (low + high) // 2
        if uniform_dominates(m, middle):
            high = middle
        else:
            low = middle
    return high


def fixed_audit() -> dict:
    d1_checks = d2_checks = 0
    rows = []
    for m in range(1, 81):
        r = 2 * m - 1
        require(type_dominates(m, 1, r), (m, r))
        if m >= 2:
            require(not type_dominates(m, 1, r - 1), (m, r, "d1 minimal"))
        d1_checks += 1
        if m == 1:
            continue
        rank = first_d2(m)
        at = (rank - m + 2) * (rank - m + 1) - 2 * m * (m - 1)
        previous = ((rank - m + 1) * (rank - m) - 2 * m * (m - 1)
                    if rank > m else None)
        require(at >= 0 and (previous is None or previous < 0), (m, rank))
        require(type_dominates(m, 2, rank) and
                (rank == m or not type_dominates(m, 2, rank - 1)), (m, rank, "direct"))
        d2_checks += 1
        if m <= 6:
            rows.append({"core_count": m, "first_d2_rank": rank,
                         "quadratic_at_rank": at,
                         "quadratic_at_previous_rank": previous})
    require((d1_checks, d2_checks) == (80, 79), "fixed counts")
    return {
        "maximum_core_count": 80,
        "exact_d1_rank_checks": d1_checks,
        "exact_d2_quadratic_rank_checks": d2_checks,
        "d1_exact_law": "R_1(m)=2*m-1",
        "d2_constant_term": "c_2=-(3+sqrt(2))/2",
        "d2_rank_discriminant": "8*m^2-8*m+1 for s=r-m",
        "small_d2_rows": rows,
        "violations": 0,
        "finite_audits_are_not_the_general_constant_term_proof": True,
    }


def completion(b: Fraction, k: Fraction, t: Fraction) -> None:
    coefficient = (b + 1) / (2 * b)
    center = k / (b + 1)
    require(-coefficient * t ** 2 + k * t / b ==
            k ** 2 / (2 * b * (b + 1)) - coefficient * (t - center) ** 2,
            (b, k, t))


def square_rank(n: int, p: int, q: int) -> int:
    require(n * p % q == 0, (n, p, q))
    m = n * n
    integer_offset = n * p // q
    # Independently check the integer floor by exact inequalities.
    a = 3 * m - 2 * integer_offset
    root_floor = math.isqrt(5 * m * m)
    candidate = (a + root_floor) // 2
    # For candidate y, floor((a+m*sqrt(5))/2)=y is equivalent to
    # 2y-a <= m*sqrt(5) < 2y+2-a, with signs handled explicitly.
    left = 2 * candidate - a
    right = left + 2
    require(left >= 0 and left * left <= 5 * m * m, (n, p, q, "left"))
    require(right < 0 or 5 * m * m < right * right, (n, p, q, "right"))
    return candidate


def numeric_bracket() -> None:
    with localcontext() as context:
        context.prec = 60
        five = Decimal(5)
        root5 = five.sqrt()
        b = (1 + root5) / 2
        h = b / root5
        eta = -h.ln()
        coefficient = (2 * b * (b + 1) * eta).sqrt()
        scale = coefficient / (b + 1)
        require(Decimal(3) / 2 < coefficient < Decimal(9) / 5, coefficient)
        require(str(coefficient).startswith("1.655535078933022"), coefficient)
        require(str(scale).startswith("0.632358130584"), scale)


def drift_audit() -> dict:
    completion_checks = 0
    for b in (Fraction(1), Fraction(3, 2), Fraction(2)):
        for k in (Fraction(1, 2), Fraction(1), Fraction(2)):
            center = k / (b + 1)
            for t in (Fraction(0), Fraction(1, 3), Fraction(1), center):
                completion(b, k, t)
                completion_checks += 1
    require(completion_checks == 36, completion_checks)
    numeric_bracket()

    first_rows = [{"core_count": m, "first_uniform_rank": first_uniform(m)}
                  for m in (25, 100, 225)]
    require([(row["core_count"], row["first_uniform_rank"]) for row in first_rows] ==
            [(25, 59), (100, 246), (225, 565)], first_rows)

    rows = []
    for n in (10, 20, 30):
        m = n * n
        low = square_rank(n, 3, 2)
        high = square_rank(n, 9, 5)
        require(uniform_dominates(m, low), (m, low))
        weights = fibonacci(m)
        periodic = math.comb(high, m)
        failures = [d for d in range(1, m + 1)
                    if weights[d] * math.comb(high, m - d) > periodic]
        require(failures, (m, high))
        rows.append({
            "core_count": m, "sqrt_core_count": n,
            "rank_at_K_3_over_2": low,
            "dominates_at_K_3_over_2": True,
            "rank_at_K_9_over_5": high,
            "failure_type_count_at_K_9_over_5": len(failures),
            "smallest_failure_type_at_K_9_over_5": failures[0],
        })
    return {
        "exact_quadratic_completion_checks": completion_checks,
        "exact_first_rank_replays": first_rows,
        "directed_square_offset_rows": rows,
        "K_3_over_2_is_below_and_K_9_over_5_above_K_F": True,
        "violations": 0,
        "finite_audits_are_not_the_uniform_second_order_proof": True,
    }


def verify_witness(path: Path, fixed: dict, drift: dict) -> None:
    saved = json.loads(path.read_bytes())
    require(saved["metadata"]["round"] == 17, "round")
    require(saved["metadata"]["previous_round_commit"] ==
            "4dd461a34fb4bd9e72cda3aa436dbbc1d121b6c3", "parent")
    require([row["id"] for row in saved["arbitrary_order_theorems"]] ==
            ["B01-T074", "B01-T075", "B01-T076"], "theorem ids")
    require(saved["fixed_type_second_order_audit"] == fixed, "fixed audit")
    require(saved["uniform_drift_audit"] == drift, "drift audit")
    require(saved["definitions"]["fibonacci_second_order"] ==
            "R_F*(m)=phi^2*m-sqrt(2*phi^3*eta)*sqrt(m)+o(sqrt(m))", "second order")
    require(saved["metadata"]["constant_prefactor_sqrt_recoil_law_proved"] is True,
            "general law")
    require(saved["metadata"]["fibonacci_pointwise_optimal_first_rank_classified"] is False,
            "finite-m boundary")
    print(f"verified {path}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    fixed = fixed_audit()
    drift = drift_audit()
    if args.verify:
        path = Path(__file__).resolve().parents[1] / "见证" / "运输" / "branch01-upshifted-second-order-drift.json"
        verify_witness(path, fixed, drift)
        return
    print("independent audit passed: 80 d1 ranks, 79 d2 ranks, "
          "36 quadratic completions, 3 exact first ranks, 3 directed square rows, "
          "60-digit constant bracket, 0 violations")


if __name__ == "__main__":
    main()
