#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 018."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys


def require(condition, message) -> None:
    if not condition:
        raise RuntimeError(message)


def dominates(m: int, d: int, r: int) -> bool:
    # Cross-multiplied exact form of 2^d/(d+1)*C(r,m-d)<=C(r,m).
    return (2 ** d * math.comb(r, m - d)
            <= (d + 1) * math.comb(r, m))


def uniform(m: int, r: int) -> bool:
    return all(dominates(m, d, r) for d in range(1, m + 1))


def first_uniform(m: int) -> int:
    # Independent direct increasing replay, not the main binary search.
    require(uniform(m, 3 * m), (m, 3 * m))
    for r in range(m, 3 * m + 1):
        if uniform(m, r):
            return r
    raise AssertionError((m, "no rank"))


def completion(b: Fraction, p: Fraction, k: Fraction, t: Fraction) -> None:
    c = (b + 1) / (2 * b)
    center = k / (b + 1)
    direct = -p / 2 - c * t ** 2 + k * t / b
    completed = k ** 2 / (2 * b * (b + 1)) - p / 2 - c * (t - center) ** 2
    require(direct == completed, (b, p, k, t))


def log_two_interval(terms: int) -> tuple[Fraction, Fraction]:
    # Independent term-by-term partial sum and geometric majorant.
    x = Fraction(1, 3)
    terms_list = [x ** (2 * k + 1) / (2 * k + 1) for k in range(terms)]
    lower = 2 * sum(terms_list, Fraction(0))
    next_power = x ** (2 * terms + 1)
    tail_upper = next_power / ((2 * terms + 1) * (1 - x ** 2))
    upper = lower + 2 * tail_upper
    require(lower < upper, terms)
    return lower, upper


def ceiling_root(k: Fraction, value: Fraction) -> int:
    # k^2*value is compared with consecutive integer squares exactly.
    square = k * k * value
    num, den = square.numerator, square.denominator
    floor = math.isqrt(num // den)
    require(floor * floor <= square < (floor + 1) ** 2, (k, value))
    return floor if square == floor * floor else floor + 1


def log_offset_rank(exponent: int, k: Fraction) -> int:
    m = 2 ** exponent
    for terms in range(3, 40):
        lower, upper = log_two_interval(terms)
        at_lower = ceiling_root(k, m * exponent * lower)
        at_upper = ceiling_root(k, m * exponent * upper)
        if at_lower == at_upper:
            rank = 3 * m - at_lower
            require(m <= rank <= 3 * m, rank)
            return rank
    raise AssertionError((exponent, k, "unstable rank"))


def audit() -> dict:
    completion_count = 0
    for b in (Fraction(1), Fraction(2)):
        for p in (Fraction(1), Fraction(2)):
            for k in (Fraction(2), Fraction(3)):
                for t in (Fraction(0), Fraction(1, 2), k / (b + 1)):
                    completion(b, p, k, t)
                    completion_count += 1
    require(completion_count == 24, completion_count)
    require(2 ** 2 < 6 < 3 ** 2, "sqrt(6) bracket")
    require(Fraction(4, 5) ** 2 < Fraction(2, 3) < Fraction(5, 6) ** 2,
            "critical drift bracket")
    low, high = log_two_interval(12)
    require(low < high and high - low < Fraction(1, 10 ** 8), "log2 accuracy")

    first_rows = []
    for m in (16, 64, 256):
        rank = first_uniform(m)
        require(rank == m or not uniform(m, rank - 1), (m, rank, "minimal"))
        first_rows.append({"core_count": m, "first_uniform_rank": rank})
    require([(row["core_count"], row["first_uniform_rank"]) for row in first_rows]
            == [(16, 33), (64, 153), (256, 672)], first_rows)

    rows = []
    for exponent in (4, 6, 8):
        m = 2 ** exponent
        low_rank = log_offset_rank(exponent, Fraction(2))
        high_rank = log_offset_rank(exponent, Fraction(3))
        require(uniform(m, low_rank), (m, low_rank))
        failures = [d for d in range(1, m + 1) if not dominates(m, d, high_rank)]
        require(failures, (m, high_rank))
        rows.append({
            "core_count": m,
            "power_of_two_exponent": exponent,
            "rank_at_K_2": low_rank,
            "dominates_at_K_2": True,
            "rank_at_K_3": high_rank,
            "failure_type_count_at_K_3": len(failures),
            "smallest_failure_type_at_K_3": failures[0],
        })
    require([(row["core_count"], row["rank_at_K_2"], row["rank_at_K_3"],
              row["failure_type_count_at_K_3"], row["smallest_failure_type_at_K_3"])
             for row in rows]
            == [(16, 34, 28, 10, 1), (64, 159, 143, 20, 4),
                (256, 692, 654, 42, 12)], rows)
    return {
        "exact_quadratic_completion_checks": completion_count,
        "critical_recoil_square": 6,
        "critical_drift_square": {"numerator": 2, "denominator": 3},
        "K_2_below_and_K_3_above_sqrt_6": True,
        "exact_first_rank_replays": first_rows,
        "directed_log_offset_rows": rows,
        "log_offset_rank_rule": "3*m-ceil(K*sqrt(m*log(m))) at m=2^e, certified by rational atanh brackets for log(2)",
        "finite_audits_are_not_the_general_log_recoil_proof": True,
        "violations": 0,
    }


def verify_witness(path: Path, replay: dict) -> None:
    saved = json.loads(path.read_bytes())
    require(saved["metadata"]["round"] == 18, "round")
    require(saved["metadata"]["previous_round_commit"] ==
            "33461621f611d98b16da0b2df2521c16dc35ceee", "parent")
    require([row["id"] for row in saved["arbitrary_order_theorems"]] ==
            ["B01-T077", "B01-T078", "B01-T079"], "theorem ids")
    require(saved["algebraic_prefactor_audit"] == replay, "mathematical audit")
    require(saved["definitions"]["rational_model_recoil"] ==
            "R_A*(m)=3m-sqrt(6)*sqrt(m*log(m))+o(sqrt(m*log(m)))", "model law")
    require(saved["metadata"]["log_power_prefactor_recoil_law_proved"] is True,
            "general law")
    require(saved["metadata"]["rational_algebraic_pointwise_first_rank_classified"] is False,
            "finite-m boundary")
    print(f"verified {path}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    replay = audit()
    if args.verify:
        path = (Path(__file__).resolve().parents[1] / "见证" / "运输"
                / "branch01-algebraic-prefactor-log-drift.json")
        verify_witness(path, replay)
        return
    print("independent audit passed: 24 normalized quadratic completions, "
          "3 exact first ranks, 3 directed log-offset pairs, "
          "rational log2 brackets, 0 violations")


if __name__ == "__main__":
    main()
