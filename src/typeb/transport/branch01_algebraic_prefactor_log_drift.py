#!/usr/bin/env python3
"""Branch 01, Round 018: algebraic prefactors and log-enhanced recoil.

If A_d/b^d=d^(-p+o(1)) with p>0, the uniform first rank recoils by
sqrt(p*b*(b+1))*sqrt(m*log(m)).  The rational model A_d=2^d/(d+1)
is replayed with exact integer dominance and rational logarithm brackets.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_upshifted_second_order_drift as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-algebraic-prefactor-log-drift.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 18
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = "33461621f611d98b16da0b2df2521c16dc35ceee"
FIRST_RANK_AUDIT_M = (16, 64, 256)
DIRECTED_POWER_TWO_EXPONENTS = (4, 6, 8)


def normalized_log_quadratic(b: Fraction, p: Fraction,
                             k: Fraction, t: Fraction) -> Fraction:
    """The log(m)-normalized limit and its exact completed square."""
    b, p, k, t = Fraction(b), Fraction(p), Fraction(k), Fraction(t)
    require(b > 0 and p > 0, (b, p))
    coefficient = (b + 1) / (2 * b)
    center = k / (b + 1)
    direct = -p / 2 - coefficient * t * t + k * t / b
    completed = (k * k / (2 * b * (b + 1)) - p / 2
                 - coefficient * (t - center) ** 2)
    require(direct == completed, (b, p, k, t, "completion"))
    return direct


def quadratic_completion_audit() -> int:
    checks = 0
    for b in (Fraction(1), Fraction(2)):
        for p in (Fraction(1), Fraction(2)):
            for k in (Fraction(2), Fraction(3)):
                center = k / (b + 1)
                for t in (Fraction(0), Fraction(1, 2), center):
                    normalized_log_quadratic(b, p, k, t)
                    checks += 1
    require(checks == 24, checks)
    return checks


def critical_squares(b: Fraction, p: Fraction) -> tuple[Fraction, Fraction]:
    b, p = Fraction(b), Fraction(p)
    require(b > 0 and p > 0, (b, p))
    return p * b * (b + 1), p * b / (b + 1)


def log_two_bounds(terms: int) -> tuple[Fraction, Fraction]:
    """Rational bounds from log(2)=2*atanh(1/3), including the tail."""
    require(type(terms) is int and terms >= 1, terms)
    x = Fraction(1, 3)
    power = x
    partial = Fraction(0)
    for k in range(terms):
        partial += power / (2 * k + 1)
        power *= x * x
    # Tail <= x^(2N+1)/((2N+1)*(1-x^2)); all omitted terms are positive.
    tail = power / ((2 * terms + 1) * (1 - x * x))
    lower = 2 * partial
    upper = 2 * (partial + tail)
    require(lower < upper, (terms, "log bracket"))
    return lower, upper


def ceil_scaled_sqrt(numerator: int, denominator: int,
                     value: Fraction) -> int:
    """ceil((numerator/denominator)*sqrt(value)) by integer comparisons."""
    require(type(numerator) is int and numerator > 0 and
            type(denominator) is int and denominator > 0 and value > 0,
            (numerator, denominator, value))
    square_num = numerator * numerator * value.numerator
    square_den = denominator * denominator * value.denominator
    root = math.isqrt(square_num // square_den)
    if root * root * square_den == square_num:
        return root
    return root + 1


def power_two_log_offset_rank(exponent: int, numerator: int,
                              denominator: int) -> int:
    """Exact floor(3m-K*sqrt(m*log(m))) at m=2^exponent.

    Since 3m is integral, this is 3m-ceil(K*sqrt(m*log(m))).  Equal
    ceilings at rigorous lower/upper logarithm bounds certify the result.
    This is a named finite-target audit, not the arbitrary-m proof.
    """
    require(type(exponent) is int and exponent >= 1 and
            type(numerator) is int and numerator > 0 and
            type(denominator) is int and denominator > 0,
            (exponent, numerator, denominator))
    m = 1 << exponent
    for terms in range(3, 33):
        low_log_two, high_log_two = log_two_bounds(terms)
        low_value = Fraction(m * exponent) * low_log_two
        high_value = Fraction(m * exponent) * high_log_two
        low_ceiling = ceil_scaled_sqrt(numerator, denominator, low_value)
        high_ceiling = ceil_scaled_sqrt(numerator, denominator, high_value)
        if low_ceiling == high_ceiling:
            rank = 3 * m - low_ceiling
            require(m <= rank <= 3 * m, (m, numerator, denominator, rank))
            return rank
    raise VerificationError(("log bracket did not stabilize", exponent,
                             numerator, denominator))


def validate_indices(m: int, d: int, r: int) -> None:
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (m, d, r))


def algebraic_type_dominates(m: int, d: int, r: int) -> bool:
    """Exact dominance for A_d=2^d/(d+1), with no rational division."""
    validate_indices(m, d, r)
    return ((1 << d) * math.comb(r, m - d)
            <= (d + 1) * math.comb(r, m))


def uniform_dominates(m: int, r: int) -> bool:
    require(type(m) is int and m >= 1 and type(r) is int and r >= m, (m, r))
    return all(algebraic_type_dominates(m, d, r) for d in range(1, m + 1))


def first_uniform_rank(m: int) -> int:
    """Exact finite replay; round 016 supplies closure and the 3m bound."""
    require(type(m) is int and m >= 1, m)
    low, high = m - 1, 3 * m
    require(uniform_dominates(m, high), (m, high))
    while high - low > 1:
        middle = (low + high) // 2
        if uniform_dominates(m, middle):
            high = middle
        else:
            low = middle
    return high


def failure_types(m: int, r: int) -> list[int]:
    validate_indices(m, 1, r)
    return [d for d in range(1, m + 1) if not algebraic_type_dominates(m, d, r)]


def model_audit() -> dict:
    completion_checks = quadratic_completion_audit()
    recoil_square, drift_square = critical_squares(Fraction(2), Fraction(1))
    require((recoil_square, drift_square) == (Fraction(6), Fraction(2, 3)),
            "rational model constants")
    require(4 < recoil_square < 9 and
            Fraction(16, 25) < drift_square < Fraction(25, 36),
            "exact critical brackets")

    first_rows = [{"core_count": m, "first_uniform_rank": first_uniform_rank(m)}
                  for m in FIRST_RANK_AUDIT_M]
    require([(row["core_count"], row["first_uniform_rank"]) for row in first_rows]
            == [(16, 33), (64, 153), (256, 672)], first_rows)

    directed_rows = []
    for exponent in DIRECTED_POWER_TWO_EXPONENTS:
        m = 1 << exponent
        lower_rank = power_two_log_offset_rank(exponent, 2, 1)
        higher_rank = power_two_log_offset_rank(exponent, 3, 1)
        require(uniform_dominates(m, lower_rank), (m, lower_rank, "K=2"))
        failures = failure_types(m, higher_rank)
        require(failures, (m, higher_rank, "K=3"))
        directed_rows.append({
            "core_count": m,
            "power_of_two_exponent": exponent,
            "rank_at_K_2": lower_rank,
            "dominates_at_K_2": True,
            "rank_at_K_3": higher_rank,
            "failure_type_count_at_K_3": len(failures),
            "smallest_failure_type_at_K_3": failures[0],
        })
    require([(row["core_count"], row["rank_at_K_2"], row["rank_at_K_3"],
              row["failure_type_count_at_K_3"], row["smallest_failure_type_at_K_3"])
             for row in directed_rows]
            == [(16, 34, 28, 10, 1), (64, 159, 143, 20, 4),
                (256, 692, 654, 42, 12)], directed_rows)
    return {
        "exact_quadratic_completion_checks": completion_checks,
        "critical_recoil_square": 6,
        "critical_drift_square": {"numerator": 2, "denominator": 3},
        "K_2_below_and_K_3_above_sqrt_6": True,
        "exact_first_rank_replays": first_rows,
        "directed_log_offset_rows": directed_rows,
        "log_offset_rank_rule": "3*m-ceil(K*sqrt(m*log(m))) at m=2^e, certified by rational atanh brackets for log(2)",
        "finite_audits_are_not_the_general_log_recoil_proof": True,
        "violations": 0,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T077",
            "name": "log-power prefactors and the general sqrt(m log m) recoil law",
            "statement": "Let b>0 and p>0. Suppose 0<A_d<b^d for every d and log(A_d/b^d)/log(d)->-p. Then the actual uniform first rank satisfies R*(m)=(1+b)m-sqrt(p*b*(b+1))*sqrt(m*log(m))+o(sqrt(m*log(m))). For r=(1+b)m-s with s=O(sqrt(m*log(m))) and d<=delta*m, round 017's uniform expansion applies. The upper bound handles fixed d, D<d<=m^(1/2-gamma), m^(1/2-gamma)<d<=delta*m, and d>delta*m separately. On the third interval the normalized log ratio is at most -(p-epsilon)*(1/2-gamma)+K^2/(4*b^2*C_delta)+o(1), while the tail has a negative Omega(m) term. For the reverse direction take d/sqrt(m*log(m))->K/(b+1).",
        },
        {
            "id": "B01-T078",
            "name": "critical drifting-type scale for log-power prefactors",
            "statement": "Under the hypotheses of B01-T077, put S_m=sqrt(m*log(m)) and K_*=sqrt(p*b*(b+1)). If d/S_m->t>0 and s/S_m->K, then log(A_d*C(r,m-d)/C(r,m))/log(m)->-p/2-(b+1)t^2/(2b)+Kt/b. Its maximum is -p/2+K^2/(2*b*(b+1)), attained at t=K/(b+1). At K=K_* the reverse-obstruction scale is d/S_m->sqrt(p*b/(b+1)); this does not assert uniqueness or an exact finite-m maximizer.",
        },
        {
            "id": "B01-T079",
            "name": "rational algebraic-prefactor model with explicit critical constants",
            "statement": "For A_d=2^d/(d+1), all hypotheses hold with b=2 and p=1 because log(A_d/2^d)=-log(d+1). Hence R_A*(m)=3m-sqrt(6)*sqrt(m*log(m))+o(sqrt(m*log(m))), and the critical reverse-obstruction scale is d/sqrt(m*log(m))->sqrt(2/3). The geometric bound r>=3m remains valid, but no pointwise exact first-rank formula is claimed.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "algebraic prefactors and log-enhanced square-root drift",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "log_power_prefactor_recoil_law_proved": True,
            "log_power_critical_type_drift_proved": True,
            "rational_algebraic_model_second_order_threshold_sharp": True,
            "rational_algebraic_pointwise_first_rank_classified": False,
            "fibonacci_pointwise_optimal_first_rank_classified": False,
            "second_independent_model_classified": False,
            "pointwise_optimal_periodic_threshold_classified": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "general_prefactor_hypothesis": "log(A_d/b^d)/log(d)->-p, equivalently A_d/b^d=d^(-p+o(1)), with p>0",
            "general_log_recoil": "R*(m)=(1+b)m-sqrt(p*b*(b+1))*sqrt(m*log(m))+o(sqrt(m*log(m)))",
            "normalized_log_quadratic": "-p/2-(b+1)t^2/(2b)+K*t/b",
            "quadratic_maximum": "-p/2+K^2/(2*b*(b+1)), attained at t=K/(b+1)",
            "critical_type_scale": "d/sqrt(m*log(m))->sqrt(p*b/(b+1)) at K=sqrt(p*b*(b+1))",
            "rational_model": "A_d=2^d/(d+1), b=2, p=1",
            "rational_model_recoil": "R_A*(m)=3m-sqrt(6)*sqrt(m*log(m))+o(sqrt(m*log(m)))",
        },
        "algebraic_prefactor_audit": model_audit(),
        "scope_boundary": "This proves a general sqrt(m log(m)) recoil for log-power prefactors and its critical drifting-type scale. It does not cover every possible slowly varying prefactor, classify exact finite-m first ranks or maximizers, classify the old cover-charge second instance, or solve the contact finite-m threshold, unrestricted gap-(3m), arbitrary-gap multiplicities, natural area partner, or original problem.",
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), (str(path), "refuse to overwrite"))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), (str(path), "noncanonical bytes"))
    require(raw == canonical_bytes(build_analysis()), (str(path), "content mismatch"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness()
        print(f"verified {DEFAULT_WITNESS}", file=sys.stderr)
        return
    result = build_analysis()
    if args.write:
        write_new(result)
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
