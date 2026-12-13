#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 019."""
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


def saddle_identity(b: Fraction, p: Fraction, k: Fraction,
                    B: Fraction, H: Fraction, log_m: Fraction,
                    log_log_m: Fraction, rho: Fraction) -> None:
    require(k * k == p * b * (b + 1) and b > 0 and p > 0, (b, p, k))
    t = k / (b + 1)
    W = B * log_log_m + H
    w = k * W / p + rho
    # Independently expand the linearized maximum before substituting w.
    maximum = (k * k * log_m + 2 * k * w) / (2 * b * (b + 1))
    prefactor = -p * log_m / 2 - B * log_log_m - H
    require(prefactor + maximum == p * rho / k,
            (b, p, k, B, H, log_m, log_log_m, rho))
    require(t * W / p + rho / (b + 1) == w / (b + 1), "type coordinate")


def log_two_interval(terms: int) -> tuple[Fraction, Fraction]:
    x = Fraction(1, 3)
    summands = [x ** (2 * n + 1) / (2 * n + 1) for n in range(terms)]
    lower = 2 * sum(summands, Fraction(0))
    tail = x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return lower, lower + 2 * tail


def natural_log_interval(value: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Independent power-of-two reduction and atanh remainder audit."""
    require(value > 0 and terms >= 1, (value, terms))
    j = value.numerator.bit_length() - value.denominator.bit_length()
    z = value / (Fraction(2) ** j)
    while z < 1:
        z *= 2
        j -= 1
    while z >= 2:
        z /= 2
        j += 1
    y = (z - 1) / (z + 1)
    partial = sum((y ** (2 * n + 1) / (2 * n + 1)
                   for n in range(terms)), Fraction(0))
    remainder = y ** (2 * terms + 1) / ((2 * terms + 1) * (1 - y * y))
    z_low, z_high = 2 * partial, 2 * (partial + remainder)
    two_low, two_high = log_two_interval(terms)
    if j < 0:
        return z_low + j * two_high, z_high + j * two_low
    return z_low + j * two_low, z_high + j * two_high


def integer_ceiling_sqrt(value: Fraction) -> int:
    require(value > 0, value)
    num, den = value.numerator, value.denominator
    root = math.isqrt(num // den)
    require(root * root * den <= num < (root + 1) ** 2 * den, value)
    return root if root * root * den == num else root + 1


def refined_rank(exponent: int, rho: Fraction) -> int:
    m = 1 << exponent
    for terms in range(4, 55):
        low_two, high_two = log_two_interval(terms)
        L0, L1 = exponent * low_two, exponent * high_two
        ell0 = natural_log_interval(L0, terms)[0]
        ell1 = natural_log_interval(L1, terms)[1]
        A0 = 2 * L0 + ell0 + rho
        A1 = 2 * L1 + ell1 + rho
        require(L0 > 0 and A0 > 0, (exponent, rho, terms))
        square0 = m * A0 * A0 / L1
        square1 = m * A1 * A1 / L0
        c0, c1 = integer_ceiling_sqrt(square0), integer_ceiling_sqrt(square1)
        if c0 == c1:
            rank = 2 * m - c0
            require(m <= rank <= 2 * m, (exponent, rho, rank))
            return rank
    raise AssertionError((exponent, rho, "unstable refined rank"))


def dominates(m: int, d: int, r: int) -> bool:
    # Exact form of (d+1)^(-2)*C(r,m-d)<=C(r,m).
    return math.comb(r, m - d) <= (d + 1) ** 2 * math.comb(r, m)


def uniform(m: int, r: int) -> bool:
    return all(dominates(m, d, r) for d in range(1, m + 1))


def first_uniform(m: int) -> int:
    # Direct increasing scan, independent of the main binary replay.
    require(uniform(m, 2 * m), (m, 2 * m))
    for r in range(m, 2 * m + 1):
        if uniform(m, r):
            return r
    raise AssertionError((m, "no rank"))


def boundary_dominates(m: int, d: int, r: int) -> bool:
    return math.comb(r, m - d) <= d * d * math.comb(r, m)


def audit() -> dict:
    identities = 0
    for b, p, k in ((Fraction(1), Fraction(2), Fraction(2)),
                    (Fraction(2), Fraction(3, 2), Fraction(3))):
        for B in (Fraction(-1, 2), Fraction(0), Fraction(1)):
            for H in (Fraction(-1, 3), Fraction(0), Fraction(2, 3)):
                for rho in (Fraction(-2), Fraction(0), Fraction(1, 2)):
                    saddle_identity(b, p, k, B, H, Fraction(20), Fraction(3), rho)
                    identities += 1
    require(identities == 54, identities)

    first_rows = []
    for m in (16, 64, 256):
        rank = first_uniform(m)
        require(rank == m or not uniform(m, rank - 1), (m, rank, "minimal"))
        first_rows.append({"core_count": m, "first_uniform_rank": rank})
    require([(row["core_count"], row["first_uniform_rank"]) for row in first_rows]
            == [(16, 21), (64, 96), (256, 433)], first_rows)

    rows = []
    for exponent in (6, 8, 10):
        m = 1 << exponent
        high_rank = refined_rank(exponent, Fraction(-2))
        low_rank = refined_rank(exponent, Fraction(1, 2))
        require(uniform(m, high_rank), (m, high_rank))
        failures = [d for d in range(1, m + 1) if not dominates(m, d, low_rank)]
        require(failures, (m, low_rank))
        rows.append({
            "core_count": m,
            "power_of_two_exponent": exponent,
            "rank_at_rho_minus_2": high_rank,
            "dominates_at_rho_minus_2": True,
            "rank_at_rho_plus_1_over_2": low_rank,
            "failure_type_count_at_rho_plus_1_over_2": len(failures),
            "smallest_failure_type_at_rho_plus_1_over_2": failures[0],
        })
    require([(row["core_count"], row["rank_at_rho_minus_2"],
              row["rank_at_rho_plus_1_over_2"],
              row["failure_type_count_at_rho_plus_1_over_2"],
              row["smallest_failure_type_at_rho_plus_1_over_2"])
             for row in rows]
            == [(64, 97, 87, 29, 3), (256, 438, 421, 48, 16),
                (1024, 1880, 1849, 82, 48)], rows)

    boundary_count = 0
    for m in range(1, 65):
        r = 2 * m - 1
        require(all(boundary_dominates(m, d, r) for d in range(1, m + 1)),
                (m, "boundary dominance"))
        if m > 1:
            require(not boundary_dominates(m, 1, r - 1), (m, "boundary failure"))
        boundary_count += 1
    return {
        "exact_saddle_algebra_checks": identities,
        "strict_model": "A_d=1/(d+1)^2, b=1, p=2, q=0, h=1",
        "strict_model_recoil": "2*sqrt(m*log(m))+sqrt(m/log(m))*log(log(m))",
        "exact_first_rank_replays": first_rows,
        "directed_refined_offset_rows": rows,
        "refined_offset_rank_rule": "2*m-ceil(s*+rho*U), s*=2*sqrt(m*L)+U*log(L), U=sqrt(m/L), L=log(m), m=2^e; certified by rational logarithm brackets and integer square comparisons",
        "missing_strict_margin_counterexample": "A_d=d^(-2) has A_1=1=b and exact R*(m)=2*m-1; the refined recoil theorem cannot drop its strict fixed-type margin",
        "missing_strict_margin_exact_checks": boundary_count,
        "finite_audits_are_not_the_general_refined_recoil_proof": True,
        "violations": 0,
    }


def verify_witness(path: Path, replay: dict) -> None:
    saved = json.loads(path.read_bytes())
    require(saved["metadata"]["round"] == 19, "round")
    require(saved["metadata"]["previous_round_commit"] ==
            "182592365b1bfc4dc86a5d60faad82ddd1f95196", "parent")
    require([row["id"] for row in saved["arbitrary_order_theorems"]] ==
            ["B01-T080", "B01-T081", "B01-T082"], "theorem ids")
    require(saved["log_power_refined_audit"] == replay, "mathematical audit")
    require(saved["definitions"]["refined_recoil"] ==
            "s*=k*S+(k/p)*(B*log(L)+H)*U; R*(m)=(1+b)m-s*+o(U)", "general law")
    require(saved["metadata"]["strict_log_power_refined_recoil_law_proved"] is True,
            "refined law")
    require(saved["metadata"]["shifted_square_pointwise_first_rank_classified"] is False,
            "finite-m boundary")
    print(f"verified {path}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    replay = audit()
    if args.verify:
        path = (Path(__file__).resolve().parents[1] / "见证" / "运输"
                / "branch01-log-power-refined-recoil.json")
        verify_witness(path, replay)
        return
    print("independent audit passed: 54 saddle identities, "
          "3 exact first ranks, 3 directed refined-offset pairs, "
          "64 strict-margin boundary checks, 0 violations")


if __name__ == "__main__":
    main()
