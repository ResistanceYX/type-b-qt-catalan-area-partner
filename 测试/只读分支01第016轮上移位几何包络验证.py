#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 016."""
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


def binomial(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def fibonacci(maximum: int) -> list[int]:
    values = [1, 1]
    while len(values) <= maximum:
        values.append(values[-2] + values[-1])
    return values[:maximum + 1]


def product_ratio(m: int, d: int, r: int) -> Fraction:
    factors = [Fraction(m - ell, r - m + d - ell) for ell in range(d)]
    answer = Fraction(1)
    for factor in factors:
        answer *= factor
    return answer


def actual_polynomial_value(m: int, d: int, r: int, weight: int) -> int:
    """Multiply (1+z)^(r-1) by (1+z)*weight*z^d directly."""
    source = [binomial(r - 1, j) for j in range(r)]
    profile = [0] * d + [weight, weight]
    product = [0] * (len(source) + len(profile) - 1)
    for i, left in enumerate(source):
        for j, right in enumerate(profile):
            if right:
                product[i + j] += left * right
    return product[m]


def dominates(m: int, r: int, weights: list[int]) -> bool:
    periodic = binomial(r, m)
    return all(weights[d] * binomial(r, m - d) <= periodic
               for d in range(1, m + 1))


def ceiling_golden(m: int) -> int:
    root_ceiling = math.isqrt(5 * m * m) + 1
    return (3 * m + root_ceiling + 1) // 2


def exact_ceiling(m: int, r: int) -> bool:
    q = 2 * r - 3 * m
    return (q >= 0 and q * q >= 5 * m * m and
            (q - 2 < 0 or (q - 2) ** 2 < 5 * m * m))


def first_rank(m: int) -> int:
    weights = fibonacci(m)
    for r in range(m, ceiling_golden(m) + 1):
        if dominates(m, r, weights):
            return r
    raise RuntimeError((m, "no rank below proved upper bound"))


# Independent exact arithmetic in Q(sqrt(5)): pairs are (rational, surd).
def qmul(left, right):
    a, b = left
    c, d = right
    return a * c + 5 * b * d, a * d + b * c


def qpow(value, exponent):
    result = (Fraction(1), Fraction(0))
    base = value
    while exponent:
        if exponent & 1:
            result = qmul(result, base)
        base = qmul(base, base)
        exponent //= 2
    return result


def binet(d: int):
    phi = (Fraction(1, 2), Fraction(1, 2))
    psi = (Fraction(1, 2), Fraction(-1, 2))
    p = qpow(phi, d + 1)
    q = qpow(psi, d + 1)
    difference = (p[0] - q[0], p[1] - q[1])
    return qmul(difference, (Fraction(0), Fraction(1, 5)))


def audit() -> dict:
    ratios = identities = closures = 0
    for m in range(1, 8):
        weights = fibonacci(m)
        for r in range(m, m + 9):
            periodic = binomial(r, m)
            for d in range(1, m + 1):
                direct = Fraction(weights[d] * binomial(r, m - d), periodic)
                require(product_ratio(m, d, r) ==
                        Fraction(binomial(r, m - d), periodic), (m, d, r))
                require(actual_polynomial_value(m, d, r, weights[d]) ==
                        weights[d] * binomial(r, m - d), (m, d, r, "product"))
                ratios += 1
                identities += 1
                if direct <= 1:
                    next_value = Fraction(weights[d] * binomial(r + 1, m - d),
                                          binomial(r + 1, m))
                    require(next_value < 1, (m, d, r, "closure"))
                    closures += 1

    geometric = 0
    for lam in (Fraction(1), Fraction(3, 2), Fraction(2)):
        for m in range(1, 8):
            r = math.ceil((lam + 1) * m)
            for d in range(1, m + 1):
                require(lam ** d * product_ratio(m, d, r) < 1,
                        (lam, m, d, r))
                geometric += 1

    binet_checks = 0
    coefficients = fibonacci(24)
    for d, value in enumerate(coefficients):
        require(binet(d) == (Fraction(value), Fraction(0)), (d, "Binet"))
        binet_checks += 1

    golden = 0
    for m in range(1, 61):
        upper = ceiling_golden(m)
        require(exact_ceiling(m, upper), (m, upper))
        require(not exact_ceiling(m, upper - 1) and not exact_ceiling(m, upper + 1),
                (m, upper, "not unique"))
        require(dominates(m, upper, fibonacci(m)), (m, upper, "dominance"))
        golden += 1

    first_checks = 0
    for m in range(1, 13):
        r = first_rank(m)
        require(dominates(m, r, fibonacci(m)), (m, r))
        if r > m:
            require(not dominates(m, r - 1, fibonacci(m)), (m, r, "not first"))
        first_checks += 1

    require((ratios, identities, closures, geometric, binet_checks, golden, first_checks) ==
            (252, 252, 150, 84, 25, 60, 12), "aggregate counts")
    return {
        "maximum_ratio_core_count": 7,
        "exact_product_ratio_checks": ratios,
        "generating_identity_checks": identities,
        "strict_upward_closure_checks": closures,
        "rational_geometric_certificate_checks": geometric,
        "exact_quadratic_surd_binet_checks": binet_checks,
        "integer_golden_ceiling_and_dominance_checks": golden,
        "finite_first_rank_checks": first_checks,
        "violations": 0,
        "finite_audits_are_not_arbitrary_order_proofs": True,
    }


def independent_small_examples() -> list[dict]:
    rows = []
    for m in (1, 2, 3):
        r = first_rank(m)
        weights = fibonacci(m)
        rows.append({
            "core_count": m,
            "first_uniform_rank": r,
            "golden_sufficient_rank": ceiling_golden(m),
            "periodic_at_first": binomial(r, m),
            "weighted_values_at_first": [weights[d] * binomial(r, m - d)
                                          for d in range(1, m + 1)],
            "previous_rank_failure_types": ([d for d in range(1, m + 1)
                if weights[d] * binomial(r - 1, m - d) > binomial(r - 1, m)]
                if r > m else []),
            "sufficient_rank_is_not_optimal": ceiling_golden(m) > r,
        })
    return rows


def verify_witness(path: Path, result: dict) -> None:
    saved = json.loads(path.read_bytes())
    require(saved["metadata"]["round"] == 16, "round")
    require(saved["metadata"]["previous_round_commit"] ==
            "95d7b4e021c71e6363586dfd3906767b14cd1991", "real parent")
    require([row["id"] for row in saved["arbitrary_order_theorems"]] ==
            ["B01-T071", "B01-T072", "B01-T073"], "theorem ids")
    require(saved["targeted_audit"] == result, "independent audit")
    require(saved["small_nonoptimal_examples"] == independent_small_examples(), "small examples")
    require([row["weight"] for row in saved["fixed_type_critical_examples"]] ==
            fibonacci(4)[1:5], "fixed type weights")
    require(saved["definitions"]["fibonacci_uniform_limit"] ==
            "R_F*(m)/m->1+phi=phi^2", "uniform limit")
    require(saved["metadata"]["fibonacci_upshifted_dominance_model_classified"] is True,
            "new model")
    require(saved["metadata"]["second_independent_model_classified"] is False,
            "old cover-charge scope")
    print(f"verified {path}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = audit()
    if args.verify:
        path = Path(__file__).resolve().parents[1] / "见证" / "运输" / "branch01-upshifted-geometric-envelope.json"
        verify_witness(path, result)
        return
    print("independent audit passed: 252 product ratios, 252 generating identities, "
          "84 geometric certificates, 25 Binet values, 60 golden thresholds, "
          "12 first ranks, 0 violations")


if __name__ == "__main__":
    main()
