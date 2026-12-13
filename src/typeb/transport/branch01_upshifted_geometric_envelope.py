#!/usr/bin/env python3
"""Branch 01, Round 016: geometric envelopes for up-shifted binomials.

For A_d*C(r,m-d)/C(r,m), a geometric envelope gives a uniform upper
rank and fixed-type growth gives the matching asymptotic obstruction.
The Fibonacci instance has sharp linear asymptotic 1+phi=phi^2.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_binomial_convolution_asymptotic as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-upshifted-geometric-envelope.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 16
DATE = "2026-12-12"
# Real local parent after transparent repair of missing .git metadata.
PREVIOUS_ROUND_COMMIT = "95d7b4e021c71e6363586dfd3906767b14cd1991"
RECORDED_ROUND15_COMMIT = "2a268c49cf5443c86df249592757094821c89b78"
RATIO_AUDIT_MAX_M = 7
BINET_AUDIT_MAX_D = 24
GOLDEN_AUDIT_MAX_M = 60
FIRST_RANK_AUDIT_MAX_M = 12

Surd = tuple[Fraction, Fraction]  # a+b*sqrt(5), with a,b rational.


def safe_binomial(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def validate_indices(core_count: int, shift: int, rank: int) -> None:
    require(type(core_count) is int and core_count >= 1 and
            type(shift) is int and 1 <= shift <= core_count and
            type(rank) is int and rank >= core_count,
            (core_count, shift, rank))


def shifted_binomial_ratio(core_count: int, shift: int, rank: int) -> Fraction:
    """C(r,m-d)/C(r,m), as an exact d-factor product."""
    m, d, r = core_count, shift, rank
    validate_indices(m, d, r)
    value = Fraction(1)
    for ell in range(d):
        value *= Fraction(m - ell, r - m + d - ell)
    return value


def weighted_ratio(core_count: int, shift: int, rank: int,
                   weight: Fraction | int) -> Fraction:
    weight = Fraction(weight)
    require(weight >= 0, weight)
    return weight * shifted_binomial_ratio(core_count, shift, rank)


def uniform_dominates(core_count: int, rank: int, weights) -> bool:
    m, r = core_count, rank
    require(type(m) is int and m >= 1 and type(r) is int and r >= m and
            len(weights) >= m + 1, (m, r, len(weights)))
    periodic = math.comb(r, m)
    for d in range(1, m + 1):
        weight = Fraction(weights[d])
        require(weight >= 0, (d, weight))
        if weight * math.comb(r, m - d) > periodic:
            return False
    return True


def convolution_identity_value(core_count: int, shift: int, rank: int,
                               weight: Fraction | int) -> Fraction:
    """[z^m](1+z)^(r-1)*(1+z)*A_d*z^d, expanded by Pascal."""
    validate_indices(core_count, shift, rank)
    m, d, r = core_count, shift, rank
    weight = Fraction(weight)
    return weight * (safe_binomial(r - 1, m - d) +
                     safe_binomial(r - 1, m - d - 1))


def surd_add(left: Surd, right: Surd) -> Surd:
    return left[0] + right[0], left[1] + right[1]


def surd_neg(value: Surd) -> Surd:
    return -value[0], -value[1]


def surd_mul(left: Surd, right: Surd) -> Surd:
    a, b = left
    c, d = right
    return a * c + 5 * b * d, a * d + b * c


def surd_power(value: Surd, exponent: int) -> Surd:
    require(type(exponent) is int and exponent >= 0, exponent)
    result = (Fraction(1), Fraction(0))
    for _ in range(exponent):
        result = surd_mul(result, value)
    return result


def binet_fibonacci(index: int) -> Surd:
    """Exact (phi^(d+1)-psi^(d+1))/sqrt(5) in Q(sqrt(5))."""
    require(type(index) is int and index >= 0, index)
    phi = (Fraction(1, 2), Fraction(1, 2))
    psi = (Fraction(1, 2), Fraction(-1, 2))
    numerator = surd_add(surd_power(phi, index + 1),
                         surd_neg(surd_power(psi, index + 1)))
    # 1/sqrt(5)=sqrt(5)/5.
    return surd_mul(numerator, (Fraction(0), Fraction(1, 5)))


def fibonacci_coefficients(maximum_index: int) -> tuple[int, ...]:
    """F_0=F_1=1 and F_(d+2)=F_(d+1)+F_d."""
    require(type(maximum_index) is int and maximum_index >= 0, maximum_index)
    values = [1]
    if maximum_index >= 1:
        values.append(1)
    while len(values) <= maximum_index:
        values.append(values[-1] + values[-2])
    return tuple(values)


def golden_upper_bound(core_count: int) -> int:
    """ceil(phi^2*m), using integer arithmetic only."""
    m = core_count
    require(type(m) is int and m >= 1, m)
    # 5*m^2 is never a square; floor(m*sqrt(5))+1=ceil(m*sqrt(5)).
    k = math.isqrt(5 * m * m) + 1
    return (3 * m + k + 1) // 2


def is_golden_ceiling(core_count: int, rank: int) -> bool:
    """Exact integer characterization of rank=ceil((3+sqrt(5))*m/2)."""
    m, r = core_count, rank
    require(type(m) is int and m >= 1 and type(r) is int, (m, r))
    q = 2 * r - 3 * m
    previous_q = q - 2
    at_or_above = q >= 0 and q * q >= 5 * m * m
    previous_below = previous_q < 0 or previous_q * previous_q < 5 * m * m
    return at_or_above and previous_below


def first_fibonacci_rank(core_count: int) -> int:
    """Finite audit only; the proved golden bound certifies termination."""
    m = core_count
    weights = fibonacci_coefficients(m)
    upper = golden_upper_bound(m)
    for rank in range(m, upper + 1):
        if uniform_dominates(m, rank, weights):
            return rank
    raise VerificationError((m, upper, "golden certificate failed"))


def targeted_audit() -> dict:
    ratio_checks = generating_checks = closure_checks = 0
    for m in range(1, RATIO_AUDIT_MAX_M + 1):
        weights = fibonacci_coefficients(m)
        for r in range(m, m + 9):
            periodic = math.comb(r, m)
            for d in range(1, m + 1):
                direct = Fraction(math.comb(r, m - d), periodic)
                require(shifted_binomial_ratio(m, d, r) == direct, (m, d, r))
                require(convolution_identity_value(m, d, r, weights[d]) ==
                        weights[d] * math.comb(r, m - d), (m, d, r, "Pascal"))
                ratio_checks += 1
                generating_checks += 1
                if weighted_ratio(m, d, r, weights[d]) <= 1:
                    require(weighted_ratio(m, d, r + 1, weights[d]) < 1,
                            (m, d, r, "upward closure"))
                    closure_checks += 1

    geometric_checks = 0
    for lam in (Fraction(1), Fraction(3, 2), Fraction(2)):
        for m in range(1, RATIO_AUDIT_MAX_M + 1):
            rank = math.ceil((1 + lam) * m)
            for d in range(1, m + 1):
                # Saturating A_d=lambda^d is the worst envelope case.
                require(weighted_ratio(m, d, rank, lam ** d) < 1,
                        (lam, m, d, rank, "geometric certificate"))
                geometric_checks += 1

    binet_checks = 0
    coefficients = fibonacci_coefficients(BINET_AUDIT_MAX_D)
    for d, expected in enumerate(coefficients):
        require(binet_fibonacci(d) == (Fraction(expected), Fraction(0)),
                (d, "corrected Binet indexing"))
        binet_checks += 1

    golden_checks = 0
    for m in range(1, GOLDEN_AUDIT_MAX_M + 1):
        upper = golden_upper_bound(m)
        require(is_golden_ceiling(m, upper), (m, upper, "integer ceiling"))
        require(not is_golden_ceiling(m, upper - 1) and
                not is_golden_ceiling(m, upper + 1), (m, upper, "ceiling uniqueness"))
        require(uniform_dominates(m, upper, fibonacci_coefficients(m)),
                (m, upper, "golden dominance"))
        golden_checks += 1

    first_rank_checks = 0
    for m in range(1, FIRST_RANK_AUDIT_MAX_M + 1):
        first = first_fibonacci_rank(m)
        require(first <= golden_upper_bound(m), (m, first))
        require(uniform_dominates(m, first, fibonacci_coefficients(m)), (m, first))
        if first > m:
            require(not uniform_dominates(m, first - 1, fibonacci_coefficients(m)),
                    (m, first, "minimality"))
        first_rank_checks += 1

    return {
        "maximum_ratio_core_count": RATIO_AUDIT_MAX_M,
        "exact_product_ratio_checks": ratio_checks,
        "generating_identity_checks": generating_checks,
        "strict_upward_closure_checks": closure_checks,
        "rational_geometric_certificate_checks": geometric_checks,
        "exact_quadratic_surd_binet_checks": binet_checks,
        "integer_golden_ceiling_and_dominance_checks": golden_checks,
        "finite_first_rank_checks": first_rank_checks,
        "violations": 0,
        "finite_audits_are_not_arbitrary_order_proofs": True,
    }


def small_examples() -> list[dict]:
    rows = []
    for m in (1, 2, 3):
        first = first_fibonacci_rank(m)
        weights = fibonacci_coefficients(m)
        periodic = math.comb(first, m)
        rows.append({
            "core_count": m,
            "first_uniform_rank": first,
            "golden_sufficient_rank": golden_upper_bound(m),
            "periodic_at_first": periodic,
            "weighted_values_at_first": [weights[d] * math.comb(first, m - d)
                                          for d in range(1, m + 1)],
            "previous_rank_failure_types": ([d for d in range(1, m + 1)
                if weights[d] * math.comb(first - 1, m - d) > math.comb(first - 1, m)]
                if first > m else []),
            "sufficient_rank_is_not_optimal": golden_upper_bound(m) > first,
        })
    expected = [(1, 1, 3), (2, 3, 6), (3, 5, 8)]
    require([(row["core_count"], row["first_uniform_rank"],
              row["golden_sufficient_rank"]) for row in rows] == expected, rows)
    return rows


def fixed_type_examples() -> list[dict]:
    expressions = ("2", "1+sqrt(2)", "1+3^(1/3)", "1+5^(1/4)")
    coefficients = fibonacci_coefficients(4)
    return [{"shift": d, "weight": coefficients[d],
             "critical_alpha": expressions[d - 1]} for d in range(1, 5)]


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T071",
            "name": "up-shifted binomial geometric envelope and growth criterion",
            "statement": "For m>=1 and 1<=d<=m, C(r,m-d)/C(r,m) is the product over 0<=ell<d of (m-ell)/(r-m+d-ell), hence strictly decreases in r. If A_d>=0 and A_d<=lambda^d for all d>=1, then every integer r>=(1+lambda)m gives A_d*C(r,m-d)<C(r,m): each factor is at most m/(lambda*m+1)<1/lambda. Thus the first uniform rank R*(m) is at most ceil((1+lambda)m). If additionally every x>1/lambda has some fixed d with A_d*x^d>1, then along r_m/m->alpha>1 the fixed-type ratio tends to A_d/(alpha-1)^d; every alpha<1+lambda gives eventual failure, so R*(m)/m->1+lambda.",
        },
        {
            "id": "B01-T072",
            "name": "fixed positive type critical constant and asymptotic first rank",
            "statement": "For each fixed d>=1 and A_d>0, let R_d(m) be the first r>=m with C(r,m)>=A_d*C(r,m-d). The exact product ratio and upward closure give R_d(m)/m->alpha_d=1+A_d^(1/d). Indeed the limiting ratio at r/m->alpha is A_d/(alpha-1)^d, which is above one below alpha_d and below one above alpha_d; floor/ceil rank sequences give the two-sided squeeze.",
        },
        {
            "id": "B01-T073",
            "name": "Fibonacci up-shifted model and sharp golden-ratio uniform asymptotic",
            "statement": "Let F_0=F_1=1 and F_(d+2)=F_(d+1)+F_d, and set A_d=F_d. Induction with phi^2=phi+1 gives F_d<=phi^d, strictly for d>=1. The correctly indexed Binet formula F_d=(phi^(d+1)-psi^(d+1))/sqrt(5), psi=-1/phi, gives F_d^(1/d)->phi and F_d*x^d unbounded for every x>1/phi. Therefore alpha_d=1+F_d^(1/d)->1+phi and the actual uniform first rank satisfies R_F*(m)/m->1+phi=phi^2=(3+sqrt(5))/2. Every r>=U_F(m)=ceil(phi^2*m) is a strict uniform dominance certificate, with U_F computed exactly by k=isqrt(5*m^2)+1 and (3*m+k+1)//2. It is not pointwise optimal: R_F*(1,2,3)=(1,3,5) whereas U_F(1,2,3)=(3,6,8).",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "up-shifted binomial geometric envelopes and the Fibonacci golden asymptotic",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "recorded_round15_commit_before_transparent_git_repair": RECORDED_ROUND15_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "upshifted_geometric_envelope_criterion_proved": True,
            "upshifted_fixed_type_rank_law_proved": True,
            "fibonacci_uniform_asymptotic_threshold_sharp": True,
            "fibonacci_explicit_integer_threshold_proved": True,
            "fibonacci_upshifted_dominance_model_classified": True,
            "second_independent_model_classified": False,
            "pointwise_optimal_periodic_threshold_classified": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "weighted_upshifted_type": "V_{m,d}(r)=A_d*C(r,m-d), A_d>=0, 1<=d<=m",
            "fixed_type_first_rank": "R_d(m)=min{r>=m:C(r,m)>=A_d*C(r,m-d)} for fixed d",
            "uniform_first_rank": "R*(m)=min{r>=m:C(r,m)>=A_d*C(r,m-d) for every 1<=d<=m}",
            "general_geometric_certificate": "A_d<=lambda^d and r>=(1+lambda)m imply strict uniform dominance",
            "general_sharp_limit_condition": "for every x>1/lambda some fixed d has A_d*x^d>1",
            "fibonacci_profile": "W_d(z)=(1+z)*F_d*z^d; [z^m](1+z)^(r-1)W_d(z)=F_d*C(r,m-d)",
            "fibonacci_fixed_type_limit": "alpha_d=1+F_d^(1/d)->1+phi",
            "fibonacci_uniform_limit": "R_F*(m)/m->1+phi=phi^2",
            "integer_golden_threshold": "k=isqrt(5*m^2)+1; U_F(m)=(3*m+k+1)//2=ceil(phi^2*m)",
        },
        "targeted_audit": targeted_audit(),
        "fixed_type_critical_examples": fixed_type_examples(),
        "small_nonoptimal_examples": small_examples(),
        "scope_boundary": "This is an independent up-shifted binomial dominance model. It does not classify the old cover-charge second instance, give an exact finite-m optimal threshold, classify unrestricted gap-(3m) fibers or arbitrary-gap multiplicities, construct a natural area partner, or solve the original problem.",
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
