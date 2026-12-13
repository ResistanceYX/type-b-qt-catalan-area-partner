#!/usr/bin/env python3
"""Branch 01, Round 017: second-order ranks and square-root type drift.

Fixed positive up-shifted types have an explicit constant term.  If an
asymptotically geometric coefficient sequence has a constant prefactor h<1,
the actual uniform first rank has a proved sqrt(m) recoil.  Fibonacci weights
give b=phi and h=phi/sqrt(5).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_upshifted_geometric_envelope as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-upshifted-second-order-drift.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 17
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = "4dd461a34fb4bd9e72cda3aa436dbbc1d121b6c3"
FIXED_TYPE_AUDIT_MAX_M = 80
DIRECTED_AUDIT_SQRTS = (10, 20, 30)
FIRST_RANK_AUDIT_M = (25, 100, 225)


def fibonacci_type_dominates(m: int, d: int, r: int) -> bool:
    previous.validate_indices(m, d, r)
    weight = previous.fibonacci_coefficients(d)[d]
    return math.comb(r, m) >= weight * math.comb(r, m - d)


def first_fibonacci_type_rank(m: int, d: int) -> int:
    """Finite exact replay; the proved golden uniform bound certifies hi."""
    require(type(m) is int and type(d) is int and 1 <= d <= m, (m, d))
    low = m - 1  # Sentinel below the domain, treated as failure.
    high = previous.golden_upper_bound(m)
    require(fibonacci_type_dominates(m, d, high), (m, d, high))
    while high - low > 1:
        middle = (low + high) // 2
        if fibonacci_type_dominates(m, d, middle):
            high = middle
        else:
            low = middle
    return high


def first_fibonacci_uniform_rank(m: int) -> int:
    """Finite exact replay using the proved upward closure and upper bound."""
    require(type(m) is int and m >= 1, m)
    weights = previous.fibonacci_coefficients(m)
    low = m - 1
    high = previous.golden_upper_bound(m)
    require(previous.uniform_dominates(m, high, weights), (m, high))
    while high - low > 1:
        middle = (low + high) // 2
        if previous.uniform_dominates(m, middle, weights):
            high = middle
        else:
            low = middle
    return high


def second_type_quadratic(m: int, r: int) -> int:
    """Nonnegative iff C(r,m)>=F_2*C(r,m-2), with F_2=2."""
    require(type(m) is int and m >= 2 and type(r) is int and r >= m, (m, r))
    return (r - m + 2) * (r - m + 1) - 2 * m * (m - 1)


def fixed_type_audit() -> dict:
    first_type_checks = second_type_checks = 0
    second_type_rows = []
    for m in range(1, FIXED_TYPE_AUDIT_MAX_M + 1):
        rank = first_fibonacci_type_rank(m, 1)
        require(rank == 2 * m - 1, (m, rank, "d=1 exact law"))
        if m >= 2:
            require(not fibonacci_type_dominates(m, 1, rank - 1),
                    (m, rank, "d=1 previous rank"))
        first_type_checks += 1
        if m == 1:
            continue
        rank = first_fibonacci_type_rank(m, 2)
        require(second_type_quadratic(m, rank) >= 0, (m, rank))
        if rank > m:
            require(second_type_quadratic(m, rank - 1) < 0, (m, rank, "minimal"))
        # s=r-m has positive critical root (-3+sqrt(8m^2-8m+1))/2.
        discriminant = 8 * m * m - 8 * m + 1
        require(discriminant == 9 - 4 * (2 - 2 * m * (m - 1)),
                (m, "discriminant"))
        second_type_checks += 1
        if m <= 6:
            second_type_rows.append({"core_count": m, "first_d2_rank": rank,
                                     "quadratic_at_rank": second_type_quadratic(m, rank),
                                     "quadratic_at_previous_rank": (second_type_quadratic(m, rank - 1)
                                         if rank > m else None)})
    require(first_type_checks == 80 and second_type_checks == 79, "fixed counts")
    return {
        "maximum_core_count": FIXED_TYPE_AUDIT_MAX_M,
        "exact_d1_rank_checks": first_type_checks,
        "exact_d2_quadratic_rank_checks": second_type_checks,
        "d1_exact_law": "R_1(m)=2*m-1",
        "d2_constant_term": "c_2=-(3+sqrt(2))/2",
        "d2_rank_discriminant": "8*m^2-8*m+1 for s=r-m",
        "small_d2_rows": second_type_rows,
        "violations": 0,
        "finite_audits_are_not_the_general_constant_term_proof": True,
    }


def quadratic_completion_value(b: Fraction, k: Fraction, t: Fraction) -> Fraction:
    """The limiting log quadratic and its exact completion residual."""
    b, k, t = Fraction(b), Fraction(k), Fraction(t)
    require(b > 0, b)
    coefficient = (b + 1) / (2 * b)
    center = k / (b + 1)
    direct = -coefficient * t * t + k * t / b
    completed = k * k / (2 * b * (b + 1)) - coefficient * (t - center) ** 2
    require(direct == completed, (b, k, t, "completion"))
    return direct


def quadratic_completion_audit() -> int:
    checks = 0
    for b in (Fraction(1), Fraction(3, 2), Fraction(2)):
        for k in (Fraction(1, 2), Fraction(1), Fraction(2)):
            center = k / (b + 1)
            for t in (Fraction(0), Fraction(1, 3), Fraction(1), center):
                quadratic_completion_value(b, k, t)
                checks += 1
    require(checks == 36, checks)
    return checks


def square_offset_rank(n: int, numerator: int, denominator: int) -> int:
    """floor(phi^2*n^2-(numerator/denominator)*n) without floating point."""
    require(type(n) is int and n >= 1 and n * numerator % denominator == 0,
            (n, numerator, denominator))
    m = n * n
    offset = n * numerator // denominator
    # isqrt(5m^2)<m*sqrt(5)<isqrt(5m^2)+1; parity gives the exact floor.
    return (3 * m - 2 * offset + math.isqrt(5 * m * m)) // 2


def failure_types(m: int, r: int) -> list[int]:
    weights = previous.fibonacci_coefficients(m)
    periodic = math.comb(r, m)
    return [d for d in range(1, m + 1)
            if weights[d] * math.comb(r, m - d) > periodic]


def drift_audit() -> dict:
    completion_checks = quadratic_completion_audit()
    exact_first_rows = []
    for m in FIRST_RANK_AUDIT_M:
        rank = first_fibonacci_uniform_rank(m)
        exact_first_rows.append({"core_count": m, "first_uniform_rank": rank})
    require([(row["core_count"], row["first_uniform_rank"]) for row in exact_first_rows] ==
            [(25, 59), (100, 246), (225, 565)], exact_first_rows)

    directed_rows = []
    for n in DIRECTED_AUDIT_SQRTS:
        m = n * n
        lower_offset_rank = square_offset_rank(n, 3, 2)  # K=1.5<K_F.
        higher_offset_rank = square_offset_rank(n, 9, 5)  # K=1.8>K_F.
        weights = previous.fibonacci_coefficients(m)
        require(previous.uniform_dominates(m, lower_offset_rank, weights),
                (m, lower_offset_rank, "K=3/2"))
        failures = failure_types(m, higher_offset_rank)
        require(failures, (m, higher_offset_rank, "K=9/5"))
        directed_rows.append({
            "core_count": m, "sqrt_core_count": n,
            "rank_at_K_3_over_2": lower_offset_rank,
            "dominates_at_K_3_over_2": True,
            "rank_at_K_9_over_5": higher_offset_rank,
            "failure_type_count_at_K_9_over_5": len(failures),
            "smallest_failure_type_at_K_9_over_5": failures[0],
        })
    return {
        "exact_quadratic_completion_checks": completion_checks,
        "exact_first_rank_replays": exact_first_rows,
        "directed_square_offset_rows": directed_rows,
        "K_3_over_2_is_below_and_K_9_over_5_above_K_F": True,
        "violations": 0,
        "finite_audits_are_not_the_uniform_second_order_proof": True,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T074",
            "name": "fixed positive up-shifted type second-order first-rank expansion",
            "statement": "Fix d>=1 and A_d>0, put beta=A_d^(1/d) and c_d=-((d+1)+(d-1)*beta)/2. If r=(1+beta)*m+c+o(1), then log(A_d*C(r,m-d)/C(r,m))=-d*(c-c_d)/(beta*m)+o(1/m). Taking c below and above c_d and using upward closure proves R_d(m)=(1+beta)*m+c_d+o(1). For Fibonacci d=1 this is the exact R_1(m)=2m-1; for d=2, c_2=-(3+sqrt(2))/2 and s=r-m has critical quadratic (s+2)(s+1)=2m(m-1).",
        },
        {
            "id": "B01-T075",
            "name": "constant-prefactor geometric coefficients and the general square-root recoil law",
            "statement": "Suppose 0<A_d<=b^d, A_d<b^d for every fixed d, and A_d/b^d->h as d->infinity, where b>0 and 0<h<1. Write eta=log(1/h)>0 and K_b=sqrt(2*b*(b+1)*eta). Then the actual uniform first rank satisfies R*(m)=(1+b)*m-K_b*sqrt(m)+o(sqrt(m)). For the proof, if r=(1+b)m-s, d<=delta*m and s=O(sqrt(m)), the log ratio is log(A_d/b^d)-(b+1)d^2/(2bm)+ds/(bm)+O(d/m+d^3/m^2). Fixed d are handled by A_d/b^d<1, intermediate d by this expansion and quadratic maximization, and d>delta*m by a global tail bound. For the reverse direction choose d/sqrt(m)->K/(b+1); the log ratio tends to -eta+K^2/(2b(b+1)), positive exactly when K>K_b.",
        },
        {
            "id": "B01-T076",
            "name": "Fibonacci golden second-order threshold and sqrt-m drifting obstruction",
            "statement": "For F_0=F_1=1 and A_d=F_d, the corrected Binet formula gives F_d/phi^d=(phi/sqrt(5))*(1-(-phi^-2)^(d+1)), so b=phi and h=phi/sqrt(5). Consequently R_F*(m)=phi^2*m-K_F*sqrt(m)+o(sqrt(m)), where K_F=sqrt(2*phi^3*log(sqrt(5)/phi))=1.655535078933... . A reverse obstruction is obtained with d/sqrt(m)->K/(1+phi); at K=K_F this scale is sqrt(2*log(sqrt(5)/phi)/phi)=0.632358130584... . This is a uniform drift result, not a substitution of growing d into the fixed-d expansion and not an exact finite-m rank formula.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "second-order up-shifted ranks and constant-prefactor square-root drift",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "fixed_type_second_order_expansion_proved": True,
            "constant_prefactor_sqrt_recoil_law_proved": True,
            "fibonacci_second_order_uniform_threshold_sharp": True,
            "fibonacci_sqrt_scale_obstruction_proved": True,
            "fibonacci_pointwise_optimal_first_rank_classified": False,
            "second_independent_model_classified": False,
            "pointwise_optimal_periodic_threshold_classified": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "fixed_type_beta_and_constant": "beta=A_d^(1/d); c_d=-((d+1)+(d-1)*beta)/2",
            "fixed_type_second_order": "R_d(m)=(1+beta)*m+c_d+o(1)",
            "uniform_log_expansion": "log(A_d/b^d)-(b+1)d^2/(2bm)+ds/(bm)+O(d/m+d^3/m^2)",
            "quadratic_maximum": "max_t[-(b+1)t^2/(2b)+K*t/b]=K^2/(2b(b+1)) at t=K/(b+1)",
            "general_recoil_coefficient": "K_b=sqrt(2*b*(b+1)*log(1/h))",
            "fibonacci_prefactor": "h=phi/sqrt(5); eta=log(sqrt(5)/phi)",
            "fibonacci_second_order": "R_F*(m)=phi^2*m-sqrt(2*phi^3*eta)*sqrt(m)+o(sqrt(m))",
            "fibonacci_obstruction_scale": "d/sqrt(m)->K/(1+phi); at K=K_F the limit is sqrt(2*eta/phi)",
        },
        "fixed_type_second_order_audit": fixed_type_audit(),
        "uniform_drift_audit": drift_audit(),
        "scope_boundary": "This proves general second-order asymptotics and a Fibonacci sqrt(m) recoil with an explicit constant. It does not substitute growing d into a fixed-d theorem, classify every maximizing type, give an exact finite-m rank, classify the old cover-charge second instance, or solve the contact finite-m threshold, unrestricted gap-(3m), arbitrary-gap multiplicities, natural area partner, or original problem.",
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
