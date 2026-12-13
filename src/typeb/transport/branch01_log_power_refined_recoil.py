#!/usr/bin/env python3
"""Branch 01, Round 019: log-power prefactors and refined saddle recoil.

For Q_d=A_d/b^d~h*d^(-p)*(log(d))^q, the sqrt(m*log(m)) recoil
from round 018 acquires a log(log(m)) correction and a constant term at
scale sqrt(m/log(m)).  Exact audits use a shifted-square rational model,
rational logarithm brackets, and integer cross-multiplication only.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_algebraic_prefactor_log_drift as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-log-power-refined-recoil.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 19
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = "182592365b1bfc4dc86a5d60faad82ddd1f95196"
FIRST_RANK_AUDIT_M = (16, 64, 256)
DIRECTED_POWER_TWO_EXPONENTS = (6, 8, 10)
DOMINANCE_RHO = Fraction(-2)
FAILURE_RHO = Fraction(1, 2)


def saddle_algebra(b: Fraction, p: Fraction, k: Fraction,
                   B: Fraction, H: Fraction, log_m: Fraction,
                   log_log_m: Fraction, rho: Fraction) -> dict[str, Fraction]:
    """Exact saddle algebra; B,H and logarithms are rational audit coordinates.

    The identity checked here is algebraic, not a claim that transcendental
    logarithms are rational.  The general proof defines B=p/2-q and
    H=p*log(t)+q*log(2)-log(h).
    """
    b, p, k, B, H, log_m, log_log_m, rho = map(
        Fraction, (b, p, k, B, H, log_m, log_log_m, rho))
    require(b > 0 and p > 0 and k > 0 and
            k * k == p * b * (b + 1), (b, p, k, "critical square"))
    t = k / (b + 1)
    W = B * log_log_m + H
    recoil_correction = (k / p) * W + rho
    type_correction = (t / p) * W + rho / (b + 1)
    log_prefactor_at_saddle = -p * log_m / 2 - B * log_log_m - H
    quadratic_maximum = p * log_m / 2 + W + p * rho / k
    residual = log_prefactor_at_saddle + quadratic_maximum
    require(residual == p * rho / k,
            (b, p, k, B, H, log_m, log_log_m, rho, "saddle residual"))
    require(quadratic_maximum ==
            p * log_m / 2 + k * recoil_correction / (b * (b + 1)),
            "linearized quadratic maximum")
    require(type_correction == recoil_correction / (b + 1),
            "d=s/(b+1)")
    return {
        "B": B, "H": H, "W": W,
        "recoil_correction": recoil_correction,
        "type_correction": type_correction,
        "normalized_residual": residual,
    }


def saddle_algebra_audit() -> int:
    checks = 0
    for b, p, k in ((Fraction(1), Fraction(2), Fraction(2)),
                    (Fraction(2), Fraction(3, 2), Fraction(3))):
        for B in (Fraction(-1, 2), Fraction(0), Fraction(1)):
            for H in (Fraction(-1, 3), Fraction(0), Fraction(2, 3)):
                for rho in (Fraction(-2), Fraction(0), Fraction(1, 2)):
                    saddle_algebra(b, p, k, B, H, Fraction(20), Fraction(3), rho)
                    checks += 1
    require(checks == 54, checks)
    return checks


def log_rational_bounds(value: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Rigorous rational bounds for log(value), without floating point.

    Reduce value to z in [1,2) by an exact power of two, then use
    log(z)=2*atanh((z-1)/(z+1)) and a positive geometric tail majorant.
    """
    value = Fraction(value)
    require(value > 0 and type(terms) is int and terms >= 1, (value, terms))
    exponent = 0
    scaled = value
    while scaled >= 2:
        scaled /= 2
        exponent += 1
    while scaled < 1:
        scaled *= 2
        exponent -= 1
    y = (scaled - 1) / (scaled + 1)
    require(0 <= y < Fraction(1, 2), (value, scaled, y))
    power = y
    partial = Fraction(0)
    for index in range(terms):
        partial += power / (2 * index + 1)
        power *= y * y
    tail = power / ((2 * terms + 1) * (1 - y * y))
    scaled_lower = 2 * partial
    scaled_upper = 2 * (partial + tail)
    low_two, high_two = previous.log_two_bounds(terms)
    if exponent >= 0:
        lower = scaled_lower + exponent * low_two
        upper = scaled_upper + exponent * high_two
    else:
        lower = scaled_lower + exponent * high_two
        upper = scaled_upper + exponent * low_two
    require(lower <= upper, (value, terms, "log bracket"))
    return lower, upper


def refined_recoil_square_bounds(exponent: int, rho: Fraction,
                                 terms: int) -> tuple[Fraction, Fraction]:
    """Bracket s^2 for s=2*sqrt(m*L)+(log(L)+rho)*sqrt(m/L), m=2^exponent.

    Writing s=sqrt(m/L)*(2*L+log(L)+rho) leaves only one square root.
    Interval endpoints are deliberately conservative; equal integer ceilings
    at both ends, rather than a numerical approximation, certify an audit rank.
    """
    require(type(exponent) is int and exponent >= 4, exponent)
    rho = Fraction(rho)
    m = 1 << exponent
    low_two, high_two = previous.log_two_bounds(terms)
    log_m_low = exponent * low_two
    log_m_high = exponent * high_two
    log_log_m_low = log_rational_bounds(log_m_low, terms)[0]
    log_log_m_high = log_rational_bounds(log_m_high, terms)[1]
    amplitude_low = 2 * log_m_low + log_log_m_low + rho
    amplitude_high = 2 * log_m_high + log_log_m_high + rho
    require(log_m_low > 0 and amplitude_low > 0,
            (exponent, rho, terms, "positive amplitudes"))
    lower = m * amplitude_low ** 2 / log_m_high
    upper = m * amplitude_high ** 2 / log_m_low
    require(lower <= upper, (exponent, rho, terms, "square bracket"))
    return lower, upper


def refined_offset_rank(exponent: int, numerator: int,
                        denominator: int = 1) -> int:
    """Exact 2m-ceil(s*+rho*U) at m=2^exponent for the strict model."""
    rho = Fraction(numerator, denominator)
    m = 1 << exponent
    for terms in range(4, 49):
        low_square, high_square = refined_recoil_square_bounds(exponent, rho, terms)
        low_ceiling = previous.ceil_scaled_sqrt(1, 1, low_square)
        high_ceiling = previous.ceil_scaled_sqrt(1, 1, high_square)
        if low_ceiling == high_ceiling:
            rank = 2 * m - low_ceiling
            require(m <= rank <= 2 * m, (exponent, rho, rank))
            return rank
    raise VerificationError(("refined logarithm bracket did not stabilize",
                             exponent, str(rho)))


def validate_indices(m: int, d: int, r: int) -> None:
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (m, d, r))


def shifted_square_type_dominates(m: int, d: int, r: int) -> bool:
    """Exact dominance for A_d=1/(d+1)^2 and b=1."""
    validate_indices(m, d, r)
    return math.comb(r, m - d) <= (d + 1) ** 2 * math.comb(r, m)


def uniform_dominates(m: int, r: int) -> bool:
    require(type(m) is int and m >= 1 and type(r) is int and r >= m, (m, r))
    return all(shifted_square_type_dominates(m, d, r) for d in range(1, m + 1))


def first_uniform_rank(m: int) -> int:
    """Exact finite replay; upward closure and r=2m supply the search bounds."""
    require(type(m) is int and m >= 1, m)
    low, high = m - 1, 2 * m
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
    return [d for d in range(1, m + 1)
            if not shifted_square_type_dominates(m, d, r)]


def missing_strict_margin_dominates(m: int, d: int, r: int) -> bool:
    """Boundary model A_d=d^(-2), used only as a hypothesis counterexample."""
    validate_indices(m, d, r)
    return math.comb(r, m - d) <= d * d * math.comb(r, m)


def model_audit() -> dict:
    completion_checks = saddle_algebra_audit()
    model = saddle_algebra(Fraction(1), Fraction(2), Fraction(2),
                           Fraction(1), Fraction(0), Fraction(20), Fraction(3),
                           Fraction(0))
    require(model["W"] == 3 and model["recoil_correction"] == 3 and
            model["type_correction"] == Fraction(3, 2), "strict model saddle")

    first_rows = [{"core_count": m, "first_uniform_rank": first_uniform_rank(m)}
                  for m in FIRST_RANK_AUDIT_M]
    require([(row["core_count"], row["first_uniform_rank"]) for row in first_rows]
            == [(16, 21), (64, 96), (256, 433)], first_rows)

    directed_rows = []
    for exponent in DIRECTED_POWER_TWO_EXPONENTS:
        m = 1 << exponent
        dominance_rank = refined_offset_rank(exponent, -2, 1)
        failure_rank = refined_offset_rank(exponent, 1, 2)
        require(uniform_dominates(m, dominance_rank), (m, dominance_rank, "rho=-2"))
        failures = failure_types(m, failure_rank)
        require(failures, (m, failure_rank, "rho=1/2"))
        directed_rows.append({
            "core_count": m,
            "power_of_two_exponent": exponent,
            "rank_at_rho_minus_2": dominance_rank,
            "dominates_at_rho_minus_2": True,
            "rank_at_rho_plus_1_over_2": failure_rank,
            "failure_type_count_at_rho_plus_1_over_2": len(failures),
            "smallest_failure_type_at_rho_plus_1_over_2": failures[0],
        })
    require([(row["core_count"], row["rank_at_rho_minus_2"],
              row["rank_at_rho_plus_1_over_2"],
              row["failure_type_count_at_rho_plus_1_over_2"],
              row["smallest_failure_type_at_rho_plus_1_over_2"])
             for row in directed_rows]
            == [(64, 97, 87, 29, 3), (256, 438, 421, 48, 16),
                (1024, 1880, 1849, 82, 48)],
            directed_rows)

    boundary_checks = 0
    for m in range(1, 65):
        rank = 2 * m - 1
        require(all(missing_strict_margin_dominates(m, d, rank)
                    for d in range(1, m + 1)), (m, "boundary upper rank"))
        if m >= 2:
            require(not missing_strict_margin_dominates(m, 1, rank - 1),
                    (m, "boundary d=1 obstruction"))
        boundary_checks += 1
    return {
        "exact_saddle_algebra_checks": completion_checks,
        "strict_model": "A_d=1/(d+1)^2, b=1, p=2, q=0, h=1",
        "strict_model_recoil": "2*sqrt(m*log(m))+sqrt(m/log(m))*log(log(m))",
        "exact_first_rank_replays": first_rows,
        "directed_refined_offset_rows": directed_rows,
        "refined_offset_rank_rule": "2*m-ceil(s*+rho*U), s*=2*sqrt(m*L)+U*log(L), U=sqrt(m/L), L=log(m), m=2^e; certified by rational logarithm brackets and integer square comparisons",
        "missing_strict_margin_counterexample": "A_d=d^(-2) has A_1=1=b and exact R*(m)=2*m-1; the refined recoil theorem cannot drop its strict fixed-type margin",
        "missing_strict_margin_exact_checks": boundary_checks,
        "finite_audits_are_not_the_general_refined_recoil_proof": True,
        "violations": 0,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T080",
            "name": "strict log-power prefactors and the log-log refined recoil law",
            "statement": "Let b>0,p>0,h>0,q be real and 0<A_d<b^d for every d. Suppose Q_d=A_d/b^d~h*d^(-p)*(log(d))^q. Put L=log(m), U=sqrt(m/L), k=sqrt(p*b*(b+1)), t=k/(b+1), B=p/2-q and H=p*log(t)+q*log(2)-log(h). Then R*(m)=(1+b)m-k*sqrt(m*L)-(k/p)*(B*log(L)+H)*U+o(U). For s=s*+rho*U with s* equal to the displayed recoil and d0=s/(b+1), the saddle residual is p*rho/k+o(1). At rho<0, fixed types, slowly growing types, the saddle band, both off-band sides and d>delta*m are separately uniformly negative; at rho>0, floor(d0) is an actual failure. Integer rounding is O(1)=o(U), and the two rho limits prove the arbitrary-parameter law.",
        },
        {
            "id": "B01-T081",
            "name": "refined constructed saddle and critical-type correction",
            "statement": "Under B01-T080, the constructed reverse-obstruction type d_m=floor(s*/(b+1)) satisfies d_m=t*sqrt(m*L)+(t/p)*(B*log(L)+H)*U+o(U). More generally, with s=s*+rho*U and d=floor(s/(b+1)), the uniform log expansion including O(d*s^2/m^2) gives L_{m,d}->p*rho/k. This is a constructed asymptotic saddle family, not a claim that every finite-m maximizer is unique or has this exact rounding.",
        },
        {
            "id": "B01-T082",
            "name": "shifted-square model and necessity of strict fixed-type margins",
            "statement": "For A_d=1/(d+1)^2, b=1,p=2,q=0,h=1,k=2,t=1,B=1,H=0. Hence R_B*(m)=2*m-2*sqrt(m*log(m))-sqrt(m/log(m))*log(log(m))+o(sqrt(m/log(m))), and the constructed critical type is sqrt(m*log(m))+(1/2)*sqrt(m/log(m))*log(log(m))+o(sqrt(m/log(m))). All dominance comparisons cross-multiply to integers. If strictness is dropped by taking A_d=d^(-2), then A_1=1 and R*(m)=2*m-1 exactly: d=1 fails at 2*m-2 while every type dominates at 2*m-1. Thus the asymptotic hypotheses alone without strict initial margins do not imply the refined law; no pointwise formula is claimed for the strict model.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "log-power prefactors and log-log refined saddle recoil",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "strict_log_power_refined_recoil_law_proved": True,
            "strict_log_power_refined_saddle_obstruction_proved": True,
            "shifted_square_model_loglog_correction_sharp": True,
            "strict_geometric_initial_margin_is_necessary": True,
            "shifted_square_pointwise_first_rank_classified": False,
            "rational_algebraic_pointwise_first_rank_classified": False,
            "fibonacci_pointwise_optimal_first_rank_classified": False,
            "second_independent_model_classified": False,
            "pointwise_optimal_periodic_threshold_classified": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "strict_prefactor_hypothesis": "Q_d=A_d/b^d~h*d^(-p)*(log(d))^q with 0<Q_d<1 for every d, b>0,p>0,h>0 and real q",
            "scales": "L=log(m), S=sqrt(m*L), U=sqrt(m/L); natural logarithms",
            "critical_constants": "k=sqrt(p*b*(b+1)), t=k/(b+1), B=p/2-q, H=p*log(t)+q*log(2)-log(h)",
            "refined_recoil": "s*=k*S+(k/p)*(B*log(L)+H)*U; R*(m)=(1+b)m-s*+o(U)",
            "saddle_residual": "at s=s*+rho*U and the constructed saddle d=s/(b+1), L_{m,d}->p*rho/k",
            "refined_type": "floor(s*/(b+1))=t*S+(t/p)*(B*log(L)+H)*U+o(U)",
            "strict_model_recoil": "R_B*(m)=2*m-2*sqrt(m*log(m))-sqrt(m/log(m))*log(log(m))+o(sqrt(m/log(m)))",
        },
        "log_power_refined_audit": model_audit(),
        "scope_boundary": "This sharpens strict log-power prefactors to o(sqrt(m/log(m))) and proves a constructed saddle correction. It does not prove a master law for every slowly varying prefactor, classify exact finite-m first ranks or all maximizers, classify the old cover-charge second instance, or solve the contact finite-m threshold, unrestricted gap-(3m), arbitrary-gap multiplicities, natural area partner, or original problem.",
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
