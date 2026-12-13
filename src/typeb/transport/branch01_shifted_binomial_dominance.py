#!/usr/bin/env python3
"""Branch 01, Round 013: shifted-binomial dominance and half-mass thresholds.

An exact binomial ratio gives upward closure for every nonnegative shifted
binomial numerator.  A half-mass bound then gives a uniform explicit rank
threshold.  The contact path polynomials are a special case with truncated
half mass at most 2*G_d(1/2).  Small finite scans are audits, not the proofs.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_contact_path_periodic_threshold as path

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-shifted-binomial-dominance.json"
VerificationError = path.VerificationError
require = path.require
canonical_bytes = path.canonical_bytes

BRANCH = "01"
ROUND = 13
DATE = "2026-12-11"
PREVIOUS_ROUND_COMMIT = "e4c00d902c5651212f530995779ff1d8e06190a5"
RATIO_AUDIT_MAX_M = 7
CONTACT_AUDIT_MAX_M = 8

Coefficients = tuple[Fraction, ...]


def fraction_data(value: Fraction | int) -> list[int]:
    value = Fraction(value)
    return [value.numerator, value.denominator]


def validate_coefficients(core_count: int, coefficients) -> Coefficients:
    require(type(core_count) is int and core_count >= 1, core_count)
    require(len(coefficients) == core_count, (core_count, coefficients))
    values = []
    for value in coefficients:
        require(type(value) in (int, Fraction) and value >= 0, coefficients)
        values.append(Fraction(value))
    return tuple(values)


def direct_ratio(core_count: int, degree: int, rank: int) -> Fraction:
    m, s, r = core_count, degree, rank
    require(type(m) is int and m >= 1 and type(s) is int and 0 <= s < m and
            type(r) is int and r >= m, (m, s, r))
    return Fraction(math.comb(r - 1, s), math.comb(r, m))


def product_ratio(core_count: int, degree: int, rank: int) -> Fraction:
    """C(r-1,s)/C(r,m)=(m/r)prod_{j=s+1}^{m-1}j/(r-j)."""
    m, s, r = core_count, degree, rank
    require(type(m) is int and m >= 1 and type(s) is int and 0 <= s < m and
            type(r) is int and r >= m, (m, s, r))
    value = Fraction(m, r)
    for j in range(s + 1, m):
        value *= Fraction(j, r - j)
    return value


def shifted_value(core_count: int, coefficients, rank: int) -> Fraction:
    values = validate_coefficients(core_count, coefficients)
    require(type(rank) is int and rank >= core_count, (core_count, rank))
    return sum((value * math.comb(rank - 1, degree)
                for degree, value in enumerate(values)), Fraction(0))


def half_mass(core_count: int, coefficients) -> Fraction:
    values = validate_coefficients(core_count, coefficients)
    return sum((value * Fraction(2 ** degree, 2 ** (core_count - 1))
                for degree, value in enumerate(values)), Fraction(0))


def mass_threshold(core_count: int, mass: Fraction | int) -> int:
    require(type(core_count) is int and core_count >= 1, core_count)
    require(type(mass) in (int, Fraction) and mass >= 0, mass)
    return max(core_count, 3 * core_count - 3, math.ceil(core_count * Fraction(mass)))


def dominance_threshold(core_count: int, coefficients) -> int:
    return mass_threshold(core_count, half_mass(core_count, coefficients))


def example_row(core_count: int, coefficients, rank: int) -> dict:
    value = shifted_value(core_count, coefficients, rank)
    periodic = math.comb(rank, core_count)
    return {
        "rank": rank,
        "shifted_value": fraction_data(value),
        "periodic_value": periodic,
        "normalized_ratio": fraction_data(value / periodic),
        "periodic_dominates": value <= periodic,
        "periodic_strictly_dominates": value < periodic,
    }


def named_examples() -> list[dict]:
    top_coefficients = (0, 0, 1)
    constant_coefficients = (2, 0)
    rational_coefficients = (Fraction(1, 2), 1, 2)
    top = {
        "name": "top_binomial_is_not_a_pointwise_optimal_uniform_threshold",
        "core_count": 3, "coefficients": [0, 0, 1],
        "half_mass": fraction_data(half_mass(3, top_coefficients)),
        "uniform_certificate_rank": dominance_threshold(3, top_coefficients),
        "first_dominance_rank": 3,
        "at_first_rank": example_row(3, top_coefficients, 3),
        "at_next_rank": example_row(3, top_coefficients, 4),
    }
    require(top["uniform_certificate_rank"] == 6 and
            top["at_first_rank"]["normalized_ratio"] == [1, 1] and
            top["at_next_rank"]["normalized_ratio"] == [3, 4], top)
    constant = {
        "name": "constant_two_marks_the_half_factor_boundary",
        "core_count": 2, "coefficients": [2, 0],
        "half_mass": fraction_data(half_mass(2, constant_coefficients)),
        "uniform_certificate_rank": dominance_threshold(2, constant_coefficients),
        "before_certificate": example_row(2, constant_coefficients, 2),
        "at_certificate": example_row(2, constant_coefficients, 3),
    }
    require(constant["uniform_certificate_rank"] == 3 and
            not constant["before_certificate"]["periodic_dominates"] and
            constant["at_certificate"]["periodic_strictly_dominates"], constant)
    rational = {
        "name": "nonnegative_rational_coefficients",
        "core_count": 3,
        "coefficients": [fraction_data(value) for value in rational_coefficients],
        "half_mass": fraction_data(half_mass(3, rational_coefficients)),
        "uniform_certificate_rank": dominance_threshold(3, rational_coefficients),
        "at_certificate": example_row(3, rational_coefficients,
                                     dominance_threshold(3, rational_coefficients)),
    }
    require(rational["half_mass"] == [21, 8] and
            rational["uniform_certificate_rank"] == 8 and
            rational["at_certificate"]["periodic_dominates"], rational)
    return [top, constant, rational]


def coefficient_families(core_count: int) -> tuple[Coefficients, ...]:
    m = core_count
    top = tuple(Fraction(int(s == m - 1)) for s in range(m))
    constant = (Fraction(2 ** (m - 1)),) + (Fraction(0),) * (m - 1)
    mixed = tuple(Fraction(s + 1, 2) for s in range(m))
    return top, constant, mixed


def targeted_audit() -> dict:
    ratio_checks = monotonicity_checks = half_bound_checks = threshold_checks = 0
    for m in range(1, RATIO_AUDIT_MAX_M + 1):
        for r in range(m, 3 * m + 2):
            for s in range(m):
                require(product_ratio(m, s, r) == direct_ratio(m, s, r), (m, s, r))
                ratio_checks += 1
                if r < 3 * m + 1:
                    require(product_ratio(m, s, r + 1) < product_ratio(m, s, r),
                            (m, s, r, "strict ratio monotonicity"))
                    monotonicity_checks += 1
        for coefficients in coefficient_families(m):
            mass = half_mass(m, coefficients)
            threshold = dominance_threshold(m, coefficients)
            for r in range(max(m, 3 * m - 3), 3 * m + 2):
                normalized = shifted_value(m, coefficients, r) / math.comb(r, m)
                require(normalized <= Fraction(m, r) * mass,
                        (m, r, coefficients, "half-mass bound"))
                half_bound_checks += 1
            require(shifted_value(m, coefficients, threshold) <= math.comb(threshold, m),
                    (m, threshold, coefficients))
            require(shifted_value(m, coefficients, threshold + 1) <
                    math.comb(threshold + 1, m), (m, threshold, coefficients, "strict tail"))
            threshold_checks += 2
    return {
        "maximum_core_count": RATIO_AUDIT_MAX_M,
        "coefficient_families_per_core_count": 3,
        "exact_ratio_checks": ratio_checks,
        "strict_ratio_monotonicity_checks": monotonicity_checks,
        "half_mass_bound_checks": half_bound_checks,
        "threshold_and_strict_tail_checks": threshold_checks,
        "violations": 0,
        "finite_audit_is_not_the_arbitrary_m_proof": True,
    }


def contact_coefficients(core_count: int, d: int) -> Coefficients:
    m = core_count
    path.path.contact.validate_core_count(m)
    require(type(d) is int and 1 <= d <= 2 * m, (m, d))
    return tuple(Fraction(path.path_coefficient(d, m - s)) for s in range(m))


def contact_truncated_half_mass(core_count: int, d: int) -> Fraction:
    m = core_count
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= 2 * m, (m, d))
    return sum((path.path_coefficient(d, t) * Fraction(1, 2 ** (t - 1))
                for t in range(1, m + 1)), Fraction(0))


def contact_uniform_threshold(core_count: int) -> int:
    require(type(core_count) is int and core_count >= 1, core_count)
    return max(core_count, 3 * core_count - 3, math.ceil(Fraction(11 * core_count, 4)))


def contact_truncated_threshold(core_count: int) -> int:
    """Exact maximum of the per-type truncated half-mass certificates."""
    m = core_count
    require(type(m) is int and m >= 1, m)
    if m <= 2:
        return (2, 5)[m - 1]
    # For m>=3, d=2 has t=1,2,3 all present and H_{m,2}=11/4.
    return contact_uniform_threshold(m)


def contact_replay() -> dict:
    half_identities = value_checks = dominance_checks = refined_law_checks = 0
    for m in range(1, CONTACT_AUDIT_MAX_M + 1):
        threshold = contact_truncated_threshold(m)
        for d in range(1, 2 * m + 1):
            coefficients = contact_coefficients(m, d)
            require(half_mass(m, coefficients) == contact_truncated_half_mass(m, d) and
                    half_mass(m, coefficients) <= 2 * path.half_g_value(d),
                    (m, d, "truncated half-mass identity and bound"))
            if m >= 3 and d == 2:
                require(half_mass(m, coefficients) == Fraction(11, 4),
                        (m, d, "d=2 saturates the uniform mass"))
            half_identities += 1
            for r in sorted({m, threshold}):
                require(shifted_value(m, coefficients, r) == path.direct_path_value(m, r, d),
                        (m, r, d, "shifted numerator identity"))
                value_checks += 1
            for r, strict in ((threshold, False), (threshold + 1, True)):
                value = path.direct_path_value(m, r, d)
                periodic = math.comb(r, m)
                require(value < periodic if strict else value <= periodic,
                        (m, r, d, "contact threshold"))
                dominance_checks += 1
        refined = max(dominance_threshold(m, contact_coefficients(m, d))
                      for d in range(1, 2 * m + 1))
        require(refined == threshold, (m, refined, threshold, "truncated certificate law"))
        refined_law_checks += 1
    offset_rows = []
    for offset, m in ((1, 4), (2, 8), (3, 12)):
        rank = 3 * m - offset
        require(rank == contact_uniform_threshold(m), (offset, m, rank))
        offset_rows.append({"offset": offset, "first_uniform_core_count": m, "rank": rank})
    base_rank = 30
    base_values = path.direct_rank_values(11, base_rank)
    base = {
        "core_count": 11, "rank": base_rank,
        "uniform_half_mass_certificate_rank": contact_uniform_threshold(11),
        "truncated_half_mass_certificate_rank": contact_truncated_threshold(11),
        "periodic_value": base_values[0],
        "maximum_nonperiodic_value": max(base_values[1:]),
        "periodic_strictly_dominates": base_values[0] > max(base_values[1:]),
    }
    require(base["uniform_half_mass_certificate_rank"] == 31 and
            base["truncated_half_mass_certificate_rank"] == 31 and
            base["periodic_strictly_dominates"], base)
    truncation = {
        "core_count": 1, "d": 1,
        "truncated_half_mass": fraction_data(contact_truncated_half_mass(1, 1)),
        "two_full_G_at_half": fraction_data(2 * path.half_g_value(1)),
    }
    require(truncation["truncated_half_mass"] == [2, 1] and
            truncation["two_full_G_at_half"] == [5, 2], truncation)
    return {
        "maximum_core_count": CONTACT_AUDIT_MAX_M,
        "truncated_half_mass_identities": half_identities,
        "shifted_path_value_checks": value_checks,
        "truncated_threshold_dominance_checks": dominance_checks,
        "truncated_certificate_law_checks": refined_law_checks,
        "analytic_offset_rows": offset_rows,
        "exact_m11_base": base,
        "minimal_truncation_counterexample": truncation,
        "half_mass_formula": "H_{m,d}=sum_{t=1}^m N_{d,t}2^(1-t)<=2*G_d(1/2)<=11/4",
        "uniform_rank_formula": "max(m,3m-3,ceil(11m/4))",
        "truncated_certificate_law": "2 for m=1; 5 for m=2; max(3m-3,ceil(11m/4)) for m>=3, since d=2 saturates H=11/4",
        "truncated_certificate_ranks": [contact_truncated_threshold(m) for m in range(1, 9)],
        "violations": 0,
        "old_pointwise_optimal_threshold_not_reclassified": True,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T062",
            "name": "shifted-binomial exact ratio and upward closure",
            "statement": "For F(r)=sum_{s=0}^{m-1}a_s C(r-1,s) with nonnegative coefficients, C(r-1,s)/C(r,m)=(m/r)prod_{j=s+1}^{m-1}j/(r-j). Each ratio strictly decreases for r>=m. If F(r0)<=C(r0,m), then F(r)<=C(r,m) for every later r, with strict inequality whenever r>r0.",
        },
        {
            "id": "B01-T063",
            "name": "half-mass uniform dominance threshold",
            "statement": "Let H=sum_s a_s 2^(s-m+1). For r>=m and r>=3m-3, F(r)/C(r,m)<=(m/r)H. Hence r>=max(m,3m-3,ceil(mH)) gives dominance, and every later rank gives strict dominance. F=C(r-1,m-1) shows the uniform certificate is not pointwise optimal; m=2,F=2 marks the half-factor boundary.",
        },
        {
            "id": "B01-T064",
            "name": "contact path half mass and recovered analytic thresholds",
            "statement": "For F_{m,d}(r)=[x^m](1+x)^(r-1)G_d with d>=1, H_{m,d}=sum_{t=1}^m N_{d,t}2^(1-t)<=2G_d(1/2)<=11/4; terms t>m vanish in F but remain in full G. The exact maximum of per-type truncated certificates is 2 for m=1, 5 for m=2, and max(3m-3,ceil(11m/4)) for m>=3, because d=2 then saturates H=11/4. This recovers the arbitrary-m offsets at (j,m)=(1,4),(2,8),(3,12); even the truncated certificate starts at rank 31 for m=11, so rank 30 remains an exact arithmetic base.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "shifted-binomial dominance and half-mass thresholds",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "shifted_binomial_ratio_proved": True,
            "dominance_upward_closure_proved": True,
            "half_mass_uniform_threshold_proved": True,
            "contact_path_analytic_thresholds_recovered": True,
            "second_independent_model_classified": False,
            "pointwise_optimal_periodic_threshold_classified": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "shifted_numerator": "F(r)=sum_{s=0}^{m-1}a_s*C(r-1,s), a_s>=0",
            "exact_ratio": "C(r-1,s)/C(r,m)=(m/r)*product_{j=s+1}^{m-1}j/(r-j)",
            "half_mass": "H=sum_s a_s*2^(s-m+1)",
            "uniform_threshold": "max(m,3m-3,ceil(mH))",
        },
        "named_examples": named_examples(),
        "targeted_audit": targeted_audit(),
        "contact_path_replay": contact_replay(),
        "scope_boundary": "This round proves arbitrary-m shifted-binomial comparison theorems and recovers the analytic part of the contact path thresholds. It does not classify pointwise optimal first periodic ranks, unrestricted gap-(3m) fibers, a second independent model, arbitrary-gap multiplicities, a natural area partner, or the original problem. Finite checks are targeted audits only.",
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
