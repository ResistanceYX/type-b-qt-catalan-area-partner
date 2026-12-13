#!/usr/bin/env python3
"""Branch 01, Round 014: exact-head/half-tail shifted-binomial certificates.

The exact ratios from Round 013 are kept for a head of k degrees.  Only the
remaining tail uses half factors.  A two-cut certificate proves the old contact
thresholds without the former large-m exact arithmetic bases.  Finite scans are
proof replay audits, not arbitrary-m evidence.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_shifted_binomial_dominance as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-shifted-binomial-mixed-certificate.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes
path = previous.path

BRANCH = "01"
ROUND = 14
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = "f229e1222e326a83830da1df8e68a741794c4bd7"
GENERAL_AUDIT_MAX_M = 7
CONTACT_AUDIT_MAX_M = 16

Coefficients = tuple[Fraction, ...]


def validate_cut(core_count: int, cut: int, rank: int) -> None:
    m, k, r = core_count, cut, rank
    require(type(m) is int and m >= 1 and type(k) is int and 0 <= k < m and
            type(r) is int and r >= max(m, 3 * (m - k - 1)), (m, k, r))


def head_product(core_count: int, rank: int, cut: int) -> Fraction:
    m, r, k = core_count, rank, cut
    require(type(m) is int and m >= 1 and type(k) is int and 0 <= k < m and
            type(r) is int and r >= m, (m, r, k))
    value = Fraction(1)
    for j in range(m - k, m):
        value *= Fraction(j, r - j)
    return value


def tail_mass(core_count: int, coefficients, cut: int) -> Fraction:
    m, k = core_count, cut
    values = previous.validate_coefficients(m, coefficients)
    require(type(k) is int and 0 <= k < m, (m, k))
    return sum((value * Fraction(2 ** degree, 2 ** (m - k - 1))
                for degree, value in enumerate(values[:m - k])), Fraction(0))


def mixed_bound(core_count: int, coefficients, rank: int, cut: int) -> Fraction:
    m, r, k = core_count, rank, cut
    validate_cut(m, k, r)
    values = previous.validate_coefficients(m, coefficients)
    head = sum((values[s] * previous.product_ratio(m, s, r)
                for s in range(m - k, m)), Fraction(0))
    tail = Fraction(m, r) * head_product(m, r, k) * tail_mass(m, values, k)
    return head + tail


def next_factor(core_count: int, rank: int, cut: int) -> Fraction:
    m, r, k = core_count, rank, cut
    require(type(m) is int and m >= 1 and type(k) is int and 0 <= k < m - 1 and
            type(r) is int and r >= m, (m, r, k))
    j = m - k - 1
    return Fraction(j, r - j)


def cut_defect(core_count: int, coefficients, rank: int, cut: int) -> Fraction:
    m, r, k = core_count, rank, cut
    validate_cut(m, k, r)
    require(k < m - 1, (m, r, k))
    values = previous.validate_coefficients(m, coefficients)
    return (Fraction(m, r) * head_product(m, r, k) *
            (Fraction(1, 2) - next_factor(m, r, k)) * tail_mass(m, values, k + 1))


def direct_normalized(core_count: int, coefficients, rank: int) -> Fraction:
    return previous.shifted_value(core_count, coefficients, rank) / math.comb(rank, core_count)


def fraction_data(value: Fraction | int) -> list[int]:
    value = Fraction(value)
    return [value.numerator, value.denominator]


def named_example() -> dict:
    m, coefficients = 3, (5, 0, 1)
    before = previous.example_row(m, coefficients, 5)
    at = previous.example_row(m, coefficients, 6)
    bounds = [mixed_bound(m, coefficients, 6, k) for k in range(3)]
    result = {
        "name": "the_second_cut_recovers_an_actual_first_dominance_rank",
        "core_count": m,
        "coefficients": list(coefficients),
        "rank_before": 5,
        "before": before,
        "rank_at": 6,
        "at": at,
        "round013_half_mass_certificate_rank": previous.dominance_threshold(m, coefficients),
        "mixed_bounds_at_rank_6_by_cut": [fraction_data(value) for value in bounds],
        "cut_01_defect_at_rank_6": fraction_data(cut_defect(m, coefficients, 6, 1)),
    }
    require(before["shifted_value"] == [11, 1] and before["periodic_value"] == 10 and
            not before["periodic_dominates"] and at["shifted_value"] == [15, 1] and
            at["periodic_value"] == 20 and at["periodic_strictly_dominates"], result)
    require(result["round013_half_mass_certificate_rank"] == 7 and
            bounds == [Fraction(9, 8), Fraction(9, 8), Fraction(3, 4)] and
            result["cut_01_defect_at_rank_6"] == [3, 8], result)
    return result


def targeted_audit() -> dict:
    bound_checks = cut_identity_checks = monotone_cut_checks = exact_full_cut_checks = 0
    for m in range(1, GENERAL_AUDIT_MAX_M + 1):
        families = previous.coefficient_families(m) + ((5,) + (0,) * (m - 2) + ((1,) if m > 1 else ()),)
        for coefficients in families:
            previous.validate_coefficients(m, coefficients)
            for r in range(m, 3 * m + 3):
                normalized = direct_normalized(m, coefficients, r)
                for k in range(m):
                    if r < max(m, 3 * (m - k - 1)):
                        continue
                    bound = mixed_bound(m, coefficients, r, k)
                    require(normalized <= bound, (m, r, k, coefficients, "mixed bound"))
                    bound_checks += 1
                    if k == m - 1:
                        require(bound == normalized, (m, r, "full exact cut"))
                        exact_full_cut_checks += 1
                    if k < m - 1:
                        defect = cut_defect(m, coefficients, r, k)
                        require(mixed_bound(m, coefficients, r, k) -
                                mixed_bound(m, coefficients, r, k + 1) == defect,
                                (m, r, k, coefficients, "cut defect identity"))
                        require(defect >= 0 and
                                mixed_bound(m, coefficients, r, k + 1) <= bound,
                                (m, r, k, coefficients, "cut monotonicity"))
                        cut_identity_checks += 1
                        monotone_cut_checks += 1
    return {
        "maximum_core_count": GENERAL_AUDIT_MAX_M,
        "mixed_bound_checks": bound_checks,
        "cut_defect_identity_checks": cut_identity_checks,
        "monotone_cut_checks": monotone_cut_checks,
        "full_exact_cut_checks": exact_full_cut_checks,
        "violations": 0,
        "finite_audit_is_not_the_arbitrary_m_proof": True,
    }


def contact_components(core_count: int, d: int) -> tuple[int, int, Fraction]:
    m = core_count
    require(type(m) is int and m >= 3 and type(d) is int and 1 <= d <= 2 * m, (m, d))
    first = path.path_coefficient(d, 1)
    second = path.path_coefficient(d, 2)
    tail = sum((path.path_coefficient(d, t) * Fraction(2 ** 3, 2 ** t)
                for t in range(3, m + 1)), Fraction(0))
    return first, second, tail


def contact_second_cut_bound(core_count: int, rank: int, d: int) -> Fraction:
    m, r = core_count, rank
    validate_cut(m, 2, r)
    first, second, tail = contact_components(m, d)
    q1 = Fraction(m - 1, r - m + 1)
    q2 = Fraction(m - 2, r - m + 2)
    return Fraction(m, r) * (first + second * q1 + q1 * q2 * tail)


def old_threshold(core_count: int) -> int:
    m = core_count
    require(type(m) is int and m >= 1, m)
    return 3 * m - 1 if m <= 3 else 3 * m - 2 if m <= 10 else 3 * m - 3


def certificate_numerators(offset: int, core_count: int) -> tuple[int, int]:
    j, m = offset, core_count
    require(type(j) is int and 1 <= j <= 3 and type(m) is int and m >= 3, (j, m))
    r = 3 * m - j
    q1 = Fraction(m - 1, r - m + 1)
    q2 = Fraction(m - 2, r - m + 2)
    first = (r - m * (2 + q1)) * (r - m + 1)
    second = (r - m * (1 + 3 * q1 + q1 * q2)) * (r - m + 1) * (r - m + 2)
    if j == 1:
        expected_first = m * (m - 1)
        expected_second = m * (m * m + 6 * m - 1)
    elif j == 2:
        expected_first = m * m - 4 * m + 2
        expected_second = m * (m - 2) * (m - 1)
    else:
        expected_first = (m - 6) * (m - 1)
        expected_second = (m - 1) * (m * m - 11 * m + 6)
    require(first == expected_first and second == expected_second,
            (j, m, first, second, expected_first, expected_second))
    return int(first), int(second)


def contact_replay() -> dict:
    bound_checks = component_checks = numerator_checks = strict_threshold_checks = 0
    worst = Fraction(0)
    worst_type = None
    for m in range(3, CONTACT_AUDIT_MAX_M + 1):
        r = old_threshold(m)
        j = 1 if m <= 3 else 2 if m <= 10 else 3
        first_num, second_num = certificate_numerators(j, m)
        require(first_num > 0 and second_num > 0, (j, m, first_num, second_num))
        numerator_checks += 2
        q1 = Fraction(m - 1, r - m + 1)
        q2 = Fraction(m - 2, r - m + 2)
        for d in range(1, 2 * m + 1):
            coefficients = previous.contact_coefficients(m, d)
            bound = contact_second_cut_bound(m, r, d)
            require(bound == mixed_bound(m, coefficients, r, 2),
                    (m, r, d, "contact second-cut formula"))
            actual = direct_normalized(m, coefficients, r)
            require(actual <= bound < 1, (m, r, d, actual, bound))
            bound_checks += 1
            strict_threshold_checks += 1
            first, second, tail = contact_components(m, d)
            require(Fraction(first) + Fraction(second, 2) + Fraction(tail, 4) <= Fraction(11, 4),
                    (m, d, "full half-mass split"))
            component_checks += 1
            if d >= 3:
                require(first == 0 and second <= 3, (m, d, first, second))
                outer = Fraction(m, r) * q1 * (3 + 5 * q2)
                second_type = contact_second_cut_bound(m, r, 2)
                require(bound <= outer <= second_type,
                        (m, r, d, bound, outer, second_type))
            if bound > worst:
                worst, worst_type = bound, {"core_count": m, "rank": r, "d": d}
    small_rows = []
    for m, r in ((1, 2), (2, 5)):
        values = path.direct_rank_values(m, r)
        row = {
            "core_count": m, "rank": r, "periodic_value": values[0],
            "maximum_nonperiodic_value": max(values[1:]),
            "nonperiodic_types_attaining_maximum": [d for d in range(1, 2 * m + 1)
                                                       if values[d] == max(values[1:])],
            "periodic_strictly_dominates": values[0] > max(values[1:]),
        }
        small_rows.append(row)
    require(small_rows[0]["periodic_value"] == small_rows[0]["maximum_nonperiodic_value"] == 2 and
            small_rows[0]["nonperiodic_types_attaining_maximum"] == [1] and
            not small_rows[0]["periodic_strictly_dominates"], small_rows)
    require(small_rows[1]["periodic_value"] == 10 and
            small_rows[1]["maximum_nonperiodic_value"] == 9 and
            small_rows[1]["periodic_strictly_dominates"], small_rows)
    m, r, d = 11, 30, 2
    coefficients = previous.contact_coefficients(m, d)
    old = mixed_bound(m, coefficients, r, 0)
    first_cut = mixed_bound(m, coefficients, r, 1)
    second_cut = mixed_bound(m, coefficients, r, 2)
    improvement = {
        "core_count": m, "rank": r, "d": d,
        "cut_0_bound": fraction_data(old), "cut_1_bound": fraction_data(first_cut),
        "cut_2_bound": fraction_data(second_cut),
        "second_cut_defect": fraction_data(first_cut - second_cut),
        "direct_nonperiodic_value": int(previous.shifted_value(m, coefficients, r)),
        "periodic_value": math.comb(r, m),
    }
    require(old == first_cut == Fraction(121, 120) and second_cut == Fraction(209, 210) and
            improvement["second_cut_defect"] == [11, 840] and
            improvement["direct_nonperiodic_value"] == 54367170 and
            improvement["periodic_value"] == 54627300, improvement)
    return {
        "maximum_core_count": CONTACT_AUDIT_MAX_M,
        "contact_second_cut_bound_checks": bound_checks,
        "half_mass_component_checks": component_checks,
        "certificate_numerator_checks": numerator_checks,
        "strict_old_threshold_checks": strict_threshold_checks,
        "worst_replayed_bound": fraction_data(worst),
        "worst_replayed_type": worst_type,
        "small_initial_rows": small_rows,
        "m11_base_elimination": improvement,
        "large_exact_arithmetic_bases_needed": False,
        "pointwise_optimal_first_rank_classified": False,
        "violations": 0,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T065",
            "name": "exact-head half-tail mixed certificate and cut monotonicity",
            "statement": "For nonnegative shifted-binomial coefficients and 0<=k<m, retain the top k exact ratios and bound only the lower tail by half factors. With P_k=prod_{j=m-k}^{m-1}j/(r-j) and T_k=sum_{s=0}^{m-k-1}a_s2^(s-m+k+1), the normalized value is at most B_k=head+(m/r)P_kT_k whenever r>=max(m,3(m-k-1)). If k<m-1 and q=(m-k-1)/(r-m+k+1)<=1/2, then B_k-B_(k+1)=(m/r)P_k(1/2-q)T_(k+1)>=0; k=m-1 is exact.",
        },
        {
            "id": "B01-T066",
            "name": "contact threshold proof without large exact bases",
            "statement": "For every m>=3, the two-cut contact bound at the old rank T(m) is below 1. The d=1 and d=2 bounds reduce to m/r(2+q1) and m/r(1+3q1+q1q2); every d>=3 is at most m/r*q1(3+5q2), which is at most the d=2 bound because q1q2<=1/4. The cleared numerators are m(m-1),m(m^2+6m-1) for j=1; m^2-4m+2,m(m-2)(m-1) for j=2; and (m-6)(m-1),(m-1)(m^2-11m+6) for j=3, positive on the old ranges. Together with m=1,2 direct initials, this proves all old T(m) without the former large exact-arithmetic bases.",
        },
        {
            "id": "B01-T067",
            "name": "strictness at the old threshold and the unique initial tie",
            "statement": "At r=T(m), every nonperiodic contact type is strictly below the periodic type for m>=2. At m=1,r=2, d=1 alone ties the periodic value 2, after which the periodic type is strict. This concerns the old sufficient threshold and ranks after it, not a classification of first dominance ranks.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "shifted-binomial mixed certificates and contact threshold base elimination",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "mixed_shifted_binomial_certificate_proved": True,
            "cut_monotonicity_proved": True,
            "contact_large_exact_bases_eliminated": True,
            "contact_threshold_strictness_classified": True,
            "second_independent_model_classified": False,
            "pointwise_optimal_periodic_threshold_classified": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "head_product": "P_k=prod_{j=m-k}^{m-1}j/(r-j), P_0=1",
            "tail_mass": "T_k=sum_{s=0}^{m-k-1}a_s2^(s-m+k+1)",
            "mixed_bound": "B_k=sum_{s=m-k}^{m-1}a_s*rho_{m,s}+(m/r)P_kT_k",
            "cut_defect": "B_k-B_(k+1)=(m/r)P_k(1/2-q)T_(k+1)",
        },
        "named_example": named_example(),
        "targeted_audit": targeted_audit(),
        "contact_path_replay": contact_replay(),
        "scope_boundary": "This round proves arbitrary-m exact-head/half-tail certificates, removes the large exact bases from the old contact threshold proof, and determines strictness at that threshold. It does not classify pointwise optimal first dominance ranks, unrestricted gap-(3m) fibers, a second independent model, arbitrary-gap multiplicities, a natural area partner, or the original problem. Finite checks are targeted audits only.",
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
