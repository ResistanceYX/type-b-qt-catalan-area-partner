#!/usr/bin/env python3
"""Branch 01, Round 021: tail-free attainment and exact attainer reduction.

The arbitrary-parameter theorems are proved in the accompanying theorem text.
This module replays rational constants and exact integer certificates only.
Finite audits are not the general proof and never read a saved target.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_envelope_attainment_phase as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-tail-free-attainment-exact.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 21
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = "9230fd5d7bf08b7677d9269b5f050ea883d4af1e"
BETAS = (Fraction(1, 3), Fraction(1, 2), Fraction(1),
         Fraction(2), Fraction(4), Fraction(17, 4))
SAMPLE_M = (20, 24, 32, 40)


def positive_rational(value: Fraction) -> Fraction:
    value = Fraction(value)
    require(value > 0, value)
    return value


def ceil_fraction(value: Fraction) -> int:
    value = Fraction(value)
    return -((-value.numerator) // value.denominator)


def envelope_offset(beta: Fraction, d: int) -> Fraction:
    beta = positive_rational(beta)
    require(type(d) is int and d >= 1, d)
    return -((d + 1) + (d - 1) * beta) / 2


def rank_one_first_rank(beta: Fraction, m: int) -> int:
    """Exact all-m rank when A_1=beta; max is an explicit domain guard."""
    beta = positive_rational(beta)
    require(type(m) is int and m >= 1, m)
    return max(m, ceil_fraction((1 + beta) * m - 1))


def validate_indices(m: int, d: int, r: int) -> None:
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (m, d, r))


def coefficient_dominates(beta: Fraction, q: Fraction,
                          m: int, d: int, r: int) -> bool:
    """Test beta^d*q*C(r,m-d)<=C(r,m) by integer cross multiplication."""
    beta = positive_rational(beta)
    q = Fraction(q)
    require(0 < q <= 1, q)
    validate_indices(m, d, r)
    coefficient = beta ** d * q
    return (coefficient.numerator * math.comb(r, m - d) <=
            coefficient.denominator * math.comb(r, m))


def earliest_prefactor(e: int, d: int) -> Fraction:
    """Q_d=1/2 before e, Q_e=1, and Q_d=d/(d+1) after e."""
    require(type(e) is int and e >= 1 and type(d) is int and d >= 1, (e, d))
    if d < e:
        return Fraction(1, 2)
    if d == e:
        return Fraction(1)
    return Fraction(d, d + 1)


def critical_prefactor(d: int) -> Fraction:
    require(type(d) is int and d >= 1, d)
    return Fraction(d, d + 1)


def contracted_prefactor(d: int) -> Fraction:
    """Q_1=1 and Q_d=(d+1)^(-2) afterward, so the tail margin is strict."""
    require(type(d) is int and d >= 1, d)
    return Fraction(1) if d == 1 else Fraction(1, (d + 1) ** 2)


def earliest_dominates(beta: Fraction, e: int, m: int, d: int, r: int) -> bool:
    return coefficient_dominates(beta, earliest_prefactor(e, d), m, d, r)


def critical_dominates(m: int, d: int, r: int) -> bool:
    return coefficient_dominates(Fraction(1), critical_prefactor(d), m, d, r)


def contracted_dominates(m: int, d: int, r: int) -> bool:
    return coefficient_dominates(Fraction(1, 2), contracted_prefactor(d), m, d, r)


def uniform_earliest(beta: Fraction, e: int, m: int, r: int) -> bool:
    require(type(m) is int and m >= 1 and type(r) is int and r >= m, (m, r))
    return all(earliest_dominates(beta, e, m, d, r) for d in range(1, m + 1))


def direct_single_attainer_rank(beta: Fraction, e: int, m: int) -> int:
    """Increasing scan for R_e(m), using only the proved geometric upper bound."""
    beta = positive_rational(beta)
    require(type(e) is int and e >= 1 and type(m) is int and m >= e, (beta, e, m))
    upper = ceil_fraction((1 + beta) * m)
    require(earliest_dominates(beta, e, m, e, upper), (beta, e, m, upper))
    for r in range(m, upper + 1):
        if earliest_dominates(beta, e, m, e, r):
            return r
    raise AssertionError((beta, e, m, "no single-type rank"))


def reduced_rank_certificate(beta: Fraction, e: int, m: int) -> int:
    """At R_e, verify the exact full-family upper and the single-type lower."""
    rank = direct_single_attainer_rank(beta, e, m)
    require(uniform_earliest(beta, e, m, rank), (beta, e, m, rank, "upper"))
    require(rank == m or not earliest_dominates(beta, e, m, e, rank - 1),
            (beta, e, m, rank, "lower"))
    recurrence = beta * Fraction(m - e, rank - m + e + 1)
    require(recurrence < 1, (beta, e, m, rank, "suffix recurrence"))
    for d in range(e, m):
        following = beta * Fraction(m - d, rank - m + d + 1)
        require(following < 1, (beta, e, m, d, "decreasing suffix"))
        pure = beta ** d
        require(pure.numerator * math.comb(rank, m - d) <=
                pure.denominator * math.comb(rank, m),
                (beta, e, m, d, "pure suffix"))
    return rank


def exact_pure_geometric_rank(beta: Fraction, m: int) -> int:
    rank = rank_one_first_rank(beta, m)
    require(all(coefficient_dominates(beta, Fraction(1), m, d, rank)
                for d in range(1, m + 1)), (beta, m, rank, "upper"))
    require(rank == m or not coefficient_dominates(beta, Fraction(1), m, 1, rank - 1),
            (beta, m, rank, "d=1 lower"))
    return rank


def exact_delayed_rank(m: int) -> int:
    """The beta=1, e=2 model has R*(m)=2m-2 for every m>=2."""
    require(type(m) is int and m >= 2, m)
    rank = 2 * m - 2
    require(uniform_earliest(Fraction(1), 2, m, rank), (m, rank, "upper"))
    require(m == 2 or not earliest_dominates(Fraction(1), 2, m, 2, rank - 1),
            (m, rank, "d=2 lower"))
    return rank


def model_audit() -> dict:
    offset_checks = 0
    for beta in (Fraction(1, 3), Fraction(1), Fraction(2), Fraction(4)):
        for d in range(1, 13):
            require(envelope_offset(beta, d + 1) - envelope_offset(beta, d) ==
                    -(1 + beta) / 2, (beta, d, "offset difference"))
            offset_checks += 1

    normalization_checks = 0
    for d in range(1, 65):
        q = critical_prefactor(d)
        require(0 < q < 1, (d, "critical nonattainment"))
        require(earliest_prefactor(2, d) ==
                (Fraction(1, 2) if d == 1 else Fraction(1) if d == 2 else q),
                (d, "delayed prefactor"))
        require(earliest_prefactor(1, d) == 1 if d == 1 else True,
                (d, "first saturation"))
        normalization_checks += 2

    pure_checks = 0
    pure_rows = []
    for beta in BETAS:
        for m in range(1, 41):
            rank = exact_pure_geometric_rank(beta, m)
            require(rank == rank_one_first_rank(beta, m), (beta, m, rank))
            if m in (1, 2, 3, 16, 40):
                pure_rows.append({"beta": str(beta), "core_count": m,
                                  "first_uniform_rank": rank})
            pure_checks += 1

    saturated_tail_checks = 0
    for m in range(1, 65):
        rank = rank_one_first_rank(Fraction(2), m)
        require(rank == 3 * m - 1, (m, rank))
        require(uniform_earliest(Fraction(2), 1, m, rank), (m, rank, "upper"))
        require(m == 1 or not earliest_dominates(Fraction(2), 1, m, 1, rank - 1),
                (m, rank, "lower"))
        saturated_tail_checks += 1

    rounding_counterexample_checks = 0
    rounding_differences = set()
    for m in range(1, 41):
        beta = Fraction(1, 2)
        rank = rank_one_first_rank(beta, m)
        real_threshold = (1 + beta) * m - 1
        difference = rank - real_threshold
        expected = Fraction(m % 2, 2)
        require(difference == expected, (m, rank, real_threshold, difference))
        require(all(contracted_dominates(m, d, rank) for d in range(1, m + 1)),
                (m, rank, "strict-tail upper"))
        require(rank == m or not contracted_dominates(m, 1, rank - 1),
                (m, rank, "strict-tail lower"))
        rounding_differences.add(str(difference))
        rounding_counterexample_checks += 1

    delayed_checks = 0
    delayed_rows = []
    for m in range(2, 65):
        rank = exact_delayed_rank(m)
        require(rank == 2 * m - 2, (m, rank))
        if m in (2, 3, 4, 16, 64):
            delayed_rows.append({"core_count": m, "first_uniform_rank": rank})
        delayed_checks += 1

    reduction_checks = 0
    reduction_rows = []
    for beta in (Fraction(1, 2), Fraction(1), Fraction(2)):
        for e in (2, 3, 5):
            for m in SAMPLE_M:
                rank = reduced_rank_certificate(beta, e, m)
                if m == 40:
                    reduction_rows.append({"beta": str(beta), "earliest_attainer": e,
                                           "core_count": m, "R_e": rank,
                                           "R_star": rank})
                reduction_checks += 1

    # Exact reduction is eventual, not an all-m claim for an arbitrary finite prefix.
    beta, e, m = Fraction(1), 3, 3
    single = direct_single_attainer_rank(beta, e, m)
    full = next(r for r in range(m, 2 * m + 1)
                if uniform_earliest(beta, e, m, r))
    require((single, full) == (3, 4), (single, full, "finite-prefix counterexample"))

    critical_scenarios = 0
    dominating_scenarios = 0
    for s in (2, 5):
        for m in (32, 64, 128, 256, 512, 1024, 2048):
            r = 2 * m - s
            require(all(critical_dominates(m, d, r) for d in range(1, m + 1)),
                    (s, m, r, "critical fixed offset"))
            critical_scenarios += 1
            dominating_scenarios += 1
    failure_profile = []
    for m, expected in ((32, 19), (64, 18), (128, 17), (256, 16),
                        (512, 13), (1024, 7), (2048, 0)):
        r = 2 * m - 20
        failures = sum(not critical_dominates(m, d, r) for d in range(1, m + 1))
        require(failures == expected, (m, failures, expected, "s=20 profile"))
        failure_profile.append({"core_count": m, "failed_types": failures})
        critical_scenarios += 1
        dominating_scenarios += failures == 0

    return {
        "offset_difference_checks": offset_checks,
        "normalization_checks": normalization_checks,
        "pure_geometric_exact_rank_checks": pure_checks,
        "saturated_tail_exact_rank_checks": saturated_tail_checks,
        "integer_rounding_counterexample_checks": rounding_counterexample_checks,
        "integer_rounding_differences": sorted(rounding_differences),
        "delayed_attainment_exact_rank_checks": delayed_checks,
        "earliest_attainer_reduction_checks": reduction_checks,
        "pure_geometric_rank_replays": pure_rows,
        "delayed_attainment_rank_replays": delayed_rows,
        "earliest_attainer_reduction_replays": reduction_rows,
        "finite_prefix_counterexample": {"beta": "1", "earliest_attainer": 3,
                                          "core_count": 3, "R_e": single,
                                          "R_star": full},
        "critical_fixed_offset_scenarios": critical_scenarios,
        "critical_dominating_scenarios": dominating_scenarios,
        "critical_s20_failure_profile": failure_profile,
        "finite_audits_are_not_the_general_proof": True,
        "finite_failures_are_not_asymptotic_counterexamples": True,
        "violations": 0,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T086",
            "name": "exact eventual reduction to the earliest envelope attainer",
            "statement": "For every positive A_d with beta=sup_d A_d^(1/d)<infty and Q_d=A_d/beta^d<=1, suppose E={d:Q_d=1} is nonempty and e=min E. Then R*(m)=R_e(m) for all sufficiently large m. At r=R_e(m), each fixed d<e eventually dominates because its limiting ratio is Q_d<1. For the pure geometric ratios G_d=beta^d*C(r,m-d)/C(r,m), G_e<=1 and G_{d+1}/G_d=beta(m-d)/(r-m+d+1) is decreasing in d. Since the real threshold rho_e(m)=(1+beta)m-s_e+o(1), where s_e=((e+1)+(e-1)beta)/2 and R_e(m)=max{m,ceil(rho_e(m))}, the recurrence at the integer r=R_e(m) is eventually below 1: the unrounded constant gap is (beta+1)e+1-s_e=(beta+1)(e+1)/2>1, and the upward rounding Delta_e=R_e-rho_e in [0,1) only adds a nonnegative term to this gap. Hence G_d<=G_e<=1 for every d>=e, and Q_d<=1 gives the actual suffix. The reverse inequality R*(m)>=R_e(m) is immediate. No tail-margin or finite-E hypothesis is used. Consequently R*(m)=max{m,ceil(rho_e(m))} eventually, with rho_e(m)=(1+beta)m-s_e+o(1); the o(1) belongs to the real threshold before integer rounding, not literally to the integer rank. For example, beta=1/2, Q_1=1 and Q_d=(d+1)^(-2) for d>=2 satisfy the old strict tail margin, yet the exact rank ceil(3m/2-1) minus its unrounded value alternates between 0 and 1/2. This corrects the literal integer-o(1) wording of B01-T084 without changing its phase classification. If beta=1, then R_e(m)=2m-e for m>=e and hence R*(m)=2m-e eventually. If e=1, the factorwise inequality (1-beta)ell<=d-1 gives the all-m closed form R*(m)=R_1(m)=max{m,ceil((1+beta)m-1)} for every beta>0.",
        },
        {
            "id": "B01-T087",
            "name": "tail-free high-type elimination and the complete attainment dichotomy",
            "statement": "Fix any real s and take integers r=ceil((1+beta)m-s), or more generally r=(1+beta)m-s+O(1) with a fixed rounding bound; write ell_d=-log Q_d>=0. On d<=delta*m, the uniform expansion L_{m,d}=-ell_d-C*d^2/m+ds/(beta*m)+O(d/m+d^3/m^2+ds^2/m^2), C=(beta+1)/(2beta), holds, with bounded rank rounding absorbed into O(d/m). First use d^3/m^2<=delta*d^2/m to absorb the cubic error into half the negative quadratic term, then bound the remaining terms by K(d+1)/m. Choose D_0 with C*d^2/2>K(d+1) for all d>=D_0; all these types eventually dominate, without discarding an infinite set of attainers. On d>delta*m the global tail is -Omega(m)+O(1). Every fixed nonattainer separately has limit -ell_d<0. Therefore, if E is empty, all types eventually dominate at every fixed s. For any T, taking s=T+1 gives R*(m)<=ceil((1+beta)m-s)<=(1+beta)m-T eventually, so (1+beta)m-R*(m)->+infinity; B01-T083 makes the recoil o(m). Together with B01-T086 this proves, without any limsup Q_d<1 assumption, that the recoil is bounded exactly when E is nonempty and is unbounded exactly when E is empty. No convergence of the integer offset modulo rounding and no uniform unattained rate is asserted.",
        },
        {
            "id": "B01-T088",
            "name": "pure-geometric, critical-unattained, and delayed-attainment boundary models",
            "statement": "For A_d=gamma^d with gamma>0, beta=gamma, E=all positive integers, e=1, and R*(m)=max{m,ceil((1+gamma)m-1)} exactly for every m>=1; infinite attainment therefore does not itself create slow recoil. For beta=1 and A_d=Q_d=d/(d+1), E is empty although limsup Q_d=1, so 2m-R*(m)->+infinity and is o(m), with no rate claimed here. For A_1=1/2, A_2=1, and A_d=d/(d+1) (d>=3), beta=1, E={2}, and limsup Q_d=1; nevertheless R*(m)=2m-2 exactly for every m>=2. Indeed d=2 fails at 2m-3, while at 2m-2 type 1 has ratio m/(2(m-1))<=1 and every d>=2 has pure-geometric product at most 1 factorwise. These models show that attainment, not limsup Q_d<1, is the exact bounded-recoil criterion. Finite direct scans are semantic audits only; finite failures at small m in the critical model are retained and are not asymptotic counterexamples.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "tail-free attainment dichotomy and exact earliest-attainer reduction",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "geometric_root_variational_law_proved": True,
            "envelope_attainment_phase_transition_proved": True,
            "tail_free_attainment_phase_transition_proved": True,
            "limsup_one_attainment_phase_classified": True,
            "infinite_attainment_set_classified": True,
            "earliest_attainer_exact_reduction_proved": True,
            "real_threshold_integer_rounding_correction_proved": True,
            "literal_integer_offset_o1_for_every_beta": False,
            "first_type_saturation_exact_rank_classified": True,
            "pure_geometric_exact_rank_classified": True,
            "critical_unattained_model_classified": True,
            "delayed_attainment_exact_rank_classified": True,
            "general_earliest_attainer_all_m_reduction": False,
            "unattained_uniform_recoil_rate_classified": False,
            "critical_unattained_recoil_rate_classified": False,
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
            "optimal_envelope": "beta=sup_{d>=1}A_d^(1/d)<infinity; Q_d=A_d/beta^d<=1",
            "attainment_set": "E_beta={d>=1:Q_d=1}; e=min E_beta when nonempty",
            "fixed_attainer_recoil": "s_d(beta)=((d+1)+(d-1)beta)/2; c_d=-s_d",
            "exact_reduction": "R*(m)=R_e(m) for all sufficiently large m, without a tail condition",
            "attained_phase": "R*(m)=max{m,ceil(rho_e(m))} eventually, where rho_e(m)=(1+beta)m-s_e(beta)+o(1), even if E_beta is infinite",
            "unattained_phase": "R*(m)=(1+beta)m-omega_m, omega_m->+infinity and omega_m=o(m)",
            "rank_one_exact_rule": "if Q_1=1, R*(m)=max{m,ceil((1+beta)m-1)} for every m>=1",
            "unit_beta_exact_rule": "if beta=1 and E is nonempty, R*(m)=2m-min(E) eventually",
        },
        "tail_free_attainment_audit": model_audit(),
        "scope_boundary": "The exact eventual reduction for every nonempty attainment set and the tail-free bounded-versus-unbounded recoil dichotomy are proved, with the o(1) offset assigned to the real threshold before integer rounding. This does not assert literal integer-o(1) convergence for every real beta, an all-m reduction for every finite nonattaining prefix, a uniform or model-specific recoil rate when E is empty, exact finite-m ranks for the shifted-square model, all finite maximizers, the old cover-charge second instance, contact finite-m thresholds, unrestricted gap-(3m), arbitrary-gap multiplicities, a natural area partner, or the original problem.",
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
