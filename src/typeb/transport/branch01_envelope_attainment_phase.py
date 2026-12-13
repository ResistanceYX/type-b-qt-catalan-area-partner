#!/usr/bin/env python3
"""Branch 01, Round 020: geometric-root envelope attainment phases.

The arbitrary-parameter results are proved in the accompanying theorem text.
This module only replays rational constants, exact d=1 thresholds, model
normalizations, and integer dominance; finite audits are not the general proof.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_log_power_refined_recoil as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-envelope-attainment-phase.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 20
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = "e783a41310f1468ff18b94efc773df8f7ac98a57"
MODELS = ("shifted_square", "boundary", "single_point_excitation")
SAMPLE_M = (1, 2, 3, 16, 64)


def positive_rational(value: Fraction) -> Fraction:
    value = Fraction(value)
    require(value > 0, value)
    return value


def envelope_offset(beta: Fraction, d: int) -> Fraction:
    """c_d(beta)=-((d+1)+(d-1)*beta)/2."""
    beta = positive_rational(beta)
    require(type(d) is int and d >= 1, d)
    return -((d + 1) + (d - 1) * beta) / 2


def attainment_constant(beta: Fraction, attainers) -> Fraction:
    """Maximum c_d on a nonempty finite attainment set."""
    attainers = tuple(attainers)
    require(attainers, "empty attainment set")
    require(all(type(d) is int and d >= 1 for d in attainers), attainers)
    return max(envelope_offset(beta, d) for d in attainers)


def ceil_fraction(value: Fraction) -> int:
    value = Fraction(value)
    return -((-value.numerator) // value.denominator)


def rank_one_first_rank(beta: Fraction, m: int) -> int:
    """Exact first rank for A_1=beta, with the r>=m domain made explicit."""
    beta = positive_rational(beta)
    require(type(m) is int and m >= 1, m)
    return max(m, ceil_fraction((1 + beta) * m - 1))


def validate_indices(m: int, d: int, r: int) -> None:
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (m, d, r))


def rank_one_dominates(beta: Fraction, m: int, r: int) -> bool:
    beta = positive_rational(beta)
    validate_indices(m, 1, r)
    return (beta.numerator * math.comb(r, m - 1) <=
            beta.denominator * math.comb(r, m))


def normalized_prefactor(model: str, d: int) -> Fraction:
    """Q_d^(beta) for the three models, at their respective optimal beta."""
    require(model in MODELS and type(d) is int and d >= 1, (model, d))
    if model == "shifted_square":
        return Fraction(1, (d + 1) ** 2)
    if model == "boundary":
        return Fraction(1, d * d)
    if d == 1:
        return Fraction(1)
    return Fraction(1, 4 ** d * (d + 1) ** 2)


def model_dominates(model: str, m: int, d: int, r: int) -> bool:
    """Integer cross-multiplication for boundary and excited models."""
    validate_indices(m, d, r)
    if model == "boundary":
        return math.comb(r, m - d) <= d * d * math.comb(r, m)
    require(model == "single_point_excitation", model)
    if d == 1:
        return 4 * math.comb(r, m - 1) <= math.comb(r, m)
    return math.comb(r, m - d) <= (d + 1) ** 2 * math.comb(r, m)


def exact_model_rank(model: str, m: int) -> int:
    """Replay a proved formula, rather than infer it from a saved target."""
    require(model in ("boundary", "single_point_excitation") and
            type(m) is int and m >= 1, (model, m))
    rank = 2 * m - 1 if model == "boundary" else 5 * m - 1
    require(all(model_dominates(model, m, d, rank) for d in range(1, m + 1)),
            (model, m, rank, "upper"))
    if rank > m:
        require(not model_dominates(model, m, 1, rank - 1),
                (model, m, rank - 1, "d=1 obstruction"))
    return rank


def model_audit() -> dict:
    difference_checks = 0
    for beta in (Fraction(1, 3), Fraction(1), Fraction(2), Fraction(4)):
        for d in range(1, 13):
            require(envelope_offset(beta, d + 1) - envelope_offset(beta, d) ==
                    -(1 + beta) / 2, (beta, d, "offset difference"))
            difference_checks += 1

    attainment_checks = 0
    for beta in (Fraction(1, 2), Fraction(1), Fraction(4)):
        for attainers in ((1,), (1, 2, 5), (9, 4, 2), (7, 3)):
            constant = attainment_constant(beta, attainers)
            require(constant == envelope_offset(beta, min(attainers)),
                    (beta, attainers, "earliest attainer"))
            attainment_checks += 1

    rank_one_checks = 0
    for beta in (Fraction(1, 16), Fraction(1, 3), Fraction(1),
                 Fraction(2), Fraction(4), Fraction(17, 4)):
        for m in range(1, 33):
            rank = rank_one_first_rank(beta, m)
            require(rank == max(m, ceil_fraction((1 + beta) * m - 1)),
                    (beta, m, rank))
            for r in (rank, rank - 1):
                if r < m:
                    continue
                direct = rank_one_dominates(beta, m, r)
                crossed = beta.numerator * m <= beta.denominator * (r - m + 1)
                require(direct == crossed, (beta, m, r, "rank-one equivalence"))
            require(rank_one_dominates(beta, m, rank), (beta, m, rank))
            require(rank == m or not rank_one_dominates(beta, m, rank - 1),
                    (beta, m, rank, "minimal"))
            rank_one_checks += 1

    normalization_checks = 0
    attainers = {"shifted_square": [], "boundary": [1],
                 "single_point_excitation": [1]}
    for model in MODELS:
        for d in range(1, 65):
            q = normalized_prefactor(model, d)
            require(0 < q <= 1, (model, d, q))
            require((q == 1) == (d in attainers[model]),
                    (model, d, q, "attainment"))
            normalization_checks += 1
    for d in range(2, 65):
        require(normalized_prefactor("single_point_excitation", d) *
                4 ** d * (d + 1) ** 2 == 1, (d, "excited tail"))

    geometric_checks = 0
    gamma, b = Fraction(3, 2), Fraction(2)
    for d in range(1, 17):
        require((gamma / b) ** d == Fraction(3, 4) ** d < 1,
                (d, "arbitrary-base decay"))
        require((gamma / gamma) ** d == 1, (d, "optimal-base attainment"))
        geometric_checks += 1

    exact_rows = []
    exact_counts = {"boundary": 0, "single_point_excitation": 0}
    for model in exact_counts:
        for m in range(1, 65):
            rank = exact_model_rank(model, m)
            if m in SAMPLE_M:
                exact_rows.append({"model": model, "core_count": m,
                                   "first_uniform_rank": rank})
            exact_counts[model] += 1

    return {
        "offset_difference_checks": difference_checks,
        "attainment_set_checks": attainment_checks,
        "rank_one_threshold_checks": rank_one_checks,
        "normalized_prefactor_checks": normalization_checks,
        "pure_geometric_normalization_counterexample_checks": geometric_checks,
        "model_attainers": attainers,
        "attainment_constants": {
            "boundary": str(attainment_constant(Fraction(1), [1])),
            "single_point_excitation": str(attainment_constant(Fraction(4), [1])),
        },
        "boundary_exact_rank_checks": exact_counts["boundary"],
        "single_point_excitation_exact_rank_checks":
            exact_counts["single_point_excitation"],
        "exact_rank_replays": exact_rows,
        "finite_audits_are_not_the_general_phase_proof": True,
        "violations": 0,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T083",
            "name": "geometric-root variational law for arbitrary positive coefficients",
            "statement": "For every positive A_d with beta=sup_d A_d^(1/d)<infty, R*(m)/m->1+beta. Indeed A_d<=beta^d gives R*(m)<=ceil((1+beta)m), while every fixed d gives R*(m)>=R_d(m) and R_d(m)/m->1+A_d^(1/d); taking liminf in m and then supremum in d matches the upper bound. No prefactor asymptotic or tail-margin hypothesis is needed. If A_d=beta^d, then also R*(m)>=(1+beta)m+c_d(beta)+o(1), with c_d(beta)=-((d+1)+(d-1)beta)/2.",
        },
        {
            "id": "B01-T084",
            "name": "constant-offset versus unbounded-recoil attainment phase law",
            "statement": "Normalize Q_d=A_d/beta^d<=1 and assume limsup_{d->infty}Q_d<1. For every fixed real s and integer r=(1+beta)m-s+o(1), all nonattaining types eventually dominate uniformly: finitely many fixed types have negative log-margin; on D<d<=delta*m the cubic error is first absorbed by -C*d^2/m and then delta is shrunk; on d>delta*m the global tail is -Omega(m)+O(1). If the attainment set E is nonempty, it is finite and R*(m)=(1+beta)m+C_beta+o(1), where C_beta=max_{d in E}c_d(beta)=c_{min E}(beta). The two epsilon ranks give the upper and lower bounds. If E is empty, (1+beta)m-R*(m)->+infty and, by B01-T083, this recoil is o(m); no uniform rate is asserted.",
        },
        {
            "id": "B01-T085",
            "name": "three square-tail models and two exact all-m rank formulas",
            "statement": "For A_d=(d+1)^(-2), beta=1 and no type attains the envelope, so 2m-R*(m)->+infty; round 019 supplies the sharper sqrt(m*log(m)) rate and log-log correction. For A_d=d^(-2), E={1}, c_1(1)=-1, and R*(m)=2m-1 exactly for every m>=1. For A_1=4 and A_d=(d+1)^(-2) (d>=2), beta=4, E={1}, c_1(4)=-1, and R*(m)=5m-1 exactly: d=1 is equivalent to r>=5m-1, and every d>=2 has A_d<=1 and dominates at 5m-1>=2m. Pure geometric A_d=gamma^d shows why normalization must use the optimal beta: at any b>gamma the old ratios tend to zero, yet all Q_d^(gamma)=1 and the attainment set is infinite.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "geometric-root variational law and envelope attainment phases",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "geometric_root_variational_law_proved": True,
            "envelope_attainment_phase_transition_proved": True,
            "three_square_tail_models_classified": True,
            "earliest_attainer_constant_principle_proved": True,
            "limsup_one_attainment_phase_classified": False,
            "infinite_attainment_set_classified": False,
            "unattained_uniform_recoil_rate_classified": False,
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
            "attainment_set": "E_beta={d>=1:Q_d=1}",
            "fixed_attainer_offset": "c_d(beta)=-((d+1)+(d-1)*beta)/2",
            "attained_phase": "R*(m)=(1+beta)m+c_{min E_beta}(beta)+o(1)",
            "unattained_phase": "R*(m)=(1+beta)m-omega_m, omega_m->+infinity and omega_m=o(m)",
            "rank_one_exact_rule": "for A_1=beta, R_1(m)=max{m,ceil((1+beta)m-1)}; for integer m>=1 and beta>0 the outer max is redundant but retained as an explicit domain guard",
        },
        "envelope_attainment_audit": model_audit(),
        "scope_boundary": "The arbitrary positive-coefficient first-order law and the strict normalized-tail-margin phase law are proved. This does not classify limsup Q_d=1, infinite attainment sets, a uniform recoil rate in the unattained phase, exact finite-m ranks for the shifted-square model, all finite maximizers, the old cover-charge second instance, contact finite-m thresholds, unrestricted gap-(3m), arbitrary-gap multiplicities, a natural area partner, or the original problem.",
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
