#!/usr/bin/env python3
"""Branch 01, Round 024: exact finite-prefix and finite-excitation corrections.

The arbitrary-parameter theorems are proved in the accompanying text. This
module performs exact rational/integer semantic audits only. It never reads a
saved target, fits a formula, or calls a solver to manufacture a candidate.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_general_recoil_variational_law as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-finite-prefix-excitation.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 24
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = None
PREVIOUS_ROUND_WITNESS_SHA256 = "a4c5e701a5623cac95da1b40ba38cd98c97aa91b1f37c2e8d93477a9d87c8ac0"
BETA_VALUES = (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4))
E_VALUES = (2, 3, 5)
PREFIX_REPLAY_M = (3, 4, 8, 16, 32)
EXCITATION_MODELS = ("single", "multi_above", "multi_below")


def ceil_fraction(value: Fraction) -> int:
    return -((-value.numerator) // value.denominator)


def validate_indices(m: int, d: int, r: int) -> None:
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (m, d, r))


def coefficient_dominates(coefficient: Fraction, m: int, d: int, r: int) -> bool:
    validate_indices(m, d, r)
    require(type(coefficient) is Fraction and coefficient > 0, coefficient)
    return (coefficient.numerator * math.comb(r, m - d) <=
            coefficient.denominator * math.comb(r, m))


def fixed_type_rank(coefficient: Fraction, m: int, d: int) -> int:
    """Direct increasing scan for one fixed type, without a candidate formula."""
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m, (m, d))
    r = m
    while not coefficient_dominates(coefficient, m, d, r):
        r += 1
    return r


def family_rank(coefficients: dict[int, Fraction], m: int) -> int:
    """Direct increasing scan of the actual finite family at core count m."""
    require(type(m) is int and m >= 1 and set(coefficients) == set(range(1, m + 1)),
            (m, "coefficient domain"))
    r = m
    while not all(coefficient_dominates(coefficients[d], m, d, r)
                  for d in range(1, m + 1)):
        r += 1
    return r


def prefix_coefficients(beta: Fraction, e: int, m: int) -> dict[int, Fraction]:
    """Q_d=1/2 before e, Q_e=1, and Q_d=d/(d+1) after e."""
    require(type(beta) is Fraction and beta > 0 and type(e) is int and e >= 2 and
            type(m) is int and m >= e, (beta, e, m))
    result = {}
    for d in range(1, m + 1):
        q = Fraction(1, 2) if d < e else Fraction(1) if d == e else Fraction(d, d + 1)
        result[d] = beta ** d * q
    return result


def prefix_m_values(e: int) -> tuple[int, ...]:
    return tuple(range(e, 17)) + (24, 32)


def prefix_certificate(beta: Fraction, e: int, m: int,
                       keep_row: bool = False) -> tuple[dict | None, int]:
    coefficients = prefix_coefficients(beta, e, m)
    attainer_rank = fixed_type_rank(coefficients[e], m, e)
    lower = max(m, ceil_fraction((1 + beta) * m - (beta + 1) * e - 1))
    require(attainer_rank >= lower, (beta, e, m, attainer_rank, lower))

    suffix_checks = 0
    for d in range(e, m):
        require(beta * (m - d) <= attainer_rank - m + d + 1,
                (beta, e, m, d, "geometric recurrence"))
        require(coefficient_dominates(coefficients[d + 1], m, d + 1, attainer_rank),
                (beta, e, m, d + 1, "suffix dominance"))
        suffix_checks += 1
    require(coefficient_dominates(coefficients[e], m, e, attainer_rank),
            (beta, e, m, "attainer"))

    prefix_ranks = [fixed_type_rank(coefficients[d], m, d) for d in range(1, e)]
    predicted = max([attainer_rank] + prefix_ranks)
    actual = family_rank(coefficients, m)
    require(actual == predicted, (beta, e, m, actual, predicted))
    if not keep_row:
        return None, suffix_checks
    return {
        "beta": str(beta), "earliest_attainer": e, "core_count": m,
        "attainer_rank": attainer_rank, "suffix_lower_bound": lower,
        "prefix_ranks": prefix_ranks, "predicted_rank": predicted,
        "direct_full_rank": actual, "suffix_dominance_checks": suffix_checks,
        "exact_max_formula_verified": True,
    }, suffix_checks


def prefix_audit() -> dict:
    checks = 0
    suffix_checks = 0
    rows = []
    for beta in BETA_VALUES:
        for e in E_VALUES:
            for m in prefix_m_values(e):
                row, suffix = prefix_certificate(beta, e, m, m in PREFIX_REPLAY_M)
                if row is not None:
                    rows.append(row)
                checks += 1
                suffix_checks += suffix
    require(checks == 188, checks)
    require(len(rows) == 52, len(rows))
    return {
        "exact_prefix_rank_checks": checks,
        "suffix_recursive_and_dominance_checks": suffix_checks,
        "prefix_rank_replays": rows,
        "old_minimal_counterexample_retained": True,
        "all_m_attainer_suffix_certificate_checked": True,
        "violations": 0,
    }


def excitation_data(model: str, m: int) -> tuple[dict[int, Fraction], dict[int, Fraction], tuple[int, ...]]:
    require(model in EXCITATION_MODELS and type(m) is int and m >= 1, (model, m))
    if model == "single":
        base = {d: Fraction(1, (d + 1) ** 2) for d in range(1, m + 1)}
        excited_types = (1,)
        changes = {1: Fraction(4)}
    elif model == "multi_above":
        require(m >= 5, m)
        base = {d: Fraction(d, d + 1) for d in range(1, m + 1)}
        excited_types = (1, 3, 5)
        changes = {1: Fraction(2), 3: Fraction(3, 2), 5: Fraction(4)}
    else:
        require(m >= 3, m)
        base = {d: Fraction(2) ** d / (d + 1) for d in range(1, m + 1)}
        excited_types = (1, 2, 3)
        changes = {1: Fraction(3, 2), 2: Fraction(2), 3: Fraction(3)}
    excited = dict(base)
    excited.update(changes)
    require(all(excited[d] >= base[d] for d in excited_types), (model, "not an excitation"))
    require(all(excited[d] == base[d] for d in base if d not in excited_types),
            (model, "unexpected modification"))
    return base, excited, excited_types


def excitation_m_values(model: str) -> tuple[int, ...]:
    if model == "single":
        return tuple(range(1, 33)) + (64,)
    if model == "multi_above":
        return tuple(range(5, 33))
    return tuple(range(3, 33))


def excitation_certificate(model: str, m: int,
                           keep_row: bool = False) -> dict | None:
    base, excited, excited_types = excitation_data(model, m)
    base_rank = family_rank(base, m)
    excited_ranks = [fixed_type_rank(excited[d], m, d) for d in excited_types]
    predicted = max([base_rank] + excited_ranks)
    actual = family_rank(excited, m)
    require(actual == predicted, (model, m, actual, predicted))
    if model == "single":
        require(base_rank <= 2 * m and excited_ranks == [5 * m - 1],
                (m, base_rank, excited_ranks))
        require(actual == 5 * m - 1, (m, actual))
    if not keep_row:
        return None
    return {
        "model": model, "core_count": m, "base_rank": base_rank,
        "excited_types": list(excited_types), "excited_fixed_ranks": excited_ranks,
        "predicted_rank": predicted, "direct_excited_rank": actual,
        "exact_max_formula_verified": True,
    }


def excitation_audit() -> dict:
    checks = 0
    rows = []
    per_model = {}
    for model in EXCITATION_MODELS:
        count = 0
        for m in excitation_m_values(model):
            keep = ((model == "single" and m in (1, 2, 4, 16, 32, 64)) or
                    (model == "multi_above" and m in (5, 6, 8, 16, 32)) or
                    (model == "multi_below" and m in (3, 4, 8, 16, 32)))
            row = excitation_certificate(model, m, keep)
            if row is not None:
                rows.append(row)
            checks += 1
            count += 1
        per_model[model] = count
    require(checks == 91 and len(rows) == 16, (checks, len(rows)))
    return {
        "exact_excitation_rank_checks": checks,
        "per_model_excitation_rank_checks": per_model,
        "excitation_rank_replays": rows,
        "single_point_closed_form_checks": per_model["single"],
        "finite_excitation_max_formula_checked": True,
        "violations": 0,
    }


def model_audit() -> dict:
    prefix = prefix_audit()
    excitation = excitation_audit()
    return {
        "exact_rank_checks": prefix["exact_prefix_rank_checks"] +
                             excitation["exact_excitation_rank_checks"],
        "finite_nonattained_prefix_audit": prefix,
        "finite_excitation_audit": excitation,
        "finite_audits_are_not_the_general_proof": True,
        "finite_results_are_not_used_to_fit_formulas": True,
        "violations": 0,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T091",
            "name": "all-m exact correction by a finite nonattained prefix",
            "statement": "For arbitrary positive A_d with finite optimal root beta and Q_d=A_d/beta^d<=1, let e=min{d:Q_d=1}. For every m>=e, not merely eventually, put B_e(m)=max{m,ceil((1+beta)m-(beta+1)e-1)}. Then R_e(m)>=B_e(m): below B_e(m), every factor in the exact type-e product is bounded below by a common ratio greater than 1. At r=R_e(m), the geometric recursion G_(d+1)/G_d=beta(m-d)/(r-m+d+1) is at most 1 at d=e and decreases with d, so Q_dG_d<=G_d<=G_e<=1 for every d>=e, without a tail margin. Consequently R*(m)=max{R_e(m),max_{1<=d<e}R_d(m)} exactly for every m>=e, with the empty prefix omitted when e=1. The same statement works with e_m=min(E_intersection_[1,m]) whenever an attainer is available. Since fixed prefix Q_d<1 vanish asymptotically at R_e/m->1+beta, this recovers the eventual Round-021 reduction, but the all-m formula retains every finite-prefix delay. In the old example beta=1, Q_1=Q_2=1/2, Q_3=1, m=3, the formula gives max{3,4,4}=4; hence R*=R_e for all m remains false.",
        },
        {
            "id": "B01-T092",
            "name": "exact finite-excitation correction and optimal-root phase change",
            "statement": "Let Atilde_d>=A_d on a finite set F and Atilde_d=A_d elsewhere. For every m>=max F, the exact new first rank is max{R_A*(m),max_{d in F} Rtilde_d(m)}. Pointwise increase preserves an old obstruction at R_A*(m)-1, giving the lower bound; at or above R_A*(m), all unmodified types dominate, and upward closure of the finitely many excited fixed types gives equality and minimality. For m<max F, replace F by its available subset. If b_d=Atilde_d^(1/d) and b_max<beta, then the new and old full ranks are eventually exactly equal. If b_max>beta, the new optimal root is b_max and the eventual attainer is the least d in F with b_d=b_max. If b_max=beta, those types join the old attainment set and the least new-or-old attainer governs eventually; an unattained base can thereby become bounded-recoil. For base A_d=(d+1)^(-2), beta=1 and R_A*(m)<=2m, the single excitation Atilde_1=4 has Rtilde_1(m)=5m-1 by 4m<=r-m+1, so the exact maximum formula recovers R_Atilde*(m)=5m-1 for every m>=1. Arbitrary finite coefficient decreases are not covered by the old-rank lower bound and are not classified here.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "exact finite nonattained-prefix and finite-excitation corrections",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "previous_round_commit_available": False,
            "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
            "rounds_022_and_023_uncommitted_due_to_missing_git_metadata": True,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "general_tail_loss_variational_law_proved": True,
            "unattained_uniform_recoil_rate_classified": True,
            "general_finite_prefix_correction_classified": True,
            "finite_nonattained_prefix_exact_correction_proved": True,
            "finite_excitation_exact_correction_proved": True,
            "general_earliest_attainer_all_m_reduction": False,
            "arbitrary_finite_coefficient_decrease_classified": False,
            "critical_unattained_pointwise_first_rank_classified": False,
            "second_independent_model_classified": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "suffix_guard": "B_e(m)=max{m,ceil((1+beta)m-(beta+1)e-1)}<=R_e(m)",
            "prefix_formula": "R*(m)=max{R_e(m),max_{d<e}R_d(m)} for every m>=e",
            "excitation_formula": "R_Atilde*(m)=max{R_A*(m),max_{d in F}Rtilde_d(m)} for every m>=max F",
            "single_point_recovery": "base (d+1)^(-2) with Atilde_1=4 gives R*(m)=5m-1 for all m",
            "rounding_scope": "all formulas here are exact integer first ranks with the stated domains",
        },
        "finite_prefix_excitation_audit": model_audit(),
        "scope_boundary": "The finite nonattained-prefix and finite-excitation formulas are exact on their stated domains. They do not assert R*=R_e at every initial value, classify arbitrary coefficient decreases, give an all-m closed form for every unattained sequence, transfer to a second independent model, or solve the original problem. Rounds 022-024 have no fabricated local commits because Git metadata is absent.",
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
