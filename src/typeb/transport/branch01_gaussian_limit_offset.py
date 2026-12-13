#!/usr/bin/env python3
"""Branch 01, Round 027: Gaussian finite-family limiting offsets.

The arbitrary-parameter proofs are in the theorem text.  This module performs
only exact finite semantic audits; it reads no saved target, fits no formula,
and uses no solver.  Integer q is used solely for exact rational arithmetic.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

from . import branch01_gaussian_second_model as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-gaussian-limit-offset.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 27
DATE = "2026-12-13"
PREVIOUS_ROUND_COMMIT = None
PREVIOUS_ROUND_WITNESS_SHA256 = "5a3bf35726e0c7147cc86e54b774adda34d35f8ca19a8e08a043323f62127568"
BASE_MODELS = ("negative_critical", "zero_critical", "positive_critical", "noncritical_finite")
MODELS = BASE_MODELS + ("mixed_modification",)
MODIFIED_TYPES = (1, 2)


def limit_passes(q: int, d: int, coefficient: Fraction, offset: int) -> bool:
    """The exact limiting criterion, including the critical boundary sign."""
    require(type(q) is int and q >= 2 and type(d) is int and d >= 1 and
            type(coefficient) is Fraction and coefficient > 0 and
            type(offset) is int, (q, d, coefficient, offset))
    limit = previous.q_power(q, d * (offset + d))
    if coefficient < limit:
        return True
    if coefficient > limit:
        return False
    return offset + d >= 0


def eventual_offset_data(q: int, d: int, coefficient: Fraction) -> dict:
    """Nested-ceiling formula with the negative-critical correction."""
    e = previous.ceil_log_q(coefficient, q)
    base = previous.ceil_fraction(Fraction(e - d * d, d))
    critical_limit = previous.q_power(q, d * (base + d))
    critical = coefficient == critical_limit
    correction = int(critical and base + d < 0)
    offset = base + correction
    require(limit_passes(q, d, coefficient, offset), (q, d, coefficient, "upper limit"))
    require(not limit_passes(q, d, coefficient, offset - 1),
            (q, d, coefficient, "lower limit"))
    return {
        "base_offset": base,
        "eventual_offset": offset,
        "critical": critical,
        "critical_height": base + d if critical else None,
        "correction": correction,
        "log_ceiling": e,
    }


def model_coefficients(model: str) -> tuple[int, dict[int, Fraction]]:
    require(model in MODELS, model)
    if model == "negative_critical":
        return 2, {1: Fraction(1, 4)}
    if model == "zero_critical":
        return 2, {2: Fraction(1)}
    if model == "positive_critical":
        return 2, {2: Fraction(16)}
    if model == "noncritical_finite":
        return 3, {1: Fraction(1, 2), 2: Fraction(2), 3: Fraction(20)}
    return 2, {1: Fraction(1, 4), 2: Fraction(16), 3: Fraction(3), 4: Fraction(1)}


def modified_coefficients() -> dict[int, Fraction]:
    new = model_coefficients("mixed_modification")[1]
    new.update({1: Fraction(8), 2: Fraction(1)})
    return new


def model_m_values(model: str) -> tuple[int, ...]:
    coefficients = model_coefficients(model)[1]
    start = max(3, max(coefficients))
    return tuple(range(start, 9)) + (12, 16, 24)


def compare(left: Fraction, right: Fraction) -> int:
    return (left > right) - (left < right)


def family_certificate(model: str, coefficients: dict[int, Fraction], m: int,
                       variant: str = "old") -> dict:
    q, old = model_coefficients(model)
    require(m in model_m_values(model) and m >= max(coefficients), (model, m))
    require(all(type(d) is int and d >= 1 and type(a) is Fraction and a > 0
                for d, a in coefficients.items()), (model, "coefficients"))
    if variant == "old":
        require(coefficients == old, (model, "old family mismatch"))
    else:
        require(model == "mixed_modification" and variant == "new" and
                coefficients == modified_coefficients(), (model, "new family mismatch"))

    types = tuple(sorted(coefficients))
    offset_data = {d: eventual_offset_data(q, d, coefficients[d]) for d in types}
    offsets = {d: offset_data[d]["eventual_offset"] for d in types}
    base_offsets = {d: offset_data[d]["base_offset"] for d in types}
    fixed_ranks = []
    critical_checks = 0
    noncritical_checks = 0
    for d in types:
        direct = previous.fixed_type_rank(coefficients[d], q, m, d)
        require(direct == 2 * m + offsets[d], (model, variant, m, d, direct, offsets[d]))
        fixed_ranks.append(direct)
        require(limit_passes(q, d, coefficients[d], offsets[d]), (model, m, d, "limit pass"))
        require(not limit_passes(q, d, coefficients[d], offsets[d] - 1),
                (model, m, d, "limit minimality"))
        if offset_data[d]["critical"]:
            base = base_offsets[d]
            height = offset_data[d]["critical_height"]
            ratio = previous.gaussian_ratio(q, m, d, 2 * m + base)
            expected_sign = compare(Fraction(height), Fraction(0))
            require(compare(ratio, coefficients[d]) == expected_sign,
                    (model, variant, m, d, "critical sign", ratio, coefficients[d], height))
            critical_checks += 1
        else:
            noncritical_checks += 1

    family_offset = max(offsets.values())
    direct_family = previous.subset_family_rank(coefficients, q, m)
    require(direct_family == 2 * m + family_offset,
            (model, variant, m, direct_family, family_offset))
    require(direct_family == max(fixed_ranks), (model, variant, m, "finite maximum"))
    require(all(limit_passes(q, d, coefficients[d], family_offset) for d in types),
            (model, variant, m, "family upper criterion"))
    require(any(not limit_passes(q, d, coefficients[d], family_offset - 1) for d in types),
            (model, variant, m, "family lower criterion"))
    critical_types = [d for d in types if offset_data[d]["critical"]]
    return {
        "model": model, "variant": variant, "q": q, "m": m,
        "types": list(types),
        "coefficients": {str(d): str(coefficients[d]) for d in types},
        "base_offsets": {str(d): base_offsets[d] for d in types},
        "eventual_offsets": {str(d): offsets[d] for d in types},
        "critical_types": critical_types,
        "negative_critical_types": [d for d in critical_types
                                    if offset_data[d]["critical_height"] < 0],
        "zero_critical_types": [d for d in critical_types
                                if offset_data[d]["critical_height"] == 0],
        "positive_critical_types": [d for d in critical_types
                                    if offset_data[d]["critical_height"] > 0],
        "direct_fixed_ranks": fixed_ranks,
        "family_offset": family_offset,
        "naive_ceiling_offset": max(base_offsets.values()),
        "direct_family_rank": direct_family,
        "predicted_family_rank": 2 * m + family_offset,
        "critical_sign_checks": critical_checks,
        "noncritical_limit_checks": noncritical_checks,
        "fixed_type_checks": len(types),
        "exact_limit_criterion_verified": True,
        "exact_fixed_and_family_ranks_verified": True,
    }


def keeps_replay(m: int) -> bool:
    return m in (4, 8, 24)


def model_audit() -> dict:
    family_checks = 0
    fixed_checks = 0
    critical_checks = 0
    noncritical_checks = 0
    replays = []
    per_model = {}
    counterexample = None

    for model in BASE_MODELS:
        q, coefficients = model_coefficients(model)
        per_model[model] = 0
        for m in model_m_values(model):
            row = family_certificate(model, coefficients, m)
            family_checks += 1
            fixed_checks += row["fixed_type_checks"]
            critical_checks += row["critical_sign_checks"]
            noncritical_checks += row["noncritical_limit_checks"]
            per_model[model] += 1
            if model == "negative_critical" and m == 3:
                require(row["naive_ceiling_offset"] == -3 and row["family_offset"] == -2 and
                        row["direct_family_rank"] == 4, row)
                counterexample = {
                    "q": q, "d": 1, "coefficient": "1/4", "m": 3,
                    "naive_ceiling_offset": -3, "naive_predicted_rank": 3,
                    "actual_rank": row["direct_family_rank"], "actual_offset": -2,
                    "critical_height": -2,
                    "predicted_rank_is_admissible_and_fails": True,
                }
            if keeps_replay(m):
                replays.append(row)

    model = "mixed_modification"
    q, old = model_coefficients(model)
    new = modified_coefficients()
    per_model[model] = 0
    modification_rows = []
    for m in model_m_values(model):
        old_row = family_certificate(model, old, m, "old")
        new_row = family_certificate(model, new, m, "new")
        for row in (old_row, new_row):
            family_checks += 1
            fixed_checks += row["fixed_type_checks"]
            critical_checks += row["critical_sign_checks"]
            noncritical_checks += row["noncritical_limit_checks"]
            if keeps_replay(m):
                replays.append(row)
        require(all(new[d] != old[d] for d in MODIFIED_TYPES) and
                all(new[d] == old[d] for d in old if d not in MODIFIED_TYPES),
                (m, "modification support"))
        require(new[1] > old[1] and new[2] < old[2], (m, "not mixed"))
        predicted_change = new_row["family_offset"] - old_row["family_offset"]
        actual_change = new_row["direct_family_rank"] - old_row["direct_family_rank"]
        require(actual_change == predicted_change == 2,
                (m, actual_change, predicted_change))
        require(old_row["family_offset"] == 0 and new_row["family_offset"] == 2,
                (m, "mixed offsets"))
        modification_rows.append({
            "model": model, "q": q, "m": m, "modified_types": list(MODIFIED_TYPES),
            "old_offset": old_row["family_offset"], "new_offset": new_row["family_offset"],
            "old_rank": old_row["direct_family_rank"], "new_rank": new_row["direct_family_rank"],
            "predicted_eventual_change": predicted_change,
            "actual_change": actual_change,
            "exact_offset_variation_verified": True,
        })
        per_model[model] += 1

    require(counterexample is not None, "missing negative-critical counterexample")
    require(len(replays) == 18, len(replays))
    require(len(modification_rows) == len(model_m_values("mixed_modification")), "modification rows")
    return {
        "exact_finite_family_rank_checks": family_checks,
        "fixed_type_eventual_rank_checks": fixed_checks,
        "critical_exact_sign_checks": critical_checks,
        "noncritical_limit_checks": noncritical_checks,
        "finite_modification_rank_pairs": len(modification_rows),
        "per_model_family_rows": per_model,
        "rank_replays": replays,
        "modification_replays": modification_rows,
        "naive_ceiling_counterexample": counterexample,
        "finite_audits_are_not_the_general_proof": True,
        "finite_results_are_not_used_to_fit_formulas": True,
        "integer_q_is_an_exact_audit_specialization_of_real_q_gt_1": True,
        "violations": 0,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T097",
            "name": "Gaussian fixed-type limiting offset and exact critical sign trichotomy",
            "statement": "For every real q>1, fixed d>=1 and A>0, H_{m,d,q}(2m+s)->q^(d(s+d)) for each fixed integer s. Put theta=log_q(A)/d-d and u=ceil(theta). If theta is nonintegral, the eventual first-rank offset is u. If theta=u is integral, then A=q^(d(u+d)) and, with h=u+d, H_{m,d,q}(2m+u)/A=product_{t=1}^d(q^(m-d+t)-q^(-h))/(q^(m-d+t)-1), which is >1 for h>0, =1 for h=0, and <1 for h<0. Hence R_{q,d}(m;A)=2m+s_{q,d}(A) for all sufficiently large m, where s=u+1_{theta integral and u+d<0}. The negative-critical correction is necessary: q=2,d=1,A=1/4 has naive offset -3 but actual eventual offset -2; already at m=3 the admissible predicted rank 3 fails and the actual rank is 4. This is an arbitrary-parameter eventual theorem, not an all-m pointwise classification.",
        },
        {
            "id": "B01-T098",
            "name": "Arbitrary finite-family limiting offset and exact finite-modification variation",
            "statement": "For any fixed nonempty finite type set D and arbitrary positive A_d, let S_q(D,A)=max_{d in D}s_{q,d}(A_d). For all sufficiently large m, the finite-family first rank is exactly 2m+S_q(D,A), and any maximizer fails at the preceding offset. Equivalently, S is the least integer s such that every d satisfies A_d<q^(d(s+d)), or A_d=q^(d(s+d)) with s+d>=0. If arbitrary positive replacements are made on the same finite D, the old/new rank difference is eventually the explicit constant S_q(D,new_A)-S_q(D,A). For q=2,D={1,2,3,4}, changing (A_1,A_2) from (1/4,16) to (8,1) while leaving A_3=3,A_4=1 unchanged changes the finite-family offset from 0 to 2 and the eventual rank difference is exactly 2. Infinite-family tail sealing and arbitrary all-m pointwise ranks are not claimed.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "Gaussian finite-family limiting offsets and exact critical signs",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "previous_round_commit_available": False,
            "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
            "rounds_022_through_026_uncommitted_due_to_missing_git_metadata": True,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "gaussian_q_binomial_second_model_proved": True,
            "gaussian_two_sided_product_envelope_proved": True,
            "gaussian_root_independent_bounded_shift_proved": True,
            "gaussian_finite_modification_migration_proved": True,
            "second_independent_model_classified": True,
            "second_independent_model_migration_completed": True,
            "gaussian_fixed_type_limit_offset_classified": True,
            "gaussian_critical_limit_sign_classified": True,
            "gaussian_finite_family_limit_offset_classified": True,
            "gaussian_finite_family_modification_offset_variation_proved": True,
            "gaussian_infinite_family_limit_offset_classified": False,
            "second_independent_model_pointwise_first_rank_classified": False,
            "second_independent_model_variational_recoil_law_classified": False,
            "binomial_root_slope_formula_transferred_verbatim": False,
            "arbitrary_finite_coefficient_decrease_classified": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "limit": "H_{m,d,q}(2m+s)->q^(d(s+d))",
            "uncorrected_offset": "u=ceil(log_q(A)/d-d)",
            "corrected_offset": "s=u+1_{theta integral and u+d<0}",
            "critical_sign": "H(2m+u)/A is >1, =1, or <1 according as u+d is positive, zero, or negative",
            "finite_family": "R_{q,D,A}(m)=2m+max_d s_{q,d}(A_d) eventually",
            "finite_modification": "eventual old/new rank change equals the difference of finite-family offsets",
            "boundary": "fixed types and fixed finite families only; no infinite-family tail sealing or all-m classification",
        },
        "gaussian_limit_offset_audit": model_audit(),
        "scope_boundary": "The limit, critical trichotomy, fixed-type eventual rank, arbitrary finite-family offset, and same-finite-support modification formula are proved for arbitrary real q>1 and positive coefficients. Integer q audits use exact arithmetic. The naive ceiling law is false in the negative-critical case and is retained with a minimal admissible counterexample. Infinite Gaussian families, arbitrary all-m pointwise ranks, the original binomial variational law, and the original problem remain open. No cloud operation is performed and no Round-028 work is started.",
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
