#!/usr/bin/env python3
"""Branch 01, Round 026: migration to a Gaussian q-binomial rank model.

The arbitrary-order proofs are in the theorem text.  This module performs
only exact finite semantic audits; it reads no saved target, fits no formula,
and uses no solver.  Integer q is used here solely to obtain exact arithmetic.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import sys

from . import branch01_finite_modification_core as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-gaussian-second-model.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 26
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = None
PREVIOUS_ROUND_WITNESS_SHA256 = "dc68d498db20a62f1408e70042a21d7c3ab4727a739659de7b9ba8dbec25d334"
MODELS = ("unit_decrease", "unit_excitation", "root_change_mixed", "general_mixed")
PRODUCT_TRUNCATION = 8


def ceil_fraction(value: Fraction) -> int:
    return -((-value.numerator) // value.denominator)


def q_power(q: int, exponent: int) -> Fraction:
    require(type(q) is int and q >= 2 and type(exponent) is int, (q, exponent))
    if exponent >= 0:
        return Fraction(q ** exponent)
    return Fraction(1, q ** (-exponent))


def ceil_log_q(value: Fraction, q: int) -> int:
    """Least integer e with q**e >= value, using exact rational arithmetic."""
    require(type(value) is Fraction and value > 0, value)
    exponent = 0
    while q_power(q, exponent) < value:
        exponent += 1
    while q_power(q, exponent - 1) >= value:
        exponent -= 1
    return exponent


@lru_cache(maxsize=None)
def product_lower_bound(q: int) -> Fraction:
    """Positive rational lower bound for the infinite q-Pochhammer product."""
    require(type(q) is int and q >= 2, q)
    finite = Fraction(1)
    for j in range(1, PRODUCT_TRUNCATION + 1):
        finite *= 1 - Fraction(1, q ** j)
    tail = 1 - Fraction(1, (q - 1) * q ** PRODUCT_TRUNCATION)
    require(0 < tail < 1 and 0 < finite < 1, (q, "product bound"))
    return finite * tail


@lru_cache(maxsize=None)
def gaussian_ratio(q: int, m: int, d: int, r: int) -> Fraction:
    """[r choose m]_q/[r choose m-d]_q as a product of d factors."""
    require(type(q) is int and q >= 2, q)
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (q, m, d, r))
    value = Fraction(1)
    for t in range(1, d + 1):
        value *= Fraction(q ** (r - m + t) - 1, q ** (m - d + t) - 1)
    require(value > 0, (q, m, d, r))
    return value


def coefficient_dominates(coefficient: Fraction, q: int, m: int, d: int, r: int) -> bool:
    require(type(coefficient) is Fraction and coefficient > 0, coefficient)
    ratio = gaussian_ratio(q, m, d, r)
    return (coefficient.numerator * ratio.denominator <=
            coefficient.denominator * ratio.numerator)


def fixed_type_rank(coefficient: Fraction, q: int, m: int, d: int) -> int:
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m, (m, d))
    r = m
    while not coefficient_dominates(coefficient, q, m, d, r):
        r += 1
    return r


def subset_family_rank(coefficients: dict[int, Fraction], q: int, m: int) -> int:
    """Direct increasing scan; the empty available subfamily has rank m."""
    require(type(m) is int and m >= 1 and type(q) is int and q >= 2, (q, m))
    require(all(type(d) is int and 1 <= d <= m and type(a) is Fraction and a > 0
                for d, a in coefficients.items()), (q, m, "subfamily"))
    r = m
    while not all(coefficient_dominates(a, q, m, d, r)
                  for d, a in coefficients.items()):
        r += 1
    return r


def fixed_upper_offset(q: int, d: int, coefficient: Fraction, c: Fraction) -> int:
    exponent = ceil_log_q(coefficient / c, q)
    return max(0, ceil_fraction(Fraction(exponent - d * d, d)))


def fixed_lower_bound(q: int, m: int, d: int, coefficient: Fraction,
                      c: Fraction) -> int:
    exponent = ceil_log_q(c * coefficient, q)
    offset = ceil_fraction(Fraction(exponent - d * d, d))
    return max(m, 2 * m + offset)


def family_upper_offset(q: int, envelope: Fraction, c: Fraction) -> int:
    """A proof-derived U with envelope <= c*q**(U+1)."""
    require(type(envelope) is Fraction and envelope > 0, envelope)
    return max(0, ceil_log_q(envelope / c, q) - 1)


def model_m_values(model: str) -> tuple[int, ...]:
    require(model in MODELS, model)
    if model in ("unit_decrease", "unit_excitation"):
        return tuple(range(1, 25)) + (32, 48)
    if model == "root_change_mixed":
        return tuple(range(4, 25)) + (32, 48)
    return tuple(range(3, 25)) + (32, 48)


def modification_data(model: str, m: int) -> tuple[
        int, dict[int, Fraction], dict[int, Fraction], tuple[int, ...], Fraction, Fraction]:
    require(model in MODELS and m in model_m_values(model), (model, m))
    if model == "unit_decrease":
        q = 2
        old = {d: Fraction(1) for d in range(1, m + 1)}
        changed = {1: Fraction(1, 4)}
        modified = (1,)
        old_envelope = new_envelope = Fraction(1)
    elif model == "unit_excitation":
        q = 3
        old = {d: Fraction(1) for d in range(1, m + 1)}
        changed = {1: Fraction(q)}
        modified = (1,)
        old_envelope, new_envelope = Fraction(1), Fraction(q)
    elif model == "root_change_mixed":
        q = 2
        old = {d: (Fraction(16) if d == 1 else Fraction(2) ** d / (d + 1))
               for d in range(1, m + 1)}
        changed = {1: Fraction(1, 4), 2: Fraction(8), 4: Fraction(1, 5)}
        modified = (1, 2, 4)
        old_envelope, new_envelope = Fraction(16), Fraction(3)
    else:
        q = 5
        old = {d: Fraction(3, 2) ** d for d in range(1, m + 1)}
        changed = {1: Fraction(4), 2: Fraction(1, 5), 3: Fraction(27, 2)}
        modified = (1, 2, 3)
        old_envelope, new_envelope = Fraction(3, 2), Fraction(4)
    new = dict(old)
    new.update(changed)
    require(all(new[d] == old[d] for d in old if d not in modified),
            (model, "core changed"))
    require(all(new[d] > 0 for d in modified), (model, "nonpositive modification"))
    require(all(a <= old_envelope ** d for d, a in old.items()),
            (model, m, "old envelope"))
    require(all(a <= new_envelope ** d for d, a in new.items()),
            (model, m, "new envelope"))
    return q, old, new, modified, old_envelope, new_envelope


def envelope_certificate(q: int, m: int, coefficients: dict[int, Fraction],
                         envelope: Fraction, direct_rank: int) -> dict:
    """Audit the all-m two-sided envelope without evaluating an infinite product."""
    c = product_lower_bound(q)
    upper_offset = family_upper_offset(q, envelope, c)
    upper = 2 * m + upper_offset
    require(coefficients, (q, m, "empty full family"))
    for d, coefficient in coefficients.items():
        exponent = d * upper_offset + d * d
        require(coefficient <= c * q_power(q, exponent),
                (q, m, d, "sufficient product envelope"))
        require(coefficient_dominates(coefficient, q, m, d, upper),
                (q, m, d, "actual upper rank"))
    lower = fixed_lower_bound(q, m, 1, coefficients[1], c)
    require(lower <= direct_rank <= upper,
            (q, m, "full rank bounds", lower, direct_rank, upper))
    return {"lower": lower, "upper": upper, "upper_offset": upper_offset}


def core_certificate(q: int, m: int, core: dict[int, Fraction],
                     envelope: Fraction, direct_rank: int) -> dict:
    """The empty core is a finite initial exception; otherwise use its first type below."""
    if not core:
        require(direct_rank == m, (q, m, "empty core"))
        return {"lower": m, "upper": m, "upper_offset": -m,
                "empty_core": True}
    c = product_lower_bound(q)
    upper_offset = family_upper_offset(q, envelope, c)
    upper = 2 * m + upper_offset
    for d, coefficient in core.items():
        require(coefficient <= c * q_power(q, d * upper_offset + d * d),
                (q, m, d, "core product envelope"))
        require(coefficient_dominates(coefficient, q, m, d, upper),
                (q, m, d, "actual core upper rank"))
    first_type = min(core)
    lower = fixed_lower_bound(q, m, first_type, core[first_type], c)
    require(lower <= direct_rank <= upper,
            (q, m, "core bounds", lower, direct_rank, upper))
    return {"lower": lower, "upper": upper, "upper_offset": upper_offset,
            "empty_core": False}


def fixed_bound_certificate(q: int, m: int, d: int, coefficient: Fraction,
                            direct_rank: int) -> tuple[int, int]:
    c = product_lower_bound(q)
    upper = 2 * m + fixed_upper_offset(q, d, coefficient, c)
    lower = fixed_lower_bound(q, m, d, coefficient, c)
    require(coefficient <= c * q_power(q, d * (upper - 2 * m) + d * d),
            (q, m, d, "fixed sufficient bound"))
    require(lower <= direct_rank <= upper,
            (q, m, d, "fixed rank bounds", lower, direct_rank, upper))
    return lower, upper


def modification_certificate(model: str, m: int) -> dict:
    q, old, new, modified, old_envelope, new_envelope = modification_data(model, m)
    old_core = {d: a for d, a in old.items() if d not in modified}
    new_core = {d: a for d, a in new.items() if d not in modified}
    require(old_core == new_core, (model, m, "core mismatch"))
    core_rank = subset_family_rank(old_core, q, m)
    old_fixed = [fixed_type_rank(old[d], q, m, d) for d in modified]
    new_fixed = [fixed_type_rank(new[d], q, m, d) for d in modified]
    old_predicted = max([core_rank] + old_fixed)
    new_predicted = max([core_rank] + new_fixed)
    old_direct = subset_family_rank(old, q, m)
    new_direct = subset_family_rank(new, q, m)
    require(old_direct == old_predicted and new_direct == new_predicted,
            (model, m, "core-defect formula", old_direct, new_direct))

    old_full_bounds = envelope_certificate(q, m, old, old_envelope, old_direct)
    new_full_bounds = envelope_certificate(q, m, new, new_envelope, new_direct)
    core_bounds = core_certificate(q, m, old_core, old_envelope, core_rank)
    for coefficients, ranks in ((old, old_fixed), (new, new_fixed)):
        for d, direct in zip(modified, ranks):
            fixed_bound_certificate(q, m, d, coefficients[d], direct)

    if model == "unit_decrease":
        require(all(new[d] < old[d] for d in modified), (model, "not decrease"))
        require(old_direct == 2 * m - 1, (m, old_direct))
        require(new_direct == (2 * m - 2 if m >= 2 else 1), (m, new_direct))
        require(core_rank == new_direct, (m, "decrease core"))
    elif model == "unit_excitation":
        require(all(new[d] > old[d] for d in modified), (model, "not excitation"))
        require(old_direct == 2 * m - 1 and new_direct == 2 * m and
                new_fixed == [2 * m], (m, old_direct, new_direct, new_fixed))
    else:
        require(any(new[d] < old[d] for d in modified) and
                any(new[d] > old[d] for d in modified), (model, "not mixed"))
    if model == "root_change_mixed":
        # The exact optimal roots are 16 and 2*sqrt(2); 3 is only an envelope.
        require(old_envelope == 16 and new_envelope == 3, "root-change envelopes")

    return {
        "model": model, "q": q, "core_count": m,
        "modified_types": list(modified), "core_rank": core_rank,
        "old_modified_fixed_ranks": old_fixed, "new_modified_fixed_ranks": new_fixed,
        "old_predicted_rank": old_predicted, "old_direct_rank": old_direct,
        "new_predicted_rank": new_predicted, "new_direct_rank": new_direct,
        "old_full_lower_bound": old_full_bounds["lower"],
        "old_full_upper_bound": old_full_bounds["upper"],
        "new_full_lower_bound": new_full_bounds["lower"],
        "new_full_upper_bound": new_full_bounds["upper"],
        "old_envelope_upper_offset": old_full_bounds["upper_offset"],
        "new_envelope_upper_offset": new_full_bounds["upper_offset"],
        "core_lower_bound": core_bounds["lower"],
        "core_upper_bound": core_bounds["upper"],
        "old_offset_from_2m": old_direct - 2 * m,
        "new_offset_from_2m": new_direct - 2 * m,
        "modification_increment": new_direct - old_direct,
        "exact_core_defect_formula_verified": True,
        "two_sided_envelopes_verified": True,
    }


def keeps_replay(model: str, m: int) -> bool:
    if model in ("unit_decrease", "unit_excitation"):
        return m in (1, 2, 3, 8, 24, 48)
    if model == "root_change_mixed":
        return m in (4, 5, 8, 24, 48)
    return m in (3, 4, 8, 24, 48)


def model_audit() -> dict:
    counts = {}
    maximum_offsets = {}
    maximum_changes = {}
    rows = []
    fixed_checks = 0
    for model in MODELS:
        counts[model] = 0
        maximum_offsets[model] = {"old": 0, "new": 0}
        maximum_changes[model] = 0
        for m in model_m_values(model):
            row = modification_certificate(model, m)
            counts[model] += 1
            fixed_checks += 2 * len(row["modified_types"])
            maximum_offsets[model]["old"] = max(
                maximum_offsets[model]["old"], abs(row["old_offset_from_2m"]))
            maximum_offsets[model]["new"] = max(
                maximum_offsets[model]["new"], abs(row["new_offset_from_2m"]))
            maximum_changes[model] = max(
                maximum_changes[model], abs(row["modification_increment"]))
            if keeps_replay(model, m):
                rows.append(row)
    require(counts == {"unit_decrease": 26, "unit_excitation": 26,
                       "root_change_mixed": 23, "general_mixed": 24}, counts)
    require(len(rows) == 22, len(rows))
    return {
        "exact_old_and_new_full_rank_pairs": sum(counts.values()),
        "per_model_rank_pair_checks": counts,
        "full_two_sided_envelope_certificates": 2 * sum(counts.values()),
        "core_two_sided_envelope_certificates": sum(counts.values()),
        "modified_fixed_type_two_sided_checks": fixed_checks,
        "sampled_maximum_absolute_offsets_from_2m": maximum_offsets,
        "sampled_maximum_absolute_modification_increments": maximum_changes,
        "rank_replays": rows,
        "finite_audits_are_not_the_general_proof": True,
        "finite_results_are_not_used_to_fit_formulas": True,
        "integer_q_is_an_exact_audit_specialization_of_real_q_gt_1": True,
        "violations": 0,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T095",
            "name": "Gaussian q-binomial second model and root-independent bounded displacement",
            "statement": "For real q>1 and arbitrary A_d>0, define the Gaussian model by A_d*[r choose m-d]_q<=[r choose m]_q for 1<=d<=m<=r. The exact ratio is H_{m,d,q}(r)=product_{t=1}^d(q^(r-m+t)-1)/(q^(m-d+t)-1), strictly increasing in r. With c_q=product_{j>=1}(1-q^(-j))>0 and E=d(r-2m)+d^2, every admissible m,d,r satisfies c_q*q^E<=H<=c_q^(-1)*q^E. Consequently max{m,2m+ceil((log_q(c_q*A_d)-d^2)/d)}<=R_{q,d}(m)<=2m+max{0,ceil((log_q(A_d/c_q)-d^2)/d)}, so every fixed type has 2m+O(1) rank uniformly in m. If beta=sup_d A_d^(1/d) is finite and u_beta is the least nonnegative integer with beta<=c_q*q^(u_beta+1), then R_q*(m)<=2m+u_beta for every m; passage of type 1 gives the matching uniform lower bound. Hence R_q*(m)=2m+O_{q,A}(1), R_q*(m)/m->2, and the linear slope is independent of beta, although the bounded offset need not be. The identity H(2m-d)=1 gives R_q*(m)=2m-1 for every m whenever all A_d<=1 and A_1=1. This is a structurally distinct second model; the binomial slope 1+beta does not transfer verbatim.",
        },
        {
            "id": "B01-T096",
            "name": "Exact finite-modification migration and bounded change in the Gaussian model",
            "statement": "In the Gaussian model with finite beta, modify arbitrary positive coefficients on any finite F and leave the common core unchanged. If C_{q,F}(m) is the old core rank, with empty-core value m, then for every m>=1 the old and new full ranks equal max{C_{q,F}(m),max_{d in F_intersection_[1,m]}R_{q,d}(m)} with their respective fixed ranks. Upward closure alone gives this exact formula. The product envelope applied to the core and any fixed core type below give C_{q,F}(m)=2m+O(1); finite modified fixed types have the same form. Therefore both full ranks and their difference are uniformly bounded displacements from 2m, and both slopes are 2 regardless of how the finite modification changes the optimal root. Bounded does not mean eventually irrelevant: for every real q>1, raising only A_1 from 1 to q changes the all-1 family rank from 2m-1 to 2m for every m; for q=2, lowering only A_1 from 1 to 1/4 changes it to 2m-2 for every m>=2. For the mixed coefficient data A_1=16 and A_d=2^d/(d+1) otherwise, changing (A_1,A_2,A_4) to (1/4,8,1/5) changes beta from 16 to 2*sqrt(2), yet the q=2 Gaussian slope remains 2. This completes the minimal second-model migration of exact decomposition and first-order rank theory, but gives no all-m pointwise classification for arbitrary Gaussian coefficients and no variational law for its bounded offsets; the original binomial root law, variational recoil law, and recursive suffix sealing are not asserted to transfer.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "Gaussian q-binomial second model, exact migration, and bounded displacement",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "previous_round_commit_available": False,
            "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
            "rounds_022_through_025_uncommitted_due_to_missing_git_metadata": True,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "abstract_upward_closed_core_defect_decomposition_proved": True,
            "arbitrary_finite_modification_core_reduction_proved": True,
            "finite_deletion_core_root_law_proved": True,
            "migration_minimal_interface_classified": True,
            "gaussian_q_binomial_second_model_proved": True,
            "gaussian_two_sided_product_envelope_proved": True,
            "gaussian_root_independent_bounded_shift_proved": True,
            "gaussian_finite_modification_migration_proved": True,
            "second_independent_model_classified": True,
            "second_independent_model_migration_completed": True,
            "second_independent_model_pointwise_first_rank_classified": False,
            "second_independent_model_variational_recoil_law_classified": False,
            "binomial_root_slope_formula_transferred_verbatim": False,
            "arbitrary_finite_coefficient_decrease_classified": False,
            "general_earliest_attainer_all_m_reduction": False,
            "critical_unattained_pointwise_first_rank_classified": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "second_model": "A_d*[r choose m-d]_q<=[r choose m]_q for real q>1",
            "ratio_exponent": "E=d(r-2m)+d^2",
            "two_sided_product_envelope": "c_q*q^E<=H_{m,d,q}(r)<=c_q^(-1)*q^E",
            "full_rank_law": "R_q*(m)=2m+O(1), hence R_q*(m)/m->2 independently of finite beta",
            "unit_closed_form": "A_d<=1 for all d and A_1=1 imply R_q*(m)=2m-1 for every m",
            "finite_modification_migration": "exact common-core maximum plus uniformly bounded old/new rank difference",
            "migration_boundary": "exact decomposition transfers; Gaussian slope 2 replaces, rather than reproduces, binomial slope 1+beta",
        },
        "gaussian_second_model_audit": model_audit(),
        "scope_boundary": "The second model is the real-q>1 Gaussian q-binomial family, audited at integer q by exact arithmetic. Its exact finite-modification decomposition and root-independent bounded-displacement law are proved for arbitrary parameters. Arbitrary Gaussian pointwise integer ranks, a variational classification of the bounded offsets, verbatim transfer of binomial-specific laws, and the original problem remain open. Rounds 022-025 have no fabricated local commits because Git metadata is absent; Round 026 likewise has no readable direct parent. No cloud operation is performed and no Round-027 work is started.",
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
