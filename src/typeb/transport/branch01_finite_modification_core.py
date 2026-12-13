#!/usr/bin/env python3
"""Branch 01, Round 025: core-defect decomposition for finite modifications.

General theorems are proved in the text. This module only performs exact
finite semantic audits; it reads no saved target and uses no solver or fit.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

from . import branch01_finite_prefix_excitation as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-finite-modification-core.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes
coefficient_dominates = previous.coefficient_dominates
ceil_fraction = previous.ceil_fraction

BRANCH = "01"
ROUND = 25
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = None
PREVIOUS_ROUND_WITNESS_SHA256 = "4f3701e3ab494e6fa1df60ab92d7d8856583527b56239345bcd1d9da87c28064"
MODELS = ("minimal_decrease", "root_drop", "mixed_root_increase", "mixed_root_unchanged")


def fixed_type_rank(coefficient: Fraction, m: int, d: int) -> int:
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m, (m, d))
    r = m
    while not coefficient_dominates(coefficient, m, d, r):
        r += 1
    return r


def subset_family_rank(coefficients: dict[int, Fraction], m: int) -> int:
    """Direct scan of any available subfamily; the empty core has rank m."""
    require(type(m) is int and m >= 1, m)
    require(all(type(d) is int and 1 <= d <= m and type(a) is Fraction and a > 0
                for d, a in coefficients.items()), (m, "subfamily"))
    r = m
    while not all(coefficient_dominates(a, m, d, r)
                  for d, a in coefficients.items()):
        r += 1
    return r


def model_m_values(model: str) -> tuple[int, ...]:
    require(model in MODELS, model)
    if model == "minimal_decrease":
        return tuple(range(2, 33))
    if model == "root_drop":
        return tuple(range(1, 33)) + (64,)
    if model == "mixed_root_increase":
        return tuple(range(4, 33))
    return tuple(range(3, 33))


def modification_data(model: str, m: int) -> tuple[dict[int, Fraction], dict[int, Fraction], tuple[int, ...]]:
    require(model in MODELS and m in model_m_values(model), (model, m))
    if model == "minimal_decrease":
        old = {d: Fraction(1) for d in range(1, m + 1)}
        changed = {1: Fraction(1, 4)}
        modified = (1,)
    elif model == "root_drop":
        old = {d: Fraction(4) if d == 1 else Fraction(1, (d + 1) ** 2)
               for d in range(1, m + 1)}
        changed = {1: Fraction(1, 4)}
        modified = (1,)
    elif model == "mixed_root_increase":
        old = {d: Fraction(d, d + 1) for d in range(1, m + 1)}
        changed = {1: Fraction(1, 4), 2: Fraction(3), 4: Fraction(1, 5)}
        modified = (1, 2, 4)
    else:
        old = {d: Fraction(2) ** d / (d + 1) for d in range(1, m + 1)}
        changed = {1: Fraction(3, 2), 2: Fraction(1, 2), 3: Fraction(7, 2)}
        modified = (1, 2, 3)
    new = dict(old)
    new.update(changed)
    require(all(new[d] == old[d] for d in old if d not in modified),
            (model, "core changed"))
    require(all(new[d] > 0 for d in modified), (model, "nonpositive modification"))
    return old, new, modified


def modification_certificate(model: str, m: int,
                             keep_row: bool = False) -> dict | None:
    old, new, modified = modification_data(model, m)
    old_core = {d: a for d, a in old.items() if d not in modified}
    new_core = {d: a for d, a in new.items() if d not in modified}
    require(old_core == new_core, (model, m, "core mismatch"))
    core_rank = subset_family_rank(old_core, m)
    old_fixed = [fixed_type_rank(old[d], m, d) for d in modified]
    new_fixed = [fixed_type_rank(new[d], m, d) for d in modified]
    old_predicted = max([core_rank] + old_fixed)
    new_predicted = max([core_rank] + new_fixed)
    old_direct = subset_family_rank(old, m)
    new_direct = subset_family_rank(new, m)
    require(old_direct == old_predicted, (model, m, "old", old_direct, old_predicted))
    require(new_direct == new_predicted, (model, m, "new", new_direct, new_predicted))

    if model in ("minimal_decrease", "root_drop"):
        require(all(new[d] < old[d] for d in modified), (model, "not a decrease"))
        require(new_direct <= old_direct, (model, m, "decrease comparison"))
    else:
        require(any(new[d] < old[d] for d in modified) and
                any(new[d] > old[d] for d in modified), (model, "not mixed"))
    if model == "minimal_decrease":
        require(old_direct == 2 * m - 1, (m, old_direct))
        if m == 2:
            require((core_rank, old_fixed, new_fixed, old_direct, new_direct) ==
                    (2, [3], [2], 3, 2), (m, "minimal counterexample"))
    elif model == "root_drop":
        require(old_direct == 5 * m - 1, (m, old_direct))
        require(new_fixed == [ceil_fraction(Fraction(5 * m - 4, 4))],
                (m, new_fixed))
    elif model == "mixed_root_unchanged":
        require(all(new[d] <= Fraction(2) ** d for d in modified),
                (m, "new root bound"))
    if not keep_row:
        return None
    return {
        "model": model, "core_count": m, "modified_types": list(modified),
        "core_rank": core_rank, "old_modified_fixed_ranks": old_fixed,
        "new_modified_fixed_ranks": new_fixed,
        "old_predicted_rank": old_predicted, "old_direct_rank": old_direct,
        "new_predicted_rank": new_predicted, "new_direct_rank": new_direct,
        "old_modification_was_essential": max(old_fixed) > core_rank,
        "core_is_new_full": core_rank == new_direct,
        "exact_core_defect_formula_verified": True,
    }


def upward_closure_counterexample() -> dict:
    """Two types on ranks 0,1,2 show why upward closure is indispensable."""
    ranks = (0, 1, 2)
    core_pass = {0: False, 1: True, 2: True}
    modified_pass = {0: True, 1: False, 2: True}
    core_first = next(r for r in ranks if core_pass[r])
    modified_first = next(r for r in ranks if modified_pass[r])
    full_first = next(r for r in ranks if core_pass[r] and modified_pass[r])
    naive = max(core_first, modified_first)
    require((core_first, modified_first, naive, full_first) == (1, 0, 1, 2),
            "counterexample values")
    require(not (core_pass[naive] and modified_pass[naive]), "counterexample rank")
    return {
        "rank_domain": list(ranks), "core_pass": [core_pass[r] for r in ranks],
        "modified_pass": [modified_pass[r] for r in ranks],
        "core_first": core_first, "modified_first": modified_first,
        "naive_maximum": naive, "actual_full_first": full_first,
        "upward_closure_is_necessary": True,
    }


def model_audit() -> dict:
    counts = {}
    rows = []
    for model in MODELS:
        counts[model] = 0
        for m in model_m_values(model):
            keep = ((model == "minimal_decrease" and m in (2, 3, 4, 8, 16, 32)) or
                    (model == "root_drop" and m in (1, 2, 4, 16, 32, 64)) or
                    (model == "mixed_root_increase" and m in (4, 5, 8, 16, 32)) or
                    (model == "mixed_root_unchanged" and m in (3, 4, 8, 16, 32)))
            row = modification_certificate(model, m, keep)
            if row is not None:
                rows.append(row)
            counts[model] += 1
    require(counts == {"minimal_decrease": 31, "root_drop": 33,
                       "mixed_root_increase": 29, "mixed_root_unchanged": 30}, counts)
    require(len(rows) == 22, len(rows))
    return {
        "exact_old_and_new_full_rank_pairs": sum(counts.values()),
        "per_model_rank_pair_checks": counts,
        "rank_replays": rows,
        "upward_closure_counterexample": upward_closure_counterexample(),
        "finite_audits_are_not_the_general_proof": True,
        "finite_results_are_not_used_to_fit_formulas": True,
        "synthetic_counterexample_is_not_a_second_independent_model": True,
        "violations": 0,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T093",
            "name": "abstract core-defect decomposition for arbitrary finite modifications",
            "statement": "Let two systems have the same arbitrary available-type set and integer rank domain with least element, and let every type be upward closed. If they differ only on a finite set F, write K_F(m) for the first rank of their unchanged core and F_m for the available modified types. Whenever the ranks exist, R_B(m)=max{K_F(m),max_{d in F_m}R^B_d(m)} exactly, with the empty maximum equal to the least rank; the old system has the same formula with its own fixed ranks. The proof is simultaneous passage at the finite maximum and necessity at every common passing rank. No coefficients, binomials, linear rank scale, or modification direction are needed. If the new system is pointwise harder on F, then R_B>=R_A and R_B=max{R_A,max_{d in F_m}R^B_d}, recovering finite excitation. If it is pointwise easier, then R_B<=R_A and R_B=max{K_F,max_{d in F_m}R^B_d}. Decreasing a redundant old F with old fixed maximum at most K_F leaves the rank exactly unchanged; for an essential old F, a pure decrease preserves the old rank exactly when the new fixed maximum equals the old one, and otherwise strictly lowers it. Upward closure is necessary: on ranks 0,1,2, a core passing at 1,2 and a modified type passing at 0,2 but not 1 have core first 1 and modified first 0, yet the full first rank is 2 rather than their maximum 1.",
        },
        {
            "id": "B01-T094",
            "name": "arbitrary finite coefficient modification, exact core formula, and core root law",
            "statement": "For arbitrary positive A_d in the upshifted binomial family and any nonempty finite F, replace A_d arbitrarily by positive Atilde_d on F and leave every other coefficient unchanged. Let C_F(m) be the old first rank of types d<=m outside F, with C_F(m)=m for an empty core. For every m>=1, R_A*(m)=max{C_F(m),max_{d in F_intersection_[1,m]}R_d(m)} and R_Atilde*(m)=max{C_F(m),max_{d in F_intersection_[1,m]}Rtilde_d(m)}. This covers increases, decreases, and mixed changes on the stated exact domain. If beta_-F=sup_{d outside F}A_d^(1/d) is finite, then C_F(m)/m->1+beta_-F: A_d<=beta_-F^d gives the uniform geometric upper bound, while fixed types outside F with roots approaching beta_-F give the lower bound, without reindexing or extra tail regularity. Therefore R_Atilde*(m)/m->1+max{beta_-F,max_{d in F}Atilde_d^(1/d)}, and the same root law holds for the old family. For A_1=4 and A_d=(d+1)^(-2) for d>=2, lowering only A_1 to 1/4 changes beta from 4 to 1 and the full-rank slope from 5 to 2. The old rank is 5m-1, the new type-1 rank is ceil((5m-4)/4), and the new full rank eventually equals C_F(m) because the core slope 2 exceeds 5/4. This is an exact reduction relative to the core, not an absolute all-m closed form for every finite decrease. The abstract decomposition transfers using upward closure alone; the root-rate corollary additionally needs fixed-type slopes and the geometric envelope, while the variational recoil law and recursive suffix sealing do not follow from this interface.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "arbitrary finite modifications, core-defect decomposition, and migration interface",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "previous_round_commit_available": False,
            "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
            "rounds_022_through_024_uncommitted_due_to_missing_git_metadata": True,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "general_finite_prefix_correction_classified": True,
            "finite_excitation_exact_correction_proved": True,
            "abstract_upward_closed_core_defect_decomposition_proved": True,
            "arbitrary_finite_modification_core_reduction_proved": True,
            "finite_deletion_core_root_law_proved": True,
            "migration_minimal_interface_classified": True,
            "arbitrary_finite_coefficient_decrease_classified": False,
            "general_earliest_attainer_all_m_reduction": False,
            "critical_unattained_pointwise_first_rank_classified": False,
            "second_independent_model_classified": False,
            "second_independent_model_migration_completed": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "abstract_interface": "available types + least-ranked integer domain + upward-closed passing predicates + existing first ranks",
            "core_defect_formula": "R_B(m)=max{K_F(m),max_{d in F_m}R^B_d(m)}",
            "core_root_law": "C_F(m)/m->1+beta_-F and R_Atilde*(m)/m->1+max{beta_-F,max_F Atilde_d^(1/d)}",
            "root_drop_example": "lowering A_1=4 to 1/4 in the single-excitation model changes the full-rank slope from 5 to 2",
            "migration_boundary": "upward closure suffices for exact decomposition; fixed-type slopes and a geometric envelope are additional root-rate requirements",
        },
        "finite_modification_core_audit": model_audit(),
        "scope_boundary": "The theorem classifies arbitrary finite modifications exactly relative to the unchanged core and gives their first-order root law. It does not give an absolute all-m closed form for every finite decrease, transfer the variational recoil law or recursive suffix sealing automatically, complete a second independent model, or solve the original problem. Rounds 022-025 have no fabricated local commits because Git metadata is absent. No Round-026 work is started.",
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
