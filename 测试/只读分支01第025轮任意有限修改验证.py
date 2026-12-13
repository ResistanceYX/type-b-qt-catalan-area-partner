#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 025.

No project module is imported. Normal execution reads no repository file.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

MODELS = ("minimal_decrease", "root_drop", "mixed_root_increase", "mixed_root_unchanged")


def require(condition, message) -> None:
    if not condition:
        raise RuntimeError(message)


def ceiling(x: Fraction) -> int:
    return (x.numerator + x.denominator - 1) // x.denominator


def dominates(a: Fraction, m: int, d: int, r: int) -> bool:
    require(type(a) is Fraction and a > 0, a)
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (m, d, r))
    return a.numerator * math.comb(r, m - d) <= a.denominator * math.comb(r, m)


def fixed_rank(a: Fraction, m: int, d: int) -> int:
    for r in range(m, 1000 * m + 1):
        if dominates(a, m, d, r):
            return r
    raise AssertionError((m, d, "fixed rank"))


def subfamily_rank(a: dict[int, Fraction], m: int) -> int:
    require(all(1 <= d <= m and value > 0 for d, value in a.items()), (m, "domain"))
    for r in range(m, 1000 * m + 1):
        if all(dominates(a[d], m, d, r) for d in a):
            return r
    raise AssertionError((m, "subfamily rank"))


def values(model: str) -> tuple[int, ...]:
    require(model in MODELS, model)
    if model == "minimal_decrease":
        return tuple(range(2, 33))
    if model == "root_drop":
        return tuple(range(1, 33)) + (64,)
    if model == "mixed_root_increase":
        return tuple(range(4, 33))
    return tuple(range(3, 33))


def make_families(model: str, m: int) -> tuple[dict[int, Fraction], dict[int, Fraction], tuple[int, ...]]:
    require(m in values(model), (model, m))
    if model == "minimal_decrease":
        old = {d: Fraction(1) for d in range(1, m + 1)}
        f = (1,)
        replacements = (Fraction(1, 4),)
    elif model == "root_drop":
        old = {d: Fraction(4) if d == 1 else Fraction(1, (d + 1) ** 2)
               for d in range(1, m + 1)}
        f = (1,)
        replacements = (Fraction(1, 4),)
    elif model == "mixed_root_increase":
        old = {d: Fraction(d, d + 1) for d in range(1, m + 1)}
        f = (1, 2, 4)
        replacements = (Fraction(1, 4), Fraction(3), Fraction(1, 5))
    else:
        old = {d: Fraction(2) ** d / (d + 1) for d in range(1, m + 1)}
        f = (1, 2, 3)
        replacements = (Fraction(3, 2), Fraction(1, 2), Fraction(7, 2))
    new = dict(old)
    for d, value in zip(f, replacements):
        new[d] = value
    require(all(new[d] == old[d] for d in old if d not in f), (model, m, "core"))
    return old, new, f


def replay_case(model: str, m: int) -> dict | None:
    old, new, f = make_families(model, m)
    core_old = {d: old[d] for d in old if d not in f}
    core_new = {d: new[d] for d in new if d not in f}
    require(core_old == core_new, (model, m, "unequal cores"))
    k = subfamily_rank(core_old, m)
    old_fixed = [fixed_rank(old[d], m, d) for d in f]
    new_fixed = [fixed_rank(new[d], m, d) for d in f]
    old_candidate = max([k] + old_fixed)
    new_candidate = max([k] + new_fixed)
    old_direct = subfamily_rank(old, m)
    new_direct = subfamily_rank(new, m)
    require(old_candidate == old_direct and new_candidate == new_direct,
            (model, m, old_candidate, old_direct, new_candidate, new_direct))
    if model in ("minimal_decrease", "root_drop"):
        require(all(new[d] < old[d] for d in f) and new_direct <= old_direct,
                (model, m, "decrease"))
    else:
        require(any(new[d] < old[d] for d in f) and any(new[d] > old[d] for d in f),
                (model, m, "mixed"))
    if model == "minimal_decrease":
        require(old_direct == 2 * m - 1, (m, old_direct))
        if m == 2:
            require((k, old_fixed, new_fixed, old_direct, new_direct) ==
                    (2, [3], [2], 3, 2), "minimal decrease")
    elif model == "root_drop":
        require(old_direct == 5 * m - 1 and
                new_fixed == [ceiling(Fraction(5 * m - 4, 4))],
                (m, old_direct, new_fixed))
    elif model == "mixed_root_unchanged":
        require(all(new[d] <= Fraction(2) ** d for d in f), (m, "root bound"))
    keep = ((model == "minimal_decrease" and m in (2, 3, 4, 8, 16, 32)) or
            (model == "root_drop" and m in (1, 2, 4, 16, 32, 64)) or
            (model == "mixed_root_increase" and m in (4, 5, 8, 16, 32)) or
            (model == "mixed_root_unchanged" and m in (3, 4, 8, 16, 32)))
    if not keep:
        return None
    return {
        "model": model, "core_count": m, "modified_types": list(f),
        "core_rank": k, "old_modified_fixed_ranks": old_fixed,
        "new_modified_fixed_ranks": new_fixed,
        "old_predicted_rank": old_candidate, "old_direct_rank": old_direct,
        "new_predicted_rank": new_candidate, "new_direct_rank": new_direct,
        "old_modification_was_essential": max(old_fixed) > k,
        "core_is_new_full": k == new_direct,
        "exact_core_defect_formula_verified": True,
    }


def nonmonotonic_counterexample() -> dict:
    domain = (0, 1, 2)
    c = (False, True, True)
    d = (True, False, True)
    rc = next(r for r in domain if c[r])
    rd = next(r for r in domain if d[r])
    full = next(r for r in domain if c[r] and d[r])
    naive = max(rc, rd)
    require((rc, rd, naive, full) == (1, 0, 1, 2), "counterexample")
    return {
        "rank_domain": list(domain), "core_pass": list(c), "modified_pass": list(d),
        "core_first": rc, "modified_first": rd, "naive_maximum": naive,
        "actual_full_first": full, "upward_closure_is_necessary": True,
    }


def audit() -> dict:
    counts = {}
    rows = []
    for model in MODELS:
        counts[model] = 0
        for m in values(model):
            row = replay_case(model, m)
            counts[model] += 1
            if row is not None:
                rows.append(row)
    require(counts == {"minimal_decrease": 31, "root_drop": 33,
                       "mixed_root_increase": 29, "mixed_root_unchanged": 30}, counts)
    require(len(rows) == 22, len(rows))
    return {
        "exact_old_and_new_full_rank_pairs": sum(counts.values()),
        "per_model_rank_pair_checks": counts, "rank_replays": rows,
        "upward_closure_counterexample": nonmonotonic_counterexample(),
        "finite_audits_are_not_the_general_proof": True,
        "finite_results_are_not_used_to_fit_formulas": True,
        "synthetic_counterexample_is_not_a_second_independent_model": True,
        "violations": 0,
    }


def verify_witness(path: Path, replay: dict) -> None:
    saved = json.loads(path.read_bytes())
    metadata = saved["metadata"]
    require((metadata["branch"], metadata["round"]) == ("01", 25), "round")
    require(metadata["previous_round_commit"] is None and
            metadata["previous_round_commit_available"] is False, "parent")
    require(metadata["previous_round_witness_sha256"] ==
            "4f3701e3ab494e6fa1df60ab92d7d8856583527b56239345bcd1d9da87c28064",
            "previous witness")
    require([row["id"] for row in saved["arbitrary_order_theorems"]] ==
            ["B01-T093", "B01-T094"], "theorem ids")
    require(saved["finite_modification_core_audit"] == replay, "mathematical audit")
    for key in ("abstract_upward_closed_core_defect_decomposition_proved",
                "arbitrary_finite_modification_core_reduction_proved",
                "finite_deletion_core_root_law_proved", "migration_minimal_interface_classified"):
        require(metadata[key] is True, key)
    for key in ("arbitrary_finite_coefficient_decrease_classified",
                "second_independent_model_classified",
                "second_independent_model_migration_completed", "next_round_started"):
        require(metadata[key] is False, key)
    print(f"verified {path}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    replay = audit()
    if args.verify:
        path = (Path(__file__).resolve().parents[1] / "见证" / "运输"
                / "branch01-finite-modification-core.json")
        verify_witness(path, replay)
        return
    print("independent audit passed: 123 exact old/new rank pairs, 22 replay rows, "
          "1 upward-closure counterexample, 0 violations")


if __name__ == "__main__":
    main()
