#!/usr/bin/env python3
"""Independent standard-library replay for Branch 01 Round 026.

Gaussian coefficients are rebuilt by their q-Pascal recurrence, not by the
main module's ratio product.  Normal execution reads no repository file.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import sys

MODELS = ("unit_decrease", "unit_excitation", "root_change_mixed", "general_mixed")
J = 8


def require(condition, message) -> None:
    if not condition:
        raise RuntimeError(message)


def ceiling(value: Fraction) -> int:
    return -((-value.numerator) // value.denominator)


def power(q: int, exponent: int) -> Fraction:
    return Fraction(q ** exponent) if exponent >= 0 else Fraction(1, q ** (-exponent))


def integer_log(value: Fraction, q: int) -> int:
    require(value > 0, value)
    e = 0
    while power(q, e) < value:
        e += 1
    while power(q, e - 1) >= value:
        e -= 1
    return e


@lru_cache(maxsize=None)
def pochhammer_lower(q: int) -> Fraction:
    initial = Fraction(1)
    for j in range(1, J + 1):
        initial *= Fraction(q ** j - 1, q ** j)
    tail = Fraction((q - 1) * q ** J - 1, (q - 1) * q ** J)
    require(0 < initial < 1 and 0 < tail < 1, q)
    return initial * tail


@lru_cache(maxsize=None)
def gaussian(q: int, n: int, k: int) -> int:
    """Integer q-Pascal recurrence: G(n,k)=G(n-1,k-1)+q^k G(n-1,k)."""
    require(type(q) is int and q >= 2 and type(n) is int and n >= 0 and
            type(k) is int, (q, n, k))
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n - 1, k - 1) + q ** k * gaussian(q, n - 1, k)


def dominates(a: Fraction, q: int, m: int, d: int, r: int) -> bool:
    require(type(a) is Fraction and a > 0 and 1 <= d <= m <= r, (a, q, m, d, r))
    return (a.numerator * gaussian(q, r, m - d) <=
            a.denominator * gaussian(q, r, m))


def fixed_rank(a: Fraction, q: int, m: int, d: int) -> int:
    r = m
    while not dominates(a, q, m, d, r):
        r += 1
    return r


def family_rank(a: dict[int, Fraction], q: int, m: int) -> int:
    require(all(1 <= d <= m and value > 0 for d, value in a.items()), (q, m))
    r = m
    while not all(dominates(a[d], q, m, d, r) for d in a):
        r += 1
    return r


def fixed_upper(q: int, d: int, a: Fraction, c: Fraction) -> int:
    e = integer_log(a / c, q)
    return max(0, ceiling(Fraction(e - d * d, d)))


def fixed_lower(q: int, m: int, d: int, a: Fraction, c: Fraction) -> int:
    e = integer_log(c * a, q)
    return max(m, 2 * m + ceiling(Fraction(e - d * d, d)))


def family_upper(q: int, envelope: Fraction, c: Fraction) -> int:
    return max(0, integer_log(envelope / c, q) - 1)


def m_values(model: str) -> tuple[int, ...]:
    if model in ("unit_decrease", "unit_excitation"):
        return tuple(range(1, 25)) + (32, 48)
    if model == "root_change_mixed":
        return tuple(range(4, 25)) + (32, 48)
    if model == "general_mixed":
        return tuple(range(3, 25)) + (32, 48)
    raise AssertionError(model)


def families(model: str, m: int) -> tuple[
        int, dict[int, Fraction], dict[int, Fraction], tuple[int, ...], Fraction, Fraction]:
    require(m in m_values(model), (model, m))
    if model == "unit_decrease":
        q = 2
        old = {d: Fraction(1) for d in range(1, m + 1)}
        f = (1,)
        changes = (Fraction(1, 4),)
        old_b = new_b = Fraction(1)
    elif model == "unit_excitation":
        q = 3
        old = {d: Fraction(1) for d in range(1, m + 1)}
        f = (1,)
        changes = (Fraction(3),)
        old_b, new_b = Fraction(1), Fraction(3)
    elif model == "root_change_mixed":
        q = 2
        old = {d: (Fraction(16) if d == 1 else Fraction(2 ** d, d + 1))
               for d in range(1, m + 1)}
        f = (1, 2, 4)
        changes = (Fraction(1, 4), Fraction(8), Fraction(1, 5))
        old_b, new_b = Fraction(16), Fraction(3)
    else:
        q = 5
        old = {d: Fraction(3, 2) ** d for d in range(1, m + 1)}
        f = (1, 2, 3)
        changes = (Fraction(4), Fraction(1, 5), Fraction(27, 2))
        old_b, new_b = Fraction(3, 2), Fraction(4)
    new = dict(old)
    for d, value in zip(f, changes):
        new[d] = value
    require(all(new[d] == old[d] for d in old if d not in f), (model, "core"))
    require(all(a <= old_b ** d for d, a in old.items()), (model, "old bound"))
    require(all(a <= new_b ** d for d, a in new.items()), (model, "new bound"))
    return q, old, new, f, old_b, new_b


def check_envelope(q: int, m: int, a: dict[int, Fraction], envelope: Fraction,
                   direct: int) -> dict:
    c = pochhammer_lower(q)
    u = family_upper(q, envelope, c)
    upper = 2 * m + u
    for d, value in a.items():
        # This is the sufficient side of the proved product envelope.
        require(value <= c * power(q, d * u + d * d), (q, m, d, "upper"))
        require(dominates(value, q, m, d, upper), (q, m, d, "actual upper"))
    lower = fixed_lower(q, m, 1, a[1], c)
    require(lower <= direct <= upper, (q, m, lower, direct, upper))
    return {"lower": lower, "upper": upper, "upper_offset": u}


def check_core(q: int, m: int, core: dict[int, Fraction], envelope: Fraction,
               direct: int) -> dict:
    if not core:
        require(direct == m, (q, m, "empty core"))
        return {"lower": m, "upper": m, "upper_offset": -m,
                "empty_core": True}
    c = pochhammer_lower(q)
    u = family_upper(q, envelope, c)
    upper = 2 * m + u
    for d, value in core.items():
        require(value <= c * power(q, d * u + d * d), (q, m, d, "core upper"))
        require(dominates(value, q, m, d, upper), (q, m, d, "actual core upper"))
    d0 = min(core)
    lower = fixed_lower(q, m, d0, core[d0], c)
    require(lower <= direct <= upper, (q, m, "core", lower, direct, upper))
    return {"lower": lower, "upper": upper, "upper_offset": u,
            "empty_core": False}


def check_fixed(q: int, m: int, d: int, a: Fraction, direct: int) -> None:
    c = pochhammer_lower(q)
    upper = 2 * m + fixed_upper(q, d, a, c)
    lower = fixed_lower(q, m, d, a, c)
    require(a <= c * power(q, d * (upper - 2 * m) + d * d),
            (q, m, d, "fixed upper"))
    require(lower <= direct <= upper, (q, m, d, lower, direct, upper))


def replay_case(model: str, m: int) -> dict:
    q, old, new, f, old_b, new_b = families(model, m)
    old_core = {d: old[d] for d in old if d not in f}
    new_core = {d: new[d] for d in new if d not in f}
    require(old_core == new_core, (model, m, "cores"))
    k = family_rank(old_core, q, m)
    old_fixed = [fixed_rank(old[d], q, m, d) for d in f]
    new_fixed = [fixed_rank(new[d], q, m, d) for d in f]
    old_candidate = max([k] + old_fixed)
    new_candidate = max([k] + new_fixed)
    old_direct = family_rank(old, q, m)
    new_direct = family_rank(new, q, m)
    require(old_candidate == old_direct and new_candidate == new_direct,
            (model, m, "maximum formula"))

    ob = check_envelope(q, m, old, old_b, old_direct)
    nb = check_envelope(q, m, new, new_b, new_direct)
    cb = check_core(q, m, old_core, old_b, k)
    for coefficients, ranks in ((old, old_fixed), (new, new_fixed)):
        for d, rank in zip(f, ranks):
            check_fixed(q, m, d, coefficients[d], rank)

    if model == "unit_decrease":
        require(old_direct == 2 * m - 1 and
                new_direct == (2 * m - 2 if m >= 2 else 1) and k == new_direct,
                (model, m, old_direct, new_direct, k))
    elif model == "unit_excitation":
        require(old_direct == 2 * m - 1 and new_direct == 2 * m and
                new_fixed == [2 * m], (model, m, "unit excitation"))
    else:
        require(any(new[d] < old[d] for d in f) and
                any(new[d] > old[d] for d in f), (model, m, "mixed"))
    return {
        "model": model, "q": q, "core_count": m,
        "modified_types": list(f), "core_rank": k,
        "old_modified_fixed_ranks": old_fixed, "new_modified_fixed_ranks": new_fixed,
        "old_predicted_rank": old_candidate, "old_direct_rank": old_direct,
        "new_predicted_rank": new_candidate, "new_direct_rank": new_direct,
        "old_full_lower_bound": ob["lower"], "old_full_upper_bound": ob["upper"],
        "new_full_lower_bound": nb["lower"], "new_full_upper_bound": nb["upper"],
        "old_envelope_upper_offset": ob["upper_offset"],
        "new_envelope_upper_offset": nb["upper_offset"],
        "core_lower_bound": cb["lower"], "core_upper_bound": cb["upper"],
        "old_offset_from_2m": old_direct - 2 * m,
        "new_offset_from_2m": new_direct - 2 * m,
        "modification_increment": new_direct - old_direct,
        "exact_core_defect_formula_verified": True,
        "two_sided_envelopes_verified": True,
    }


def retained(model: str, m: int) -> bool:
    if model in ("unit_decrease", "unit_excitation"):
        return m in (1, 2, 3, 8, 24, 48)
    if model == "root_change_mixed":
        return m in (4, 5, 8, 24, 48)
    return m in (3, 4, 8, 24, 48)


def audit() -> dict:
    counts = {}
    offsets = {}
    changes = {}
    rows = []
    fixed_checks = 0
    for model in MODELS:
        counts[model] = 0
        offsets[model] = {"old": 0, "new": 0}
        changes[model] = 0
        for m in m_values(model):
            row = replay_case(model, m)
            counts[model] += 1
            fixed_checks += 2 * len(row["modified_types"])
            offsets[model]["old"] = max(offsets[model]["old"],
                                        abs(row["old_offset_from_2m"]))
            offsets[model]["new"] = max(offsets[model]["new"],
                                        abs(row["new_offset_from_2m"]))
            changes[model] = max(changes[model], abs(row["modification_increment"]))
            if retained(model, m):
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
        "sampled_maximum_absolute_offsets_from_2m": offsets,
        "sampled_maximum_absolute_modification_increments": changes,
        "rank_replays": rows,
        "finite_audits_are_not_the_general_proof": True,
        "finite_results_are_not_used_to_fit_formulas": True,
        "integer_q_is_an_exact_audit_specialization_of_real_q_gt_1": True,
        "violations": 0,
    }


def verify_witness(path: Path, replay: dict) -> None:
    saved = json.loads(path.read_bytes())
    metadata = saved["metadata"]
    require((metadata["branch"], metadata["round"]) == ("01", 26), "round")
    require(metadata["previous_round_commit"] is None and
            metadata["previous_round_commit_available"] is False, "parent")
    require(metadata["previous_round_witness_sha256"] ==
            "dc68d498db20a62f1408e70042a21d7c3ab4727a739659de7b9ba8dbec25d334",
            "previous witness")
    require([row["id"] for row in saved["arbitrary_order_theorems"]] ==
            ["B01-T095", "B01-T096"], "theorem ids")
    require(saved["gaussian_second_model_audit"] == replay, "mathematical audit")
    for key in ("gaussian_q_binomial_second_model_proved",
                "gaussian_two_sided_product_envelope_proved",
                "gaussian_root_independent_bounded_shift_proved",
                "gaussian_finite_modification_migration_proved",
                "second_independent_model_classified",
                "second_independent_model_migration_completed"):
        require(metadata[key] is True, key)
    for key in ("second_independent_model_pointwise_first_rank_classified",
                "second_independent_model_variational_recoil_law_classified",
                "binomial_root_slope_formula_transferred_verbatim",
                "arbitrary_finite_coefficient_decrease_classified",
                "original_problem_solved", "next_round_started"):
        require(metadata[key] is False, key)
    print(f"verified {path}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    replay = audit()
    if args.verify:
        path = (Path(__file__).resolve().parents[1] / "见证" / "运输"
                / "branch01-gaussian-second-model.json")
        verify_witness(path, replay)
        return
    print("independent audit passed: 99 exact old/new rank pairs, 22 replay rows, "
          "198 full envelopes, 99 core envelopes, 386 fixed-type checks, 0 violations")


if __name__ == "__main__":
    main()
