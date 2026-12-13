#!/usr/bin/env python3
"""Independent standard-library audit for Branch 01, Round 027."""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-gaussian-limit-offset.json"
BASE_MODELS = ("negative_critical", "zero_critical", "positive_critical", "noncritical_finite")
MODIFIED_TYPES = (1, 2)


class AuditError(AssertionError):
    pass


def require(condition: bool, detail) -> None:
    if not condition:
        raise AuditError(detail)


def q_power(q: int, exponent: int) -> Fraction:
    if exponent >= 0:
        return Fraction(q ** exponent)
    return Fraction(1, q ** (-exponent))


@lru_cache(maxsize=None)
def gaussian(q: int, n: int, k: int) -> int:
    """Independently rebuild Gaussian coefficients by the q-Pascal recurrence."""
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n - 1, k - 1) + q ** k * gaussian(q, n - 1, k)


def ratio_coefficient_compare(q: int, m: int, d: int, r: int, a: Fraction) -> int:
    """Return the sign of H-A by integer Gaussian-coefficient cross multiplication."""
    left = gaussian(q, r, m) * a.denominator
    right = a.numerator * gaussian(q, r, m - d)
    return (left > right) - (left < right)


def fixed_rank(a: Fraction, q: int, m: int, d: int) -> int:
    r = m
    while ratio_coefficient_compare(q, m, d, r, a) < 0:
        r += 1
    return r


def family_rank(coefficients: dict[int, Fraction], q: int, m: int) -> int:
    r = m
    while any(ratio_coefficient_compare(q, m, d, r, a) < 0
              for d, a in coefficients.items()):
        r += 1
    return r


def weak_limit_passes(q: int, d: int, a: Fraction, offset: int) -> bool:
    return a <= q_power(q, d * (offset + d))


def strong_limit_passes(q: int, d: int, a: Fraction, offset: int) -> bool:
    limit = q_power(q, d * (offset + d))
    if a < limit:
        return True
    if a > limit:
        return False
    return offset + d >= 0


def least_offset(predicate) -> int:
    offset = 0
    while not predicate(offset):
        offset += 1
    while predicate(offset - 1):
        offset -= 1
    return offset


def independent_offset_data(q: int, d: int, a: Fraction) -> dict:
    """Find both offsets by bidirectional power scans, without logarithm ceilings."""
    base = least_offset(lambda s: weak_limit_passes(q, d, a, s))
    critical = a == q_power(q, d * (base + d))
    offset = least_offset(lambda s: strong_limit_passes(q, d, a, s))
    correction = int(critical and base + d < 0)
    require(offset == base + correction, (q, d, a, base, offset, correction))
    require(strong_limit_passes(q, d, a, offset), (q, d, a, "upper"))
    require(not strong_limit_passes(q, d, a, offset - 1), (q, d, a, "lower"))
    return {"base_offset": base, "eventual_offset": offset, "critical": critical,
            "critical_height": base + d if critical else None, "correction": correction}


def model_coefficients(model: str) -> tuple[int, dict[int, Fraction]]:
    if model == "negative_critical":
        return 2, {1: Fraction(1, 4)}
    if model == "zero_critical":
        return 2, {2: Fraction(1)}
    if model == "positive_critical":
        return 2, {2: Fraction(16)}
    if model == "noncritical_finite":
        return 3, {1: Fraction(1, 2), 2: Fraction(2), 3: Fraction(20)}
    if model == "mixed_modification":
        return 2, {1: Fraction(1, 4), 2: Fraction(16), 3: Fraction(3), 4: Fraction(1)}
    raise AuditError(model)


def modified_coefficients() -> dict[int, Fraction]:
    result = model_coefficients("mixed_modification")[1]
    result.update({1: Fraction(8), 2: Fraction(1)})
    return result


def model_m_values(model: str) -> tuple[int, ...]:
    start = max(3, max(model_coefficients(model)[1]))
    return tuple(range(start, 9)) + (12, 16, 24)


def family_certificate(model: str, coefficients: dict[int, Fraction], m: int,
                       variant: str = "old") -> dict:
    q, old = model_coefficients(model)
    require(m in model_m_values(model) and m >= max(coefficients), (model, m))
    if variant == "old":
        require(coefficients == old, (model, "old mismatch"))
    else:
        require(model == "mixed_modification" and variant == "new" and
                coefficients == modified_coefficients(), (model, "new mismatch"))
    types = tuple(sorted(coefficients))
    data = {d: independent_offset_data(q, d, coefficients[d]) for d in types}
    offsets = {d: data[d]["eventual_offset"] for d in types}
    base_offsets = {d: data[d]["base_offset"] for d in types}
    fixed_ranks = []
    critical_checks = 0
    noncritical_checks = 0
    for d in types:
        direct = fixed_rank(coefficients[d], q, m, d)
        require(direct == 2 * m + offsets[d], (model, variant, m, d, direct, offsets[d]))
        fixed_ranks.append(direct)
        require(strong_limit_passes(q, d, coefficients[d], offsets[d]), (model, m, d, "pass"))
        require(not strong_limit_passes(q, d, coefficients[d], offsets[d] - 1),
                (model, m, d, "minimal"))
        if data[d]["critical"]:
            base = base_offsets[d]
            height = data[d]["critical_height"]
            actual_sign = ratio_coefficient_compare(q, m, d, 2 * m + base, coefficients[d])
            expected_sign = (height > 0) - (height < 0)
            require(actual_sign == expected_sign,
                    (model, variant, m, d, actual_sign, expected_sign))
            critical_checks += 1
        else:
            noncritical_checks += 1
    family_offset = max(offsets.values())
    direct_family = family_rank(coefficients, q, m)
    require(direct_family == 2 * m + family_offset == max(fixed_ranks),
            (model, variant, m, direct_family, family_offset))
    require(all(strong_limit_passes(q, d, coefficients[d], family_offset) for d in types),
            (model, variant, m, "family upper"))
    require(any(not strong_limit_passes(q, d, coefficients[d], family_offset - 1)
                for d in types), (model, variant, m, "family lower"))
    critical_types = [d for d in types if data[d]["critical"]]
    return {
        "model": model, "variant": variant, "q": q, "m": m,
        "types": list(types),
        "coefficients": {str(d): str(coefficients[d]) for d in types},
        "base_offsets": {str(d): base_offsets[d] for d in types},
        "eventual_offsets": {str(d): offsets[d] for d in types},
        "critical_types": critical_types,
        "negative_critical_types": [d for d in critical_types if data[d]["critical_height"] < 0],
        "zero_critical_types": [d for d in critical_types if data[d]["critical_height"] == 0],
        "positive_critical_types": [d for d in critical_types if data[d]["critical_height"] > 0],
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
                (m, "support"))
        require(new[1] > old[1] and new[2] < old[2], (m, "mixed"))
        predicted_change = new_row["family_offset"] - old_row["family_offset"]
        actual_change = new_row["direct_family_rank"] - old_row["direct_family_rank"]
        require(actual_change == predicted_change == 2, (m, actual_change, predicted_change))
        require(old_row["family_offset"] == 0 and new_row["family_offset"] == 2,
                (m, "offsets"))
        modification_rows.append({
            "model": model, "q": q, "m": m, "modified_types": list(MODIFIED_TYPES),
            "old_offset": old_row["family_offset"], "new_offset": new_row["family_offset"],
            "old_rank": old_row["direct_family_rank"], "new_rank": new_row["direct_family_rank"],
            "predicted_eventual_change": predicted_change,
            "actual_change": actual_change, "exact_offset_variation_verified": True,
        })
        per_model[model] += 1
    require(counterexample is not None, "counterexample")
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


def verify() -> None:
    result = json.loads(WITNESS.read_bytes())
    require(result["metadata"]["round"] == 27, "round")
    require([row["id"] for row in result["arbitrary_order_theorems"]] ==
            ["B01-T097", "B01-T098"], "theorem ids")
    require(result["gaussian_limit_offset_audit"] == model_audit(), "mathematical audit mismatch")
    print(f"verified {WITNESS}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = model_audit()
    if args.verify:
        verify()
        return
    print("independent audit passed: "
          f"{result['exact_finite_family_rank_checks']} exact finite-family ranks, "
          f"{result['fixed_type_eventual_rank_checks']} fixed-type offsets, "
          f"{result['critical_exact_sign_checks']} critical signs, "
          f"{result['noncritical_limit_checks']} noncritical limits, "
          f"{result['finite_modification_rank_pairs']} modification pairs, "
          f"{len(result['rank_replays'])} replay rows, {result['violations']} violations")


if __name__ == "__main__":
    main()
