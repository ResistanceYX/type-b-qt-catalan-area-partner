#!/usr/bin/env python3
"""Independent standard-library audit for Branch 01, Round 028.

Normal audit mode reads no repository file.  Verification mode reads only the
Round-028 witness, never project source or earlier witnesses.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-gaussian-infinite-offset.json"
MODELS = ("unit_infinite", "negative_critical_infinite", "noncritical_geometric", "root_change_infinite")
FULL_FAMILIES = (
    ("unit_infinite", "old"),
    ("negative_critical_infinite", "old"),
    ("noncritical_geometric", "old"),
    ("root_change_infinite", "old"),
    ("root_change_infinite", "new"),
)
M_VALUES = (4, 5, 6, 7, 8, 12, 16, 24)
MODIFIED_TYPES = (1, 2, 4)


class AuditError(AssertionError):
    pass


def require(condition: bool, detail) -> None:
    if not condition:
        raise AuditError(detail)


def q_power(q: int, exponent: int) -> Fraction:
    return Fraction(q ** exponent) if exponent >= 0 else Fraction(1, q ** (-exponent))


@lru_cache(maxsize=None)
def gaussian(q: int, n: int, k: int) -> int:
    """Independent q-Pascal construction, not the main product implementation."""
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n - 1, k - 1) + q ** k * gaussian(q, n - 1, k)


def ratio_coefficient_compare(q: int, m: int, d: int, r: int, a: Fraction) -> int:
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
    """Bidirectional exact power scans replace the main logarithm ceiling."""
    base = least_offset(lambda s: weak_limit_passes(q, d, a, s))
    critical = a == q_power(q, d * (base + d))
    offset = least_offset(lambda s: strong_limit_passes(q, d, a, s))
    correction = int(critical and base + d < 0)
    require(offset == base + correction, (q, d, a, base, offset, correction))
    require(strong_limit_passes(q, d, a, offset), (q, d, a, "upper"))
    require(not strong_limit_passes(q, d, a, offset - 1), (q, d, a, "lower"))
    return {"base_offset": base, "eventual_offset": offset, "critical": critical,
            "critical_height": base + d if critical else None, "correction": correction}


def product_lower_bound(q: int) -> Fraction:
    finite_product = Fraction(1)
    for j in range(1, 13):
        finite_product *= 1 - Fraction(1, q ** j)
    tail = 1 - Fraction(1, (q - 1) * q ** 12)
    require(0 < tail < 1 and 0 < finite_product < 1, q)
    return finite_product * tail


def model_parameters(model: str, variant: str = "old") -> tuple[int, Fraction]:
    require(model in MODELS and variant in ("old", "new"), (model, variant))
    require(variant == "old" or model == "root_change_infinite", (model, variant))
    if model in ("unit_infinite", "negative_critical_infinite"):
        return 2, Fraction(1)
    if model == "noncritical_geometric":
        return 3, Fraction(3, 2)
    return 2, Fraction(16 if variant == "old" else 3)


def coefficient_at(model: str, variant: str, d: int) -> Fraction:
    require(type(d) is int and d >= 1, d)
    if model == "unit_infinite":
        return Fraction(1)
    if model == "negative_critical_infinite":
        return Fraction(1, 4) if d == 1 else Fraction(1)
    if model == "noncritical_geometric":
        return Fraction(3, 2) ** d
    require(model == "root_change_infinite", model)
    if variant == "new" and d == 1:
        return Fraction(1, 4)
    if variant == "new" and d == 2:
        return Fraction(8)
    if variant == "new" and d == 4:
        return Fraction(1, 5)
    if d == 1:
        return Fraction(16)
    return Fraction(2) ** d / (d + 1)


def tail_conditions(q: int, beta: Fraction, offset: int, start: int, c: Fraction) -> bool:
    return (beta ** start <= c * q_power(q, start * (offset + start)) and
            beta <= q_power(q, offset + 2 * start + 1))


@lru_cache(maxsize=None)
def offset_certificate(model: str, variant: str = "old",
                       excluded: tuple[int, ...] = ()) -> dict:
    q, beta = model_parameters(model, variant)
    require(tuple(sorted(set(excluded))) == excluded, excluded)
    c = product_lower_bound(q)
    for start in range(1, 129):
        prefix = [d for d in range(1, start) if d not in excluded]
        if not prefix:
            continue
        offsets = {d: independent_offset_data(
            q, d, coefficient_at(model, variant, d))["eventual_offset"] for d in prefix}
        offset = max(offsets.values())
        if not tail_conditions(q, beta, offset, start, c):
            continue
        for d in prefix + list(range(start, start + 8)):
            require(coefficient_at(model, variant, d) <= beta ** d, (model, variant, d, "envelope"))
        for d in (start, start + 1, start + 10):
            a = coefficient_at(model, variant, d)
            require(a <= c * q_power(q, d * (offset + d)), (model, variant, d, "tail sample"))
            require(independent_offset_data(q, d, a)["eventual_offset"] <= offset,
                    (model, variant, d, "offset sample"))
        attainers = [d for d in prefix if offsets[d] == offset]
        require(attainers, "attainer")
        return {
            "model": model, "variant": variant, "excluded_types": list(excluded),
            "q": q, "root_envelope": str(beta), "offset": offset,
            "prefix_offsets": {str(d): offsets[d] for d in prefix},
            "attainers": attainers, "tail_start": start,
            "tail_base_exponent": start * (offset + start),
            "tail_ratio_exponent": offset + 2 * start + 1,
            "finite_prefix_maximum_verified": True,
            "tail_induction_verified": True,
        }
    raise AuditError((model, variant, excluded, "tail certificate not found"))


def available_coefficients(model: str, variant: str, m: int,
                           excluded: tuple[int, ...] = ()) -> dict[int, Fraction]:
    return {d: coefficient_at(model, variant, d) for d in range(1, m + 1)
            if d not in excluded}


def rank_certificate(certificate: dict, m: int) -> dict:
    model, variant = certificate["model"], certificate["variant"]
    excluded = tuple(certificate["excluded_types"])
    q, beta = model_parameters(model, variant)
    require(m in M_VALUES, (model, variant, m))
    coefficients = available_coefficients(model, variant, m, excluded)
    require(coefficients, "empty audit family")
    for d, a in coefficients.items():
        require(a <= beta ** d, (model, variant, m, d, "envelope"))
    offset = certificate["offset"]
    predicted = 2 * m + offset
    direct = family_rank(coefficients, q, m)
    require(direct == predicted, (model, variant, excluded, m, direct, predicted))
    attainer = certificate["attainers"][0]
    fixed = fixed_rank(coefficients[attainer], q, m, attainer)
    require(fixed == predicted, (model, variant, m, attainer, fixed))
    require(predicted - 1 >= m and
            ratio_coefficient_compare(q, m, attainer, predicted - 1,
                                      coefficients[attainer]) < 0,
            (model, variant, m, attainer, "predecessor"))
    c = product_lower_bound(q)
    tail_checks = 0
    for d, a in coefficients.items():
        if d >= certificate["tail_start"]:
            require(a <= c * q_power(q, d * (offset + d)), (model, variant, m, d, "tail envelope"))
            require(ratio_coefficient_compare(q, m, d, predicted, a) >= 0,
                    (model, variant, m, d, "tail dominance"))
            tail_checks += 1
    return {
        "model": model, "variant": variant, "excluded_types": list(excluded),
        "q": q, "m": m, "offset": offset, "tail_start": certificate["tail_start"],
        "direct_family_rank": direct, "predicted_family_rank": predicted,
        "attainer": attainer, "attainer_fixed_rank": fixed,
        "attainer_fails_at_preceding_rank": True,
        "tail_actual_dominance_checks": tail_checks,
        "exact_infinite_subfamily_rank_verified": True,
    }


def modification_certificate(old_rows: dict[int, dict], new_rows: dict[int, dict],
                             core_rows: dict[int, dict], core: dict, m: int) -> dict:
    q = core["q"]
    old_offsets = {d: independent_offset_data(
        q, d, coefficient_at("root_change_infinite", "old", d))["eventual_offset"]
        for d in MODIFIED_TYPES}
    new_offsets = {d: independent_offset_data(
        q, d, coefficient_at("root_change_infinite", "new", d))["eventual_offset"]
        for d in MODIFIED_TYPES}
    old_offset = max(core["offset"], max(old_offsets.values()))
    new_offset = max(core["offset"], max(new_offsets.values()))
    require(old_offset == old_rows[m]["offset"] and new_offset == new_rows[m]["offset"],
            (m, old_offset, new_offset))
    old_modified_rank = max(fixed_rank(coefficient_at("root_change_infinite", "old", d), q, m, d)
                            for d in MODIFIED_TYPES)
    new_modified_rank = max(fixed_rank(coefficient_at("root_change_infinite", "new", d), q, m, d)
                            for d in MODIFIED_TYPES)
    old_decomposition = max(core_rows[m]["direct_family_rank"], old_modified_rank)
    new_decomposition = max(core_rows[m]["direct_family_rank"], new_modified_rank)
    require(old_decomposition == old_rows[m]["direct_family_rank"] and
            new_decomposition == new_rows[m]["direct_family_rank"], (m, "direct decomposition"))
    direct_difference = new_rows[m]["direct_family_rank"] - old_rows[m]["direct_family_rank"]
    predicted_difference = new_offset - old_offset
    require(direct_difference == predicted_difference, (m, direct_difference, predicted_difference))
    return {
        "q": q, "m": m, "modified_types": list(MODIFIED_TYPES),
        "core_offset": core["offset"],
        "old_modified_offsets": {str(d): old_offsets[d] for d in MODIFIED_TYPES},
        "new_modified_offsets": {str(d): new_offsets[d] for d in MODIFIED_TYPES},
        "old_offset": old_offset, "new_offset": new_offset,
        "old_direct_rank": old_rows[m]["direct_family_rank"],
        "new_direct_rank": new_rows[m]["direct_family_rank"],
        "old_core_finite_decomposition": old_decomposition,
        "new_core_finite_decomposition": new_decomposition,
        "direct_rank_difference": direct_difference,
        "predicted_rank_difference": predicted_difference,
        "exact_offset_variation_verified": True,
    }


@lru_cache(maxsize=1)
def model_audit() -> dict:
    full = {(model, variant): offset_certificate(model, variant)
            for model, variant in FULL_FAMILIES}
    core = offset_certificate("root_change_infinite", "old", MODIFIED_TYPES)
    full_rows = [rank_certificate(certificate, m)
                 for certificate in full.values() for m in M_VALUES]
    core_rows_list = [rank_certificate(core, m) for m in M_VALUES]
    old_rows = {m: rank_certificate(full[("root_change_infinite", "old")], m)
                for m in M_VALUES}
    new_rows = {m: rank_certificate(full[("root_change_infinite", "new")], m)
                for m in M_VALUES}
    core_rows = {row["m"]: row for row in core_rows_list}
    modifications = [modification_certificate(old_rows, new_rows, core_rows, core, m)
                     for m in M_VALUES]
    require(core["offset"] == -2 and core["tail_start"] == 7, "core certificate")
    require(full[("root_change_infinite", "old")]["offset"] == 3 and
            full[("root_change_infinite", "new")]["offset"] == 0, "root offsets")
    replay_rows = [row for row in full_rows + core_rows_list if row["m"] in (4, 8, 24)]
    per_family = {}
    for model, variant in FULL_FAMILIES:
        rows = [row for row in full_rows if row["model"] == model and row["variant"] == variant]
        per_family[f"{model}:{variant}"] = {
            "rank_checks": len(rows), "attainer_predecessor_checks": len(rows),
            "tail_actual_dominance_checks": sum(row["tail_actual_dominance_checks"] for row in rows),
        }
    per_family["root_change_infinite:core"] = {
        "rank_checks": len(core_rows_list), "attainer_predecessor_checks": len(core_rows_list),
        "tail_actual_dominance_checks": sum(row["tail_actual_dominance_checks"] for row in core_rows_list),
    }
    return {
        "full_offset_certificates": {
            f"{model}:{variant}": full[(model, variant)] for model, variant in FULL_FAMILIES},
        "core_offset_certificate": core,
        "exact_infinite_subfamily_rank_checks": len(full_rows) + len(core_rows_list),
        "attainer_predecessor_obstruction_checks": len(full_rows) + len(core_rows_list),
        "tail_induction_certificates": len(full) + 1,
        "tail_actual_dominance_checks": sum(
            row["tail_actual_dominance_checks"] for row in full_rows + core_rows_list),
        "finite_modification_rank_pairs": len(modifications),
        "modification_replays": len(modifications),
        "rank_replays": len(replay_rows),
        "per_family": per_family,
        "replay_rows": replay_rows,
        "representative_offset_change": {
            "old_offset": 3, "new_offset": 0, "core_offset": -2,
            "old_modified_type_offsets": modifications[-1]["old_modified_offsets"],
            "new_modified_type_offsets": modifications[-1]["new_modified_offsets"],
            "exact_rank_difference": -3,
        },
        "violations": 0,
    }


def verify() -> None:
    result = json.loads(WITNESS.read_bytes())
    require(result["round"] == 28 and result["branch"] == "01", "metadata")
    require(result["theorem_ids"] == ["B01-T099", "B01-T100"], "theorem ids")
    require(result["audit"] == model_audit(), "mathematical audit mismatch")
    print(f"verified {WITNESS}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = model_audit()
    if args.verify:
        verify()
        return
    print("independent infinite audit passed: "
          f"{result['exact_infinite_subfamily_rank_checks']} exact ranks, "
          f"{result['tail_induction_certificates']} tail certificates, "
          f"{result['tail_actual_dominance_checks']} tail dominance checks, "
          f"{result['finite_modification_rank_pairs']} modification pairs, "
          f"{result['rank_replays']} replay rows, {result['violations']} violations")


if __name__ == "__main__":
    main()
