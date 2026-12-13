#!/usr/bin/env python3
"""Independent standard-library audit for Branch 01, Round 029.

Normal mode reads no repository file.  Verification mode reads only the new
witness.  Gaussian coefficients and all onset scans are rebuilt independently.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-gaussian-offset-onset.json"
MODELS = ("unit_infinite", "negative_critical_infinite", "noncritical_geometric", "root_change_infinite")
FULL_FAMILIES = (
    ("unit_infinite", "old"), ("negative_critical_infinite", "old"),
    ("noncritical_geometric", "old"), ("root_change_infinite", "old"),
    ("root_change_infinite", "new"),
)
FIXED_MODELS = (
    "positive_transient", "positive_critical", "zero_critical",
    "negative_transient", "negative_critical", "higher_dimensional_transient",
)
MODIFIED_TYPES = (1, 2, 4)
MODIFICATION_M_VALUES = (2, 3, 4, 5, 6, 7, 8, 12)


class AuditError(AssertionError):
    pass


def require(condition: bool, detail) -> None:
    if not condition:
        raise AuditError(detail)


def q_power(q: int, exponent: int) -> Fraction:
    return Fraction(q ** exponent) if exponent >= 0 else Fraction(1, q ** (-exponent))


@lru_cache(maxsize=None)
def gaussian(q: int, n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n - 1, k - 1) + q ** k * gaussian(q, n - 1, k)


def compare(q: int, m: int, d: int, r: int, a: Fraction) -> int:
    left = gaussian(q, r, m) * a.denominator
    right = a.numerator * gaussian(q, r, m - d)
    return (left > right) - (left < right)


def offset_compare(q: int, d: int, m: int, u: int, a: Fraction) -> int:
    require(m >= d and m + u >= 0, (q, d, m, u, "inadmissible"))
    return compare(q, m, d, 2 * m + u, a)


def fixed_rank(a: Fraction, q: int, m: int, d: int) -> int:
    r = m
    while compare(q, m, d, r, a) < 0:
        r += 1
    return r


def family_rank(coefficients: dict[int, Fraction], q: int, m: int) -> int:
    r = m
    while any(compare(q, m, d, r, a) < 0 for d, a in coefficients.items()):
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
    base = least_offset(lambda s: weak_limit_passes(q, d, a, s))
    critical = a == q_power(q, d * (base + d))
    offset = least_offset(lambda s: strong_limit_passes(q, d, a, s))
    correction = int(critical and base + d < 0)
    require(offset == base + correction, (q, d, a, base, offset, correction))
    require(strong_limit_passes(q, d, a, offset), (q, d, a, "upper"))
    require(not strong_limit_passes(q, d, a, offset - 1), (q, d, a, "lower"))
    return {"base_offset": base, "eventual_offset": offset, "critical": critical,
            "critical_height": base + d if critical else None, "correction": correction}


def fixed_model(model: str) -> tuple[int, int, Fraction]:
    values = {
        "positive_transient": (2, 1, Fraction(3)),
        "positive_critical": (2, 1, Fraction(2)),
        "zero_critical": (2, 1, Fraction(1)),
        "negative_transient": (2, 1, Fraction(9, 20)),
        "negative_critical": (2, 1, Fraction(1, 4)),
        "higher_dimensional_transient": (2, 2, Fraction(17)),
    }
    require(model in values, model)
    return values[model]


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


def product_lower_bound(q: int) -> Fraction:
    value = Fraction(1)
    for j in range(1, 13):
        value *= 1 - Fraction(1, q ** j)
    return value * (1 - Fraction(1, (q - 1) * q ** 12))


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
        offsets = {d: independent_offset_data(q, d, coefficient_at(model, variant, d))["eventual_offset"]
                   for d in prefix}
        offset = max(offsets.values())
        base_ok = beta ** start <= c * q_power(q, start * (offset + start))
        ratio_ok = beta <= q_power(q, offset + 2 * start + 1)
        if not (base_ok and ratio_ok):
            continue
        for d in prefix + list(range(start, start + 8)):
            require(coefficient_at(model, variant, d) <= beta ** d, (model, variant, d, "envelope"))
        for d in (start, start + 1, start + 10):
            a = coefficient_at(model, variant, d)
            require(a <= c * q_power(q, d * (offset + d)), (model, variant, d, "tail"))
            require(independent_offset_data(q, d, a)["eventual_offset"] <= offset,
                    (model, variant, d, "offset"))
        attainers = [d for d in prefix if offsets[d] == offset]
        require(attainers, "attainer")
        return {
            "model": model, "variant": variant, "excluded_types": list(excluded),
            "q": q, "root_envelope": str(beta), "offset": offset,
            "prefix_offsets": {str(d): offsets[d] for d in prefix},
            "attainers": attainers, "tail_start": start,
            "tail_base_exponent": start * (offset + start),
            "tail_ratio_exponent": offset + 2 * start + 1,
            "finite_prefix_maximum_verified": True, "tail_induction_verified": True,
        }
    raise AuditError((model, variant, excluded, "no tail certificate"))


@lru_cache(maxsize=None)
def fixed_onset_data(q: int, d: int, a: Fraction) -> dict:
    """Independent onset scan driven by q-Pascal comparisons, not main ratios."""
    data = independent_offset_data(q, d, a)
    s, h = data["eventual_offset"], data["eventual_offset"] + d
    start = max(d, -s)
    lower = list(range(1 - d, s)) if h > 0 else []
    onset = start
    if h < 0:
        require(a < q_power(q, d * h), (q, d, a, "negative limit"))
        while offset_compare(q, d, onset, s, a) < 0:
            onset += 1
        if onset > start:
            require(offset_compare(q, d, onset - 1, s, a) < 0, "negative minimality")
        direction, early_sign = "above", 1
    elif h == 0:
        require(a <= 1 and offset_compare(q, d, onset, s, a) == 0, "zero limit")
        direction, early_sign = "exact", 0
    else:
        require(a > q_power(q, d * (h - 1)), (q, d, a, "positive previous"))
        require(offset_compare(q, d, onset, s, a) > 0, "positive final")
        while any(offset_compare(q, d, onset, u, a) >= 0 for u in lower):
            onset += 1
        if onset > start:
            require(any(offset_compare(q, d, onset - 1, u, a) >= 0 for u in lower),
                    "positive minimality")
        require(offset_compare(q, d, onset, s, a) > 0, "positive onset")
        direction, early_sign = "below", -1
    return {
        "q": q, "d": d, "coefficient": str(a),
        "base_offset": data["base_offset"], "eventual_offset": s,
        "critical_height": h, "admissible_start": start,
        "exact_onset": onset, "lower_transient_offsets": lower,
        "preonset_deviation_sign": early_sign, "transient_direction": direction,
        "onset_is_minimal_within_admissible_region": True,
    }


@lru_cache(maxsize=None)
def fixed_case_certificate(model: str) -> dict:
    q, d, a = fixed_model(model)
    return {"model": model, **fixed_onset_data(q, d, a)}


def fixed_rank_row(certificate: dict, m: int) -> dict:
    q, d = certificate["q"], certificate["d"]
    a = Fraction(certificate["coefficient"])
    require(certificate["admissible_start"] <= m <= certificate["exact_onset"] + 4,
            (certificate["model"], m))
    direct = fixed_rank(a, q, m, d)
    line = 2 * m + certificate["eventual_offset"]
    actual_sign = (direct > line) - (direct < line)
    expected_sign = (certificate["preonset_deviation_sign"]
                     if m < certificate["exact_onset"] else 0)
    require(actual_sign == expected_sign, (certificate["model"], m, direct, line))
    return {
        "model": certificate["model"], "q": q, "d": d, "m": m,
        "coefficient": str(a), "eventual_offset": certificate["eventual_offset"],
        "admissible_start": certificate["admissible_start"],
        "exact_onset": certificate["exact_onset"],
        "direct_fixed_rank": direct, "eventual_line_rank": line,
        "deviation_sign": actual_sign,
        "exact_onset_formula_verified": m >= certificate["exact_onset"],
    }


def available_coefficients(model: str, variant: str, m: int,
                           excluded: tuple[int, ...] = ()) -> dict[int, Fraction]:
    return {d: coefficient_at(model, variant, d) for d in range(1, m + 1)
            if d not in excluded}


@lru_cache(maxsize=None)
def family_onset_certificate(model: str, variant: str = "old",
                             excluded: tuple[int, ...] = ()) -> dict:
    tail = offset_certificate(model, variant, excluded)
    q = tail["q"]
    prefix = [int(d) for d in tail["prefix_offsets"]]
    onsets = {d: fixed_onset_data(q, d, coefficient_at(model, variant, d))["exact_onset"]
              for d in prefix}
    onset = max([1, -tail["offset"]] + list(onsets.values()))
    return {
        "model": model, "variant": variant, "excluded_types": list(excluded),
        "q": q, "offset": tail["offset"], "tail_start": tail["tail_start"],
        "attainers": tail["attainers"], "prefix_offsets": tail["prefix_offsets"],
        "prefix_exact_onsets": {str(d): onsets[d] for d in prefix},
        "uniform_sufficient_onset": onset,
        "finite_prefix_and_tail_join_verified": True,
        "minimal_family_onset_claimed": False,
    }


def family_rank_row(certificate: dict, m: int) -> dict:
    model, variant = certificate["model"], certificate["variant"]
    excluded = tuple(certificate["excluded_types"])
    q, offset = certificate["q"], certificate["offset"]
    require(m >= certificate["uniform_sufficient_onset"], (model, variant, m))
    coefficients = available_coefficients(model, variant, m, excluded)
    direct = family_rank(coefficients, q, m)
    predicted = 2 * m + offset
    require(direct == predicted, (model, variant, excluded, m, direct, predicted))
    attainer = certificate["attainers"][0]
    attainer_rank = fixed_rank(coefficients[attainer], q, m, attainer)
    require(attainer_rank == predicted and
            (predicted - 1 < m or compare(q, m, attainer, predicted - 1,
                                          coefficients[attainer]) < 0),
            (model, variant, m, attainer, "attainer"))
    prefix_checks = 0
    for d_text, s in certificate["prefix_offsets"].items():
        d = int(d_text)
        require(fixed_rank(coefficients[d], q, m, d) == 2 * m + s,
                (model, variant, m, d, "prefix"))
        prefix_checks += 1
    tail_checks = 0
    for d, a in coefficients.items():
        if d >= certificate["tail_start"]:
            require(compare(q, m, d, predicted, a) >= 0, (model, variant, m, d, "tail"))
            tail_checks += 1
    return {
        "model": model, "variant": variant, "excluded_types": list(excluded),
        "q": q, "m": m, "offset": offset,
        "uniform_sufficient_onset": certificate["uniform_sufficient_onset"],
        "tail_start": certificate["tail_start"],
        "direct_family_rank": direct, "predicted_family_rank": predicted,
        "attainer": attainer, "attainer_fixed_rank": attainer_rank,
        "attainer_fails_at_preceding_rank": True,
        "prefix_fixed_rank_checks": prefix_checks,
        "tail_actual_dominance_checks": tail_checks,
        "exact_family_rank_after_certificate_verified": True,
    }


def family_m_values(certificate: dict) -> tuple[int, ...]:
    onset = certificate["uniform_sufficient_onset"]
    return tuple(range(onset, onset + 5)) + (onset + 8,)


@lru_cache(maxsize=1)
def model_audit() -> dict:
    fixed_certificates = {model: fixed_case_certificate(model) for model in FIXED_MODELS}
    fixed_rows = []
    for certificate in fixed_certificates.values():
        for m in range(certificate["admissible_start"], certificate["exact_onset"] + 5):
            fixed_rows.append(fixed_rank_row(certificate, m))
    fixed_replays = [row for row in fixed_rows
                     if row["m"] == row["exact_onset"] or
                     (row["exact_onset"] > row["admissible_start"] and
                      row["m"] == row["exact_onset"] - 1)]
    full = {(model, variant): family_onset_certificate(model, variant)
            for model, variant in FULL_FAMILIES}
    core = family_onset_certificate("root_change_infinite", "old", MODIFIED_TYPES)
    families = dict(full)
    families[("root_change_infinite", "core")] = core
    family_rows = []
    for certificate in families.values():
        for m in family_m_values(certificate):
            family_rows.append(family_rank_row(certificate, m))
    old_rows = {m: family_rank_row(full[("root_change_infinite", "old")], m)
                for m in MODIFICATION_M_VALUES}
    new_rows = {m: family_rank_row(full[("root_change_infinite", "new")], m)
                for m in MODIFICATION_M_VALUES}
    common_onset = max(full[("root_change_infinite", "old")]["uniform_sufficient_onset"],
                       full[("root_change_infinite", "new")]["uniform_sufficient_onset"])
    require(common_onset == 2, common_onset)
    modifications = []
    for m in MODIFICATION_M_VALUES:
        old, new = old_rows[m], new_rows[m]
        difference = new["direct_family_rank"] - old["direct_family_rank"]
        predicted = new["offset"] - old["offset"]
        require(difference == predicted == -3, (m, difference, predicted))
        modifications.append({
            "q": 2, "m": m, "common_certificate_onset": common_onset,
            "old_offset": old["offset"], "new_offset": new["offset"],
            "old_direct_rank": old["direct_family_rank"],
            "new_direct_rank": new["direct_family_rank"],
            "direct_rank_difference": difference,
            "predicted_rank_difference": predicted,
            "exact_variation_after_finite_onset_verified": True,
        })
    require(core["uniform_sufficient_onset"] == 6, core)
    family_replays = []
    for key, certificate in families.items():
        row = family_rank_row(certificate, certificate["uniform_sufficient_onset"])
        if key == ("root_change_infinite", "core"):
            row = dict(row, audit_family="root_change_infinite:core")
        family_replays.append(row)
    return {
        "fixed_onset_certificates": fixed_certificates,
        "fixed_exact_rank_checks": len(fixed_rows),
        "fixed_preonset_deviation_checks": sum(
            row["m"] < row["exact_onset"] for row in fixed_rows),
        "fixed_postonset_rank_checks": sum(
            row["m"] >= row["exact_onset"] for row in fixed_rows),
        "minimal_onset_obstruction_checks": sum(
            certificate["exact_onset"] > certificate["admissible_start"]
            for certificate in fixed_certificates.values()),
        "fixed_replays": fixed_replays,
        "family_onset_certificates": {
            f"{model}:{variant}": families[(model, variant)] for model, variant in families},
        "exact_family_rank_after_certificate_checks": len(family_rows),
        "family_attainer_predecessor_checks": len(family_rows),
        "family_prefix_fixed_rank_checks": sum(row["prefix_fixed_rank_checks"] for row in family_rows),
        "family_tail_actual_dominance_checks": sum(
            row["tail_actual_dominance_checks"] for row in family_rows),
        "family_replays": family_replays,
        "finite_modification_exact_rank_pairs": len(modifications),
        "modification_replays": modifications,
        "representative_uniform_change": {
            "old_onset": full[("root_change_infinite", "old")]["uniform_sufficient_onset"],
            "new_onset": full[("root_change_infinite", "new")]["uniform_sufficient_onset"],
            "common_onset": common_onset,
            "core_onset": core["uniform_sufficient_onset"],
            "old_offset": 3, "new_offset": 0, "core_offset": -2,
            "exact_rank_difference_from_common_onset": -3,
        },
        "violations": 0,
    }


def verify() -> None:
    result = json.loads(WITNESS.read_bytes())
    require(result["round"] == 29 and result["branch"] == "01", "metadata")
    require(result["theorem_ids"] == ["B01-T101", "B01-T102"], "theorem ids")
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
    print("independent onset audit passed: "
          f"{result['fixed_exact_rank_checks']} fixed-type ranks, "
          f"{result['exact_family_rank_after_certificate_checks']} family ranks, "
          f"{result['family_tail_actual_dominance_checks']} tail checks, "
          f"{result['finite_modification_exact_rank_pairs']} modification pairs, "
          f"{result['violations']} violations")


if __name__ == "__main__":
    main()
