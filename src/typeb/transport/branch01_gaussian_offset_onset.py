#!/usr/bin/env python3
"""Branch 01, Round 029: exact fixed-type onset and finite family onset.

The arbitrary-parameter proofs are in the theorem document.  Exact finite
computations only audit the resulting proof-derived certificates.  No saved
rank target, coefficient fitting, or solver is used.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys

from . import branch01_gaussian_infinite_offset as infinite
from . import branch01_gaussian_limit_offset as finite
from . import branch01_gaussian_second_model as base

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-gaussian-offset-onset.json"
VerificationError = infinite.VerificationError
require = infinite.require
canonical_bytes = infinite.canonical_bytes

BRANCH = "01"
ROUND = 29
DATE = "2026-12-13"
PREVIOUS_ROUND_COMMIT = None
PREVIOUS_ROUND_WITNESS_SHA256 = "2028c03605edf1e32eaf6991d73598ebe69424725c6c68af0afdb9f0a4236c67"
FIXED_MODELS = (
    "positive_transient", "positive_critical", "zero_critical",
    "negative_transient", "negative_critical", "higher_dimensional_transient",
)
MODIFICATION_M_VALUES = (2, 3, 4, 5, 6, 7, 8, 12)


def fixed_model(model: str) -> tuple[int, int, Fraction]:
    if model == "positive_transient":
        return 2, 1, Fraction(3)
    if model == "positive_critical":
        return 2, 1, Fraction(2)
    if model == "zero_critical":
        return 2, 1, Fraction(1)
    if model == "negative_transient":
        return 2, 1, Fraction(9, 20)
    if model == "negative_critical":
        return 2, 1, Fraction(1, 4)
    if model == "higher_dimensional_transient":
        return 2, 2, Fraction(17)
    raise VerificationError(model)


def offset_ratio(q: int, d: int, m: int, u: int) -> Fraction:
    require(m >= d and m + u >= 0, (q, d, m, u, "inadmissible"))
    return base.gaussian_ratio(q, m, d, 2 * m + u)


@lru_cache(maxsize=None)
def fixed_onset_data(q: int, d: int, a: Fraction) -> dict:
    """Exact least onset of the eventual line inside its admissible region."""
    data = finite.eventual_offset_data(q, d, a)
    s = data["eventual_offset"]
    h = s + d
    start = max(d, -s)
    lower = list(range(1 - d, s)) if h > 0 else []
    onset = start
    if h < 0:
        require(a < base.q_power(q, d * h), (q, d, a, "negative final limit"))
        while offset_ratio(q, d, onset, s) < a:
            onset += 1
        if onset > start:
            require(offset_ratio(q, d, onset - 1, s) < a,
                    (q, d, a, "negative minimality"))
        direction = "above"
        early_sign = 1
    elif h == 0:
        require(a <= 1 and offset_ratio(q, d, onset, s) == 1,
                (q, d, a, "zero final limit"))
        direction = "exact"
        early_sign = 0
    else:
        require(a > base.q_power(q, d * (h - 1)), (q, d, a, "positive previous limit"))
        require(offset_ratio(q, d, onset, s) > a, (q, d, a, "positive final pass"))
        while any(offset_ratio(q, d, onset, u) >= a for u in lower):
            onset += 1
        if onset > start:
            require(any(offset_ratio(q, d, onset - 1, u) >= a for u in lower),
                    (q, d, a, "positive minimality"))
        require(offset_ratio(q, d, onset, s) > a, (q, d, a, "positive onset pass"))
        direction = "below"
        early_sign = -1
    return {
        "q": q, "d": d, "coefficient": str(a),
        "base_offset": data["base_offset"], "eventual_offset": s,
        "critical_height": h, "admissible_start": start,
        "exact_onset": onset, "lower_transient_offsets": lower,
        "preonset_deviation_sign": early_sign,
        "transient_direction": direction,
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
    direct = base.fixed_type_rank(a, q, m, d)
    line = 2 * m + certificate["eventual_offset"]
    actual_sign = (direct > line) - (direct < line)
    expected_sign = (certificate["preonset_deviation_sign"]
                     if m < certificate["exact_onset"] else 0)
    require(actual_sign == expected_sign,
            (certificate["model"], m, direct, line, actual_sign, expected_sign))
    return {
        "model": certificate["model"], "q": q, "d": d, "m": m,
        "coefficient": str(a), "eventual_offset": certificate["eventual_offset"],
        "admissible_start": certificate["admissible_start"],
        "exact_onset": certificate["exact_onset"],
        "direct_fixed_rank": direct, "eventual_line_rank": line,
        "deviation_sign": actual_sign,
        "exact_onset_formula_verified": m >= certificate["exact_onset"],
    }


@lru_cache(maxsize=None)
def family_onset_certificate(model: str, variant: str = "old",
                             excluded: tuple[int, ...] = ()) -> dict:
    tail = infinite.offset_certificate(model, variant, excluded)
    q = tail["q"]
    prefix = [int(d) for d in tail["prefix_offsets"]]
    onsets = {d: fixed_onset_data(q, d, infinite.coefficient_at(model, variant, d))["exact_onset"]
              for d in prefix}
    onset = max([1, -tail["offset"]] + list(onsets.values()))
    return {
        "model": model, "variant": variant, "excluded_types": list(excluded),
        "q": q, "offset": tail["offset"], "tail_start": tail["tail_start"],
        "attainers": tail["attainers"],
        "prefix_offsets": tail["prefix_offsets"],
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
    coefficients = infinite.available_coefficients(model, variant, m, excluded)
    direct = base.subset_family_rank(coefficients, q, m)
    predicted = 2 * m + offset
    require(direct == predicted, (model, variant, excluded, m, direct, predicted))
    attainer = certificate["attainers"][0]
    attainer_rank = base.fixed_type_rank(coefficients[attainer], q, m, attainer)
    require(attainer_rank == predicted and
            (predicted - 1 < m or
             not base.coefficient_dominates(coefficients[attainer], q, m, attainer, predicted - 1)),
            (model, variant, m, attainer, "attainer"))
    prefix_checks = 0
    for d_text, s in certificate["prefix_offsets"].items():
        d = int(d_text)
        require(base.fixed_type_rank(coefficients[d], q, m, d) == 2 * m + s,
                (model, variant, m, d, "prefix onset"))
        prefix_checks += 1
    tail_checks = 0
    for d, a in coefficients.items():
        if d >= certificate["tail_start"]:
            require(base.coefficient_dominates(a, q, m, d, predicted),
                    (model, variant, m, d, "tail"))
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
def build_model_audit() -> dict:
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
            for model, variant in infinite.FULL_FAMILIES}
    core = family_onset_certificate("root_change_infinite", "old", infinite.MODIFIED_TYPES)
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


def run_verification() -> dict:
    return {
        "schema": "typeb.branch01.gaussian_offset_onset.v1",
        "branch": BRANCH, "round": ROUND, "date": DATE,
        "status": "proved_and_locally_verified",
        "theorem_ids": ["B01-T101", "B01-T102"],
        "previous_round_commit": PREVIOUS_ROUND_COMMIT,
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "scope": {
            "fixed_type_exact_onset_within_admissible_region": True,
            "finite_root_subfamily_finite_sufficient_onset": True,
            "arbitrary_finite_modification_common_onset": True,
            "preonset_pointwise_rank_values_classified": False,
            "minimal_family_onset_classified": False,
            "infinite_root_case_classified": False,
        },
        "statements": {
            "fixed_type_onset": "The exact factorization at 2m+u gives monotone approach according to the sign of u+d. The least finite onset M_sharp is certified by finitely many lower-offset failures when h>0, is M_0 when h=0, and is the least final-offset pass when h<0; early deviations lie respectively below or above the eventual line.",
            "family_onset": "For any nonempty finite-root type set, the maximum of 1, -S and the finite prefix fixed-type onsets joins the Round-028 tail certificate into a finite uniform sufficient onset. Arbitrary finite modifications have the exact offset difference after the maximum of the old and new certificate onsets.",
        },
        "audit": build_model_audit(),
        "theorem_status": {
            "gaussian_fixed_type_limit_offset_classified": True,
            "gaussian_infinite_family_limit_offset_classified": True,
            "gaussian_fixed_type_eventual_formula_exact_onset_classified": True,
            "gaussian_infinite_family_finite_onset_certificate_proved": True,
            "gaussian_finite_modification_uniform_onset_certificate_proved": True,
            "second_independent_model_variational_recoil_law_classified": True,
            "second_independent_model_pointwise_first_rank_classified": False,
            "gaussian_preonset_pointwise_rank_classified": False,
            "gaussian_minimal_family_onset_classified": False,
            "gaussian_infinite_root_case_classified": False,
            "original_problem_solved": False,
        },
        "notes": [
            "The exact onset is least for each fixed type inside the final line's admissible region; the family certificate onset is sufficient and is not claimed minimal.",
            "Finite scans terminate by the arbitrary-parameter monotone-limit proof and do not fit or replace that proof.",
            "Pre-onset numerical rank values, infinite root envelopes, and the original problem remain unclassified.",
            "Rounds 022-028 remain without real parent commits; NO_GIT_METADATA: local commit not performed.",
        ],
    }


def make_witness(path: Path = DEFAULT_WITNESS) -> dict:
    witness = run_verification()
    witness.update({
        "produced_by": "src/typeb/transport/branch01_gaussian_offset_onset.py",
        "previous_round_module_sha256": hashlib.sha256(Path(infinite.__file__).read_bytes()).hexdigest(),
        "fixed_offset_module_sha256": hashlib.sha256(Path(finite.__file__).read_bytes()).hexdigest(),
        "gaussian_model_module_sha256": hashlib.sha256(Path(base.__file__).read_bytes()).hexdigest(),
    })
    require(not path.exists(), ("refusing to overwrite canonical witness", path))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(witness))
    return witness


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.write:
        make_witness()
        return 0
    result = run_verification()
    audit = result["audit"]
    if not args.verify:
        print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print("Gaussian onset audit passed: "
              f"{audit['fixed_exact_rank_checks']} fixed-type ranks, "
              f"{audit['exact_family_rank_after_certificate_checks']} family ranks, "
              f"{audit['family_tail_actual_dominance_checks']} tail checks, "
              f"{audit['finite_modification_exact_rank_pairs']} modification pairs, 0 violations")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationError as error:
        print(f"verification failed: {error}", file=sys.stderr)
        raise SystemExit(1)
