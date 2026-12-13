#!/usr/bin/env python3
"""Branch 01, Round 028: infinite Gaussian offset sealing and variation.

Arbitrary-parameter proofs are in the theorem text.  This module constructs
proof-derived finite-prefix/tail certificates and performs exact finite audits.
It reads no saved target, fits no formula, and uses no solver.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys

from . import branch01_gaussian_limit_offset as finite
from . import branch01_gaussian_second_model as base

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-gaussian-infinite-offset.json"
VerificationError = finite.VerificationError
require = finite.require
canonical_bytes = finite.canonical_bytes

BRANCH = "01"
ROUND = 28
DATE = "2026-12-13"
PREVIOUS_ROUND_COMMIT = None
PREVIOUS_ROUND_WITNESS_SHA256 = "fd573aaba131adaaf208fe43300c4763c18b169f961fed8ee9e8f7e042a8bdb4"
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


def tail_conditions(q: int, beta: Fraction, offset: int, start: int,
                    c: Fraction) -> bool:
    """The exact induction base and the first nondecreasing-ratio condition."""
    base_ok = beta ** start <= c * base.q_power(q, start * (offset + start))
    ratio_ok = beta <= base.q_power(q, offset + 2 * start + 1)
    return base_ok and ratio_ok


@lru_cache(maxsize=None)
def offset_certificate(model: str, variant: str = "old",
                       excluded: tuple[int, ...] = ()) -> dict:
    """Compute S on a finite prefix and inductively seal every later type."""
    q, beta = model_parameters(model, variant)
    require(tuple(sorted(set(excluded))) == excluded, excluded)
    c = base.product_lower_bound(q)
    for start in range(1, 129):
        prefix = [d for d in range(1, start) if d not in excluded]
        if not prefix:
            continue
        offsets = {d: finite.eventual_offset_data(
            q, d, coefficient_at(model, variant, d))["eventual_offset"] for d in prefix}
        offset = max(offsets.values())
        if not tail_conditions(q, beta, offset, start, c):
            continue
        for d in prefix + list(range(start, start + 8)):
            require(coefficient_at(model, variant, d) <= beta ** d,
                    (model, variant, d, "root envelope"))
        for d in (start, start + 1, start + 10):
            a = coefficient_at(model, variant, d)
            require(a <= c * base.q_power(q, d * (offset + d)),
                    (model, variant, d, "tail induction sample"))
            require(finite.eventual_offset_data(q, d, a)["eventual_offset"] <= offset,
                    (model, variant, d, "tail offset sample"))
        attainers = [d for d in prefix if offsets[d] == offset]
        require(attainers, (model, variant, "attainer"))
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
    raise VerificationError((model, variant, excluded, "tail certificate not found"))


def available_coefficients(model: str, variant: str, m: int,
                           excluded: tuple[int, ...] = ()) -> dict[int, Fraction]:
    return {d: coefficient_at(model, variant, d) for d in range(1, m + 1)
            if d not in excluded}


def rank_certificate(certificate: dict, m: int) -> dict:
    model = certificate["model"]
    variant = certificate["variant"]
    excluded = tuple(certificate["excluded_types"])
    q, beta = model_parameters(model, variant)
    require(m in M_VALUES, (model, variant, m))
    coefficients = available_coefficients(model, variant, m, excluded)
    require(coefficients, (model, variant, m, "empty audit family"))
    for d, a in coefficients.items():
        require(a <= beta ** d, (model, variant, m, d, "envelope"))
    offset = certificate["offset"]
    predicted = 2 * m + offset
    direct = base.subset_family_rank(coefficients, q, m)
    require(direct == predicted, (model, variant, excluded, m, direct, predicted))
    attainer = certificate["attainers"][0]
    fixed_rank = base.fixed_type_rank(coefficients[attainer], q, m, attainer)
    require(fixed_rank == predicted, (model, variant, m, attainer, fixed_rank))
    require(predicted - 1 >= m and
            not base.coefficient_dominates(coefficients[attainer], q, m, attainer, predicted - 1),
            (model, variant, m, attainer, "predecessor"))
    c = base.product_lower_bound(q)
    tail_checks = 0
    for d, a in coefficients.items():
        if d >= certificate["tail_start"]:
            require(a <= c * base.q_power(q, d * (offset + d)),
                    (model, variant, m, d, "tail envelope"))
            require(base.coefficient_dominates(a, q, m, d, predicted),
                    (model, variant, m, d, "tail actual dominance"))
            tail_checks += 1
    return {
        "model": model, "variant": variant, "excluded_types": list(excluded),
        "q": q, "m": m, "offset": offset, "tail_start": certificate["tail_start"],
        "direct_family_rank": direct, "predicted_family_rank": predicted,
        "attainer": attainer, "attainer_fixed_rank": fixed_rank,
        "attainer_fails_at_preceding_rank": True,
        "tail_actual_dominance_checks": tail_checks,
        "exact_infinite_subfamily_rank_verified": True,
    }


def modification_certificate(old_rows: dict[int, dict], new_rows: dict[int, dict],
                             core_rows: dict[int, dict], core: dict, m: int) -> dict:
    q = core["q"]
    old_offsets = {d: finite.eventual_offset_data(
        q, d, coefficient_at("root_change_infinite", "old", d))["eventual_offset"]
        for d in MODIFIED_TYPES}
    new_offsets = {d: finite.eventual_offset_data(
        q, d, coefficient_at("root_change_infinite", "new", d))["eventual_offset"]
        for d in MODIFIED_TYPES}
    old_offset = max(core["offset"], max(old_offsets.values()))
    new_offset = max(core["offset"], max(new_offsets.values()))
    require(old_offset == old_rows[m]["offset"], (m, old_offset))
    require(new_offset == new_rows[m]["offset"], (m, new_offset))
    old_modified_rank = max(base.fixed_type_rank(
        coefficient_at("root_change_infinite", "old", d), q, m, d)
        for d in MODIFIED_TYPES)
    new_modified_rank = max(base.fixed_type_rank(
        coefficient_at("root_change_infinite", "new", d), q, m, d)
        for d in MODIFIED_TYPES)
    old_direct_decomposition = max(core_rows[m]["direct_family_rank"], old_modified_rank)
    new_direct_decomposition = max(core_rows[m]["direct_family_rank"], new_modified_rank)
    require(old_direct_decomposition == old_rows[m]["direct_family_rank"],
            (m, "old direct decomposition"))
    require(new_direct_decomposition == new_rows[m]["direct_family_rank"],
            (m, "new direct decomposition"))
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
        "old_core_finite_decomposition": old_direct_decomposition,
        "new_core_finite_decomposition": new_direct_decomposition,
        "direct_rank_difference": direct_difference,
        "predicted_rank_difference": predicted_difference,
        "exact_offset_variation_verified": True,
    }


@lru_cache(maxsize=1)
def build_model_audit() -> dict:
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
    require(core["offset"] == -2 and core["tail_start"] == 7,
            (core["offset"], core["tail_start"]))
    require(full[("root_change_infinite", "old")]["offset"] == 3 and
            full[("root_change_infinite", "new")]["offset"] == 0,
            "representative offsets")
    replay_rows = [row for row in full_rows + core_rows_list if row["m"] in (4, 8, 24)]
    per_family = {}
    for model, variant in FULL_FAMILIES:
        rows = [row for row in full_rows if row["model"] == model and row["variant"] == variant]
        per_family[f"{model}:{variant}"] = {
            "rank_checks": len(rows),
            "attainer_predecessor_checks": len(rows),
            "tail_actual_dominance_checks": sum(row["tail_actual_dominance_checks"] for row in rows),
        }
    per_family["root_change_infinite:core"] = {
        "rank_checks": len(core_rows_list),
        "attainer_predecessor_checks": len(core_rows_list),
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


def run_verification() -> dict:
    audit = build_model_audit()
    return {
        "schema": "typeb.branch01.gaussian_infinite_offset.v1",
        "branch": BRANCH, "round": ROUND, "date": DATE,
        "status": "proved_and_locally_verified",
        "theorem_ids": ["B01-T099", "B01-T100"],
        "previous_round_commit": PREVIOUS_ROUND_COMMIT,
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "scope": {
            "any_nonempty_type_set": True,
            "finite_root_envelope_required": True,
            "arbitrary_finite_modification": True,
            "exact_eventual_offset": True,
            "uniform_offset_onset": False,
        },
        "statements": {
            "infinite_offset": "For any nonempty type set with sup A_d^(1/d) finite, the eventual first rank is 2m+S, where S=max s_d is attained on a finite prefix; B_d seals the entire tail by induction.",
            "finite_modification": "For every finite F and arbitrary positive replacements on F, both full-family eventual offsets are max{S_{-F},S_F}; their difference is the exact m-independent difference of those integers.",
        },
        "audit": audit,
        "theorem_status": {
            "gaussian_fixed_type_limit_offset_classified": True,
            "gaussian_critical_limit_sign_classified": True,
            "gaussian_finite_family_limit_offset_classified": True,
            "gaussian_finite_family_modification_offset_variation_proved": True,
            "gaussian_infinite_family_limit_offset_classified": True,
            "gaussian_infinite_family_finite_modification_offset_variation_proved": True,
            "second_independent_model_pointwise_first_rank_classified": False,
            "second_independent_model_variational_recoil_law_classified": True,
            "gaussian_all_m_pointwise_first_rank_classified": False,
            "gaussian_infinite_root_case_classified": False,
            "original_problem_solved": False,
        },
        "notes": [
            "The arbitrary-parameter tail proof uses induction after a certified finite start; finite brute force only audits named finite targets.",
            "The certificate computes S from the finite-prefix formula before testing tail conditions; it reads no saved target and invokes no solver.",
            "The uniform all-m onset and the infinite-root-envelope case remain unclassified.",
            "Rounds 022-027 remain without real parent commits; NO_GIT_METADATA: local commit not performed.",
        ],
    }


def make_witness(path: Path = DEFAULT_WITNESS) -> dict:
    witness = run_verification()
    witness.update({
        "produced_by": "src/typeb/transport/branch01_gaussian_infinite_offset.py",
        "previous_round_module_sha256": hashlib.sha256(Path(finite.__file__).read_bytes()).hexdigest(),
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
        print("infinite Gaussian audit passed: "
              f"{audit['exact_infinite_subfamily_rank_checks']} exact ranks, "
              f"{audit['tail_induction_certificates']} tail certificates, "
              f"{audit['tail_actual_dominance_checks']} tail dominance checks, "
              f"{audit['finite_modification_rank_pairs']} modification pairs, "
              f"{audit['rank_replays']} replay rows, 0 violations")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationError as error:
        print(f"verification failed: {error}", file=sys.stderr)
        raise SystemExit(1)
