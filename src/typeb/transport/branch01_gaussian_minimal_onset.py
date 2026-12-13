"""Branch 01 round 033: minimal family onset by the last finite defect.

The construction uses only the proved uniform prefix, fixed windows, and
fixed-type onsets.  Direct original-rank scans are isolated finite audits.
No saved target, witness-based fitting, or solver enters the construction.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_gaussian_active_window as active
from . import branch01_gaussian_pointwise_window as point
from . import branch01_gaussian_uniform_prefix as prefix

VerificationError = active.VerificationError
require = active.require
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-gaussian-minimal-onset.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "48e2a295d569a21a4521f0c97a7027af47fa4b2270b129fdd23c44eb33e59ca5"
FAMILY_SPECS = prefix.FAMILY_SPECS + (
    ("single_negative_transient", "old", (), Fraction(1, 2)),
)


def family_interface(model: str, variant: str, excluded: tuple[int, ...]):
    if model == "single_negative_transient":
        require(variant == "old" and excluded == (), (model, variant, excluded))
        return 2, lambda d: Fraction(9, 20), lambda d: d == 1
    return prefix.family_interface(model, variant, excluded)


def defect_row_from_prefix(certificate: dict, global_offset: int, m: int,
                           coefficient_at: active.CoefficientAt,
                           member: active.Member) -> dict:
    """Evaluate a defect only from the proof-derived fixed prefix."""
    require(type(m) is int and m >= 1, ("bad m", m))
    rank = prefix.uniform_prefix_rank_from_certificate(
        certificate, m, coefficient_at, member)
    line = 2 * m + global_offset
    return {"m": m, "prefix_rank": rank, "eventual_rank": line,
            "defect": rank - line, "line_admissible": line >= m}


def minimal_onset_certificate(q: int, beta: Fraction,
                              coefficient_at: active.CoefficientAt,
                              member: active.Member) -> dict:
    """Construct the exact least permanent onset by the last defective m."""
    fixed_prefix = prefix.uniform_prefix_certificate(
        q, beta, coefficient_at, member)
    windows = {d: point.window_data(q, d, coefficient_at(d))
               for d in fixed_prefix["prefix_types"]}
    offsets = {d: data["final_offset"] for d, data in windows.items()}
    onsets = {d: data["exact_onset"] for d, data in windows.items()}
    global_offset = max(offsets.values())
    admissible_start = max(1, -global_offset)
    sufficient = max([admissible_start] + list(onsets.values()))

    # This is the proof's sufficient ray, not an empirical stopping rule.
    for d, data in windows.items():
        require(sufficient >= onsets[d] >= d, (d, "fixed onset bound"))
        require(point.window_rank(q, d, coefficient_at(d), sufficient)
                == 2 * sufficient + offsets[d], (d, "sufficient fixed line"))
    sufficient_row = defect_row_from_prefix(
        fixed_prefix, global_offset, sufficient, coefficient_at, member)
    require(sufficient_row["defect"] == 0, "sufficient family line")

    defects = [defect_row_from_prefix(fixed_prefix, global_offset, m,
                                      coefficient_at, member)
               for m in range(admissible_start, sufficient)]
    defective = [row["m"] for row in defects if row["defect"] != 0]
    minimal = max([admissible_start] + [m + 1 for m in defective])
    require(admissible_start <= minimal <= sufficient,
            (admissible_start, minimal, sufficient))
    if defective:
        require(defective[-1] == minimal - 1, "last-defect minimality")
    else:
        require(minimal == admissible_start, "empty-defect minimality")
    return {
        "q": q, "beta": str(beta), "uniform_prefix": fixed_prefix,
        "prefix_final_offsets": {str(d): offsets[d] for d in sorted(offsets)},
        "prefix_exact_onsets": {str(d): onsets[d] for d in sorted(onsets)},
        "global_offset": global_offset,
        "admissible_onset_lower_bound": admissible_start,
        "finite_sufficient_onset": sufficient,
        "initial_defects": defects,
        "initial_defective_points": defective,
        "last_defective_point": defective[-1] if defective else None,
        "minimal_onset": minimal,
        "minimal_within_admissible_ray": True,
        "independent_of_envelope_choice": True,
    }


def minimal_onset_rank(certificate: dict, m: int,
                       coefficient_at: active.CoefficientAt,
                       member: active.Member) -> int:
    """Use the permanent line after the exact onset and the prefix before it."""
    row = defect_row_from_prefix(certificate["uniform_prefix"],
                                 certificate["global_offset"], m,
                                 coefficient_at, member)
    if m >= certificate["minimal_onset"]:
        require(row["defect"] == 0, (m, "postonset defect"))
        return row["eventual_rank"]
    return row["prefix_rank"]


def direct_minimal_onset_audit_rank(q: int, m: int,
                                    coefficient_at: active.CoefficientAt,
                                    member: active.Member) -> int:
    """Finite target audit only: scan the full active family's original ranks."""
    full = active.active_coefficients(m, coefficient_at, member)
    return active.direct_active_family_audit_rank(q, m, full)


def spec_id(model: str, variant: str, excluded: tuple[int, ...]) -> str:
    return prefix.spec_id(model, variant, excluded)


def build_model_audit() -> dict:
    certificates = {}
    rows = []
    rank_checks = admissible_defect_checks = postonset_checks = 0
    positive_defects = negative_defects = zero_defects = 0
    inadmissible_line_checks = minimality_checks = sufficient_ray_checks = 0
    improved_sufficient_bounds = 0
    for model, variant, excluded, beta in FAMILY_SPECS:
        name = spec_id(model, variant, excluded)
        q, coefficient_at, member = family_interface(model, variant, excluded)
        certificate = minimal_onset_certificate(q, beta, coefficient_at, member)
        certificates[name] = certificate
        m0 = certificate["admissible_onset_lower_bound"]
        sufficient = certificate["finite_sufficient_onset"]
        minimal = certificate["minimal_onset"]
        defective = set(certificate["initial_defective_points"])
        sufficient_ray_checks += len(certificate["uniform_prefix"]["prefix_types"])
        improved_sufficient_bounds += int(sufficient > minimal)
        for m in range(1, max(6, sufficient + 3) + 1):
            direct = direct_minimal_onset_audit_rank(q, m, coefficient_at, member)
            row = defect_row_from_prefix(certificate["uniform_prefix"],
                                         certificate["global_offset"], m,
                                         coefficient_at, member)
            constructed = minimal_onset_rank(certificate, m, coefficient_at, member)
            require(direct == row["prefix_rank"] == constructed,
                    ("minimal-onset rank", name, m, direct, row, constructed))
            line = row["eventual_rank"]
            if m < m0:
                require(not row["line_admissible"] and line < m,
                        ("inadmissible predecessor", name, m))
                inadmissible_line_checks += 1
            elif m < sufficient:
                require((direct != line) == (m in defective),
                        ("initial defect membership", name, m, direct, line))
                admissible_defect_checks += 1
                defect = row["defect"]
                positive_defects += int(defect > 0)
                negative_defects += int(defect < 0)
                zero_defects += int(defect == 0)
            if m >= minimal:
                require(direct == line, ("permanent line", name, m))
                postonset_checks += 1
            if minimal > m0 and m == minimal - 1:
                require(direct != line, ("last defect", name, m))
                minimality_checks += 1
            rank_checks += 1
            rows.append({"model": name, "q": q, "m": m,
                         "direct_rank": direct,
                         "prefix_rank": row["prefix_rank"],
                         "constructed_rank": constructed,
                         "eventual_rank": line,
                         "defect": row["defect"],
                         "line_admissible": row["line_admissible"],
                         "listed_initial_defect": m in defective})
        if minimal == m0:
            require(m0 == 1 or 2 * (m0 - 1) + certificate["global_offset"] < m0,
                    ("admissible lower bound", name))
            minimality_checks += 1

    expected = {
        "unit_infinite:old": (-1, 1, 2, 1, None),
        "root_change_infinite:old": (3, 1, 4, 1, None),
        "root_change_infinite:new": (0, 1, 4, 2, 1),
        "early_counterexample:old": (1, 1, 2, 2, 1),
        "single_negative_transient:old": (-2, 2, 4, 4, 3),
    }
    for name, values in expected.items():
        certificate = certificates[name]
        actual = (certificate["global_offset"],
                  certificate["admissible_onset_lower_bound"],
                  certificate["finite_sufficient_onset"],
                  certificate["minimal_onset"],
                  certificate["last_defective_point"])
        require(actual == values, (name, actual, values))

    tight = minimal_onset_certificate(2, Fraction(1), lambda d: Fraction(1),
                                      lambda d: True)
    loose = minimal_onset_certificate(2, Fraction(4), lambda d: Fraction(1),
                                      lambda d: True)
    require(tight["minimal_onset"] == loose["minimal_onset"] == 1,
            "envelope-independent onset")
    require((tight["finite_sufficient_onset"], loose["finite_sufficient_onset"])
            == (2, 3), "nonoptimal envelope bounds")
    for m in range(1, 7):
        require(minimal_onset_rank(tight, m, lambda d: Fraction(1), lambda d: True)
                == minimal_onset_rank(loose, m, lambda d: Fraction(1), lambda d: True),
                ("envelope-independent rank", m))

    replay_m = {1, 2, 3, 4, 6}
    replay_rows = [row for row in rows if row["m"] in replay_m and
                   (row["m"] in {1, 6} or row["defect"] != 0 or
                    row["m"] == certificates[row["model"]]["minimal_onset"])]
    return {
        "family_rank_checks": rank_checks,
        "admissible_initial_defect_checks": admissible_defect_checks,
        "positive_initial_defects": positive_defects,
        "negative_initial_defects": negative_defects,
        "zero_initial_defects": zero_defects,
        "inadmissible_line_checks": inadmissible_line_checks,
        "postonset_line_checks": postonset_checks,
        "minimal_onset_minimality_checks": minimality_checks,
        "sufficient_ray_fixed_type_checks": sufficient_ray_checks,
        "sufficient_bounds_strictly_improved": improved_sufficient_bounds,
        "envelope_independence_rank_checks": 6,
        "minimal_onset_certificates": certificates,
        "minimal_onset_replays": replay_rows,
        "envelope_independence_replay": {
            "tight": {"beta": tight["beta"],
                      "prefix_types": tight["uniform_prefix"]["prefix_types"],
                      "sufficient": tight["finite_sufficient_onset"],
                      "minimal": tight["minimal_onset"]},
            "loose": {"beta": loose["beta"],
                      "prefix_types": loose["uniform_prefix"]["prefix_types"],
                      "sufficient": loose["finite_sufficient_onset"],
                      "minimal": loose["minimal_onset"]},
        },
        "scope": {
            "finite_geometric_envelope_required": True,
            "arbitrary_nonempty_type_set": True,
            "all_positive_integer_m_defects": True,
            "minimal_permanent_onset_classified": True,
            "minimal_prefix_claimed": False,
            "infinite_root_case_included": False,
        },
        "violations": 0,
    }


def audit_payload() -> dict:
    return {"schema": "typeb.branch01.gaussian.minimal-onset.audit.v1",
            "round": 33, "result": build_model_audit()}


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.gaussian.minimal-onset.witness.v1",
        "round": 33, "claim_id": "B01-T107",
        "claim": "Under a finite geometric root envelope, the exact least admissible permanent onset of the arbitrary family's eventual rank line is the last finite prefix defect plus one.",
        "main_module": "src/typeb/transport/branch01_gaussian_minimal_onset.py",
        "independent_verifier": "测试/只读分支01第033轮高斯最小起点验证.py",
        "theorem": "文档/分支01/定理/高斯有限根族最小起点与最后缺陷.md",
        "previous_round_witness": "见证/运输/branch01-gaussian-uniform-prefix.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Uses only the uniform prefix, fixed windows, fixed onsets, and the proved finite defect interval; full original-rank scans are audit-only; no saved target or solver fitting.",
        "result": result,
    }


def canonical_sha256(value: object) -> str:
    raw = json.dumps(value, ensure_ascii=False, sort_keys=True,
                     separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def path_label(path: Path) -> str:
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.gaussian.minimal-onset.witness.v1",
            "schema")
    require(payload["claim_id"] == "B01-T107" and payload["round"] == 33,
            "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_model_audit(), "witness replay")
    return {"status": "verified", "round": 33, "claim_id": "B01-T107",
            "witness": path_label(path),
            "result_sha256": canonical_sha256(payload["result"]),
            "counts": {key: value for key, value in payload["result"].items()
                       if key.endswith("checks") or key.endswith("defects")}}


def write_unique_witness(path: Path = WITNESS) -> dict:
    require(not path.exists(), ("unique witness already exists", str(path)))
    payload = witness_payload(build_model_audit())
    raw = (json.dumps(payload, ensure_ascii=False, indent=2,
                      sort_keys=True) + "\n").encode()
    with path.open("xb") as stream:
        stream.write(raw)
    return {"status": "written", "witness": path_label(path),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "result_sha256": canonical_sha256(payload["result"])}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    require(args.verify + args.audit_json + args.write_witness == 1,
            "choose exactly one operation")
    if args.audit_json:
        print(json.dumps(audit_payload(), ensure_ascii=False,
                         indent=2, sort_keys=True))
    elif args.write_witness:
        print(json.dumps(write_unique_witness(args.witness),
                         ensure_ascii=False, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness),
                         ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
