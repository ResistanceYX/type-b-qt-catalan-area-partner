"""Branch 01 round 030: exact pointwise Gaussian offset windows.

The constructive rank functions use only the proved fixed windows and their
four passage modes.  Direct rank scans occur only in explicitly named audit
functions.  The unique witness is never read by the construction.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_gaussian_limit_offset as limit
from . import branch01_gaussian_offset_onset as onset
from . import branch01_gaussian_second_model as base
from .branch01_gaussian_infinite_offset import VerificationError, require

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-gaussian-pointwise-window.json"
FIXED_MODELS = {
    "positive_transient": (2, 1, Fraction(3)),
    "positive_critical": (2, 1, Fraction(2)),
    "zero_critical": (2, 1, Fraction(1)),
    "negative_transient": (2, 1, Fraction(9, 20)),
    "negative_critical": (2, 1, Fraction(1, 4)),
    "higher_dimensional_transient": (2, 2, Fraction(17)),
}
FAMILY_MODELS = (
    ("negative_critical", "old"),
    ("zero_critical", "old"),
    ("positive_critical", "old"),
    ("noncritical_finite", "old"),
    ("mixed_modification", "old"),
    ("mixed_modification", "new"),
)
FAMILY_M_VALUES = tuple(range(1, 9)) + (12,)


def offset_mode_data(q: int, d: int, a: Fraction, u: int) -> dict:
    """Classify one proved offset; thresholds come only from monotonicity."""
    require(isinstance(q, int) and q >= 2 and isinstance(d, int) and d >= 1
            and isinstance(a, Fraction) and a > 0 and isinstance(u, int),
            "bad offset-mode parameters")
    start = max(d, -u)
    height = u + d
    limit_value = base.q_power(q, d * height)
    if height > 0 and limit_value >= a:
        return {"offset": u, "mode": "always", "start": start,
                "threshold": start, "height": height,
                "limit": str(limit_value)}
    if height > 0:
        require(base.gaussian_ratio(q, start, d, 2 * start + u) > limit_value,
                "positive monotonicity violated")
        if base.gaussian_ratio(q, start, d, 2 * start + u) < a:
            return {"offset": u, "mode": "never", "start": start,
                    "threshold": start - 1, "height": height,
                    "limit": str(limit_value)}
        last = start
        while base.gaussian_ratio(q, last + 1, d, 2 * (last + 1) + u) >= a:
            last += 1
        require(base.gaussian_ratio(q, last, d, 2 * last + u) >= a
                and base.gaussian_ratio(q, last + 1, d,
                                        2 * (last + 1) + u) < a,
                "initial interval not certified")
        return {"offset": u, "mode": "initial", "start": start,
                "threshold": last, "height": height,
                "limit": str(limit_value)}
    if height == 0:
        mode = "always" if a <= 1 else "never"
        return {"offset": u, "mode": mode, "start": start,
                "threshold": start if mode == "always" else start - 1,
                "height": height, "limit": str(limit_value)}
    if limit_value <= a:
        return {"offset": u, "mode": "never", "start": start,
                "threshold": start - 1, "height": height,
                "limit": str(limit_value)}
    first = start
    while base.gaussian_ratio(q, first, d, 2 * first + u) < a:
        require(base.gaussian_ratio(q, first, d, 2 * first + u) < limit_value,
                "negative monotonicity violated")
        first += 1
    require(base.gaussian_ratio(q, first, d, 2 * first + u) >= a,
            "final ray not certified")
    return {"offset": u, "mode": "final", "start": start,
            "threshold": first, "height": height, "limit": str(limit_value)}


def mode_passes(mode: dict, m: int) -> bool:
    if m < mode["start"]:
        return False
    if mode["mode"] == "always":
        return True
    if mode["mode"] == "never":
        return False
    if mode["mode"] == "initial":
        return m <= mode["threshold"]
    if mode["mode"] == "final":
        return m >= mode["threshold"]
    raise VerificationError(("unknown mode", mode["mode"]))


def window_data(q: int, d: int, a: Fraction) -> dict:
    """Return the m-independent finite window and all passage modes."""
    require(isinstance(q, int) and q >= 2 and isinstance(d, int) and d >= 1
            and isinstance(a, Fraction) and a > 0, "bad window parameters")
    final = onset.fixed_onset_data(q, d, a)
    exponent = base.ceil_log_q(a, q)
    height_zero = max(1, base.ceil_fraction(Fraction(exponent, d)))
    upper = height_zero - d
    lower = min(final["eventual_offset"], 1 - d)
    require(q ** (d * height_zero) >= a and lower <= upper,
            "window endpoints do not close")
    modes = [offset_mode_data(q, d, a, u)
             for u in range(lower, upper + 1)]
    require(modes[-1]["offset"] == upper and modes[-1]["mode"] == "always",
            "universal upper offset failed")
    return {"q": q, "d": d, "coefficient": str(a), "lower": lower,
            "upper": upper, "height_zero": height_zero,
            "final_offset": final["eventual_offset"],
            "final_height": final["eventual_offset"] + d,
            "admissible_start": final["admissible_start"],
            "exact_onset": final["exact_onset"], "modes": modes}


def window_rank(q: int, d: int, a: Fraction, m: int) -> int:
    """Compute fixed-type rank from the proved window, never by rank scan."""
    require(isinstance(m, int) and m >= d, "inactive fixed type")
    data = window_data(q, d, a)
    offsets = [mode["offset"] for mode in data["modes"] if mode_passes(mode, m)]
    require(bool(offsets), ("empty proved window", q, d, a, m))
    return 2 * m + min(offsets)


def direct_fixed_type_audit_rank(q: int, d: int, a: Fraction, m: int) -> int:
    """Finite target audit only: independently scan increasing rank."""
    return base.fixed_type_rank(a, q, m, d)


def finite_family_window_rank(coefficients: dict[int, Fraction], q: int,
                              m: int) -> int:
    """Apply the fixed windows to any nonempty finite family."""
    active = sorted(d for d in coefficients if 1 <= d <= m)
    if not active:
        return m
    return max(window_rank(q, d, coefficients[d], m) for d in active)


def direct_finite_family_audit_rank(coefficients: dict[int, Fraction],
                                    q: int, m: int) -> int:
    """Finite target audit only: the established direct family scan."""
    active = {d: a for d, a in coefficients.items() if 1 <= d <= m}
    return base.subset_family_rank(active, q, m)


def build_model_audit() -> dict:
    """Replay all finite targets; every general conclusion remains proved."""
    certificates = {name: window_data(q, d, a)
                    for name, (q, d, a) in FIXED_MODELS.items()}
    fixed_rows = []
    fixed_rank_checks = 0
    membership_checks = 0
    preonset_checks = 0
    preonset_sign_checks = 0
    postonset_checks = 0
    for name, (q, d, a) in FIXED_MODELS.items():
        data = certificates[name]
        onset = data["exact_onset"]
        final_offset = data["final_offset"]
        for m in range(d, onset + 5):
            direct = direct_fixed_type_audit_rank(q, d, a, m)
            proved = window_rank(q, d, a, m)
            require(direct == proved, ("pointwise fixed rank", name, m,
                                       direct, proved))
            fixed_rank_checks += 1
            passing = []
            for mode in data["modes"]:
                u = mode["offset"]
                expected = mode_passes(mode, m)
                actual = (m >= mode["start"] and base.gaussian_ratio(
                    q, m, d, 2 * m + u) >= a)
                require(expected == actual,
                        ("window membership", name, m, u, expected, actual))
                membership_checks += 1
                if expected:
                    passing.append(u)
            require(bool(passing) and 2 * m + min(passing) == proved,
                    ("window minimum", name, m))
            if m < onset:
                preonset_checks += 1
                if m >= data["admissible_start"]:
                    difference = direct - (2 * m + final_offset)
                    require((data["final_height"] > 0 and difference < 0)
                            or (data["final_height"] < 0 and difference > 0),
                            ("preonset one-sided sign", name, m, difference))
                    preonset_sign_checks += 1
            else:
                require(direct == 2 * m + final_offset,
                        ("postonset line", name, m))
                postonset_checks += 1
            fixed_rows.append({
                "model": name, "q": q, "d": d, "coefficient": str(a),
                "m": m, "direct_rank": direct, "window_rank": proved,
                "passing_offsets": passing, "final_offset": final_offset,
                "exact_onset": onset,
            })

    family_rows = []
    family_rank_checks = 0
    family_fixed_type_checks = 0
    empty_active_checks = 0
    for model, variant in FAMILY_MODELS:
        q, coefficients = limit.model_coefficients(model)
        if variant == "new":
            coefficients = limit.modified_coefficients()
        for m in FAMILY_M_VALUES:
            direct = direct_finite_family_audit_rank(coefficients, q, m)
            proved = finite_family_window_rank(coefficients, q, m)
            require(direct == proved, ("finite-family pointwise rank", model,
                                       variant, m, direct, proved))
            active = sorted(d for d in coefficients if d <= m)
            fixed_ranks = {str(d): window_rank(q, d, coefficients[d], m)
                           for d in active}
            if active:
                require(proved == max(fixed_ranks.values()),
                        ("finite maximum", model, variant, m))
            else:
                require(proved == m, ("empty-active convention", model, m))
                empty_active_checks += 1
            family_rank_checks += 1
            family_fixed_type_checks += len(active)
            family_rows.append({
                "model": model, "variant": variant, "q": q, "m": m,
                "active_types": active, "direct_rank": direct,
                "window_rank": proved, "fixed_type_ranks": fixed_ranks,
            })

    old_rows = {row["m"]: row for row in family_rows
                if row["model"] == "mixed_modification"
                and row["variant"] == "old"}
    new_rows = {row["m"]: row for row in family_rows
                if row["model"] == "mixed_modification"
                and row["variant"] == "new"}
    modification_rows = []
    for m in FAMILY_M_VALUES:
        old, new = old_rows[m], new_rows[m]
        require(new["direct_rank"] - old["direct_rank"]
                == new["window_rank"] - old["window_rank"],
                ("finite modification pointwise difference", m))
        modification_rows.append({
            "m": m, "old_direct_rank": old["direct_rank"],
            "new_direct_rank": new["direct_rank"],
            "direct_difference": new["direct_rank"] - old["direct_rank"],
            "window_difference": new["window_rank"] - old["window_rank"],
        })

    fixed_replays = []
    for row in fixed_rows:
        if row["m"] in {row["d"], row["exact_onset"] - 1,
                        row["exact_onset"]}:
            fixed_replays.append(row)
    family_replays = [row for row in family_rows if row["m"] in {1, 4, 8}]
    mode_counts = {kind: sum(mode["mode"] == kind
                             for data in certificates.values()
                             for mode in data["modes"])
                   for kind in ("always", "never", "initial", "final")}
    return {
        "fixed_type_rank_checks": fixed_rank_checks,
        "window_membership_checks": membership_checks,
        "fixed_preonset_exact_rank_checks": preonset_checks,
        "fixed_preonset_one_sided_sign_checks": preonset_sign_checks,
        "fixed_postonset_rank_checks": postonset_checks,
        "fixed_window_offset_count": sum(mode_counts.values()),
        "fixed_window_mode_counts": mode_counts,
        "finite_family_rank_checks": family_rank_checks,
        "finite_family_fixed_type_checks": family_fixed_type_checks,
        "finite_family_empty_active_checks": empty_active_checks,
        "finite_modification_pointwise_pairs": len(modification_rows),
        "fixed_window_certificates": certificates,
        "fixed_replays": fixed_replays,
        "finite_family_replays": family_replays,
        "finite_modification_replays": modification_rows,
        "violations": 0,
    }


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_hashes() -> dict[str, str]:
    names = (
        "branch01_gaussian_second_model",
        "branch01_gaussian_limit_offset",
        "branch01_gaussian_offset_onset",
        "branch01_gaussian_pointwise_window",
    )
    return {name: sha256_file(ROOT / "src/typeb/transport" / (name + ".py"))
            for name in names}


def build_witness() -> dict:
    return {
        "schema_version": 1,
        "project": "TypeB-independent-branch-01",
        "round": 30,
        "theorem_ids": ["B01-T103", "B01-T104"],
        "creation_rule": "build from arbitrary-parameter formulas; create the unique witness only after ordinary/optimized primary and independent audits agree",
        "target_audit_rule": "direct rank scans are finite target audits only and never generate constructive candidates",
        "main_module": "src/typeb/transport/branch01_gaussian_pointwise_window.py",
        "independent_verifier": "测试/只读分支01第030轮高斯逐点窗口验证.py",
        "source_sha256": source_hashes(),
        "model_audit": build_model_audit(),
        "theorem_status": {
            "gaussian_fixed_type_pointwise_window_classified": True,
            "gaussian_preonset_pointwise_rank_classified": True,
            "gaussian_finite_family_pointwise_rank_classified": True,
            "gaussian_infinite_family_pointwise_first_rank_classified": False,
            "second_independent_model_pointwise_first_rank_classified": False,
            "gaussian_minimal_family_onset_classified": False,
            "gaussian_arbitrary_infinite_coefficient_sequence_classified": False,
            "gaussian_infinite_root_envelope_classified": False,
            "original_problem_solved": False,
        },
        "scope": {
            "fixed_type_all_m_exact_rank": True,
            "finite_family_all_m_exact_rank": True,
            "arbitrary_finite_family_modification_all_m": True,
            "infinite_family_pointwise_and_minimal_onset": False,
        },
        "metadata": {
            "cloud_operations": "none",
            "third_party_full_text": "none",
            "root_readme_updated": False,
            "old_witness_overwritten": False,
            "git_history_modified": False,
            "git_note": "Rounds 022-029 have no readable local commits; round 030 has no readable direct parent. No repository or HEAD will be fabricated.",
        },
        "notes": [
            "The window endpoints and passage modes are proved for arbitrary q>1, d and positive A; integer-q formalization is an exact computational instance.",
            "The fixed finite window classifies all preonset ranks but is not advertised as one elementary closed form.",
            "Every nonempty finite family has an all-m rank formula; this does not classify pointwise ranks or minimal onsets of infinite families.",
            "No cloud operation, third-party full text, credential, root README edit, forced git operation or whole-repository test is part of this round.",
        ],
    }


def canonical_json(value: object) -> str:
    return json.dumps(value, ensure_ascii=False, indent=2,
                      sort_keys=True) + "\n"


def make_witness(path: Path = WITNESS) -> None:
    require(not path.exists(), "refusing to overwrite a witness")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(canonical_json(build_witness()), encoding="utf-8")


def run_verification(path: Path = WITNESS) -> dict:
    witness = json.loads(path.read_text(encoding="utf-8"))
    require(witness["round"] == 30 and witness["theorem_ids"]
            == ["B01-T103", "B01-T104"], "wrong round-030 identity")
    require(witness["source_sha256"] == source_hashes(),
            "source hash mismatch")
    require(witness["model_audit"] == build_model_audit(),
            "independent/model audit mismatch")
    status = witness["theorem_status"]
    for key in ("gaussian_fixed_type_pointwise_window_classified",
                "gaussian_preonset_pointwise_rank_classified",
                "gaussian_finite_family_pointwise_rank_classified"):
        require(status[key] is True, key)
    for key in ("gaussian_infinite_family_pointwise_first_rank_classified",
                "second_independent_model_pointwise_first_rank_classified",
                "gaussian_minimal_family_onset_classified",
                "gaussian_arbitrary_infinite_coefficient_sequence_classified",
                "gaussian_infinite_root_envelope_classified",
                "original_problem_solved"):
        require(status[key] is False, key)
    require(canonical_json(witness) == path.read_text(encoding="utf-8"),
            "witness is not canonical")
    return witness


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--make-witness", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    if args.make_witness:
        make_witness(args.witness)
        print("wrote", args.witness)
        return
    if args.verify:
        witness = run_verification(args.witness)
        audit = witness["model_audit"]
    else:
        audit = build_model_audit()
    print("Gaussian pointwise window audit passed:",
          f"{audit['fixed_type_rank_checks']} fixed-type ranks,",
          f"{audit['window_membership_checks']} window memberships,",
          f"{audit['finite_family_rank_checks']} finite-family ranks,",
          f"{audit['finite_modification_pointwise_pairs']} modification pairs,",
          f"{audit['violations']} violations")


if __name__ == "__main__":
    main()
