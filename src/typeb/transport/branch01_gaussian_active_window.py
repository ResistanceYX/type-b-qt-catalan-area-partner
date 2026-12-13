"""Branch 01 round 031: arbitrary-family active finite window ranks.

The construction uses only membership, active coefficients, and the proved
round-030 fixed windows.  Direct rank scans are isolated in audit functions.
No witness or saved target is read by a construction, and no solver is used.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from typing import Callable

from . import branch01_gaussian_infinite_offset as infinite
from . import branch01_gaussian_pointwise_window as point
from . import branch01_gaussian_second_model as base

VerificationError = infinite.VerificationError
require = infinite.require
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-gaussian-active-window.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "494150db07d5c8765df448dfe9653fd3886fe772371968f3c25fc70dea6911c2"
CoefficientAt = Callable[[int], Fraction]
Member = Callable[[int], bool]

EXISTING_FAMILIES = (
    ("unit_infinite", "old", ()),
    ("negative_critical_infinite", "old", ()),
    ("noncritical_geometric", "old", ()),
    ("root_change_infinite", "old", ()),
    ("root_change_infinite", "new", ()),
    ("root_change_infinite", "old", (1, 2, 4)),
)
CUSTOM_FAMILIES = ("unbounded_root", "odd_unbounded_root",
                   "high_type_unbounded_root")
EXISTING_M_VALUES = (1, 2, 3, 4, 5, 6, 8)
CUSTOM_M_VALUES = (1, 2, 3, 4, 5, 6)


def active_coefficients(m: int, coefficient_at: CoefficientAt,
                        member: Member | None = None) -> dict[int, Fraction]:
    """Materialize the finite active set D cap [1,m], never an infinite tail."""
    require(type(m) is int and m >= 1, ("bad m", m))
    if member is None:
        member = lambda d: True
    active: dict[int, Fraction] = {}
    for d in range(1, m + 1):
        if member(d):
            a = coefficient_at(d)
            require(isinstance(a, Fraction) and a > 0, ("bad coefficient", d, a))
            active[d] = a
    return active


def active_window_rank_from_active(q: int, m: int,
                                   active: dict[int, Fraction]) -> int:
    """Evaluate the proved maximum over an already materialized active set."""
    require(type(q) is int and q >= 2 and type(m) is int and m >= 1,
            (q, m, "bad parameters"))
    require(all(type(d) is int and 1 <= d <= m and isinstance(a, Fraction)
                and a > 0 for d, a in active.items()),
            (q, m, "non-active or invalid coefficient"))
    if not active:
        return m
    return max(point.window_rank(q, d, active[d], m) for d in sorted(active))


def active_window_rank(q: int, m: int, coefficient_at: CoefficientAt,
                       member: Member | None = None) -> int:
    """Construct the exact rank for any family represented by two callables."""
    active = active_coefficients(m, coefficient_at, member)
    return active_window_rank_from_active(q, m, active)


def direct_active_family_audit_rank(q: int, m: int,
                                    active: dict[int, Fraction]) -> int:
    """Finite target audit only: scan the original common-passage ranks."""
    return base.subset_family_rank(active, q, m)


def family_interface(model: str, variant: str = "old",
                     excluded: tuple[int, ...] = ()) -> tuple[
                         int, CoefficientAt, Member, str]:
    """Return problem data, not a rank formula or saved target."""
    if model in CUSTOM_FAMILIES:
        require(variant == "old" and excluded == (), (model, variant, excluded))

        def coefficient(d: int) -> Fraction:
            return Fraction(2 ** (d * d))

        if model == "odd_unbounded_root":
            member = lambda d: d % 2 == 1
        elif model == "high_type_unbounded_root":
            member = lambda d: d >= 5
        else:
            member = lambda d: True
        return 2, coefficient, member, "unbounded"

    require((model, variant, excluded) in EXISTING_FAMILIES,
            (model, variant, excluded, "unknown family"))
    q, _ = infinite.model_parameters(model, variant)
    excluded_set = set(excluded)
    return (q, lambda d: infinite.coefficient_at(model, variant, d),
            lambda d: d not in excluded_set, "finite")


def canonical_json(value: object) -> str:
    return json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def build_model_audit() -> dict:
    """Finite audits of the arbitrary-parameter active-window theorem."""
    specifications = [(*item, EXISTING_M_VALUES) for item in EXISTING_FAMILIES]
    specifications += [(name, "old", (), CUSTOM_M_VALUES)
                       for name in CUSTOM_FAMILIES]
    rows = []
    rank_checks = fixed_type_checks = membership_queries = 0
    empty_active_checks = infinite_root_checks = delayed_active_checks = 0
    for model, variant, excluded, m_values in specifications:
        q, coefficient_at, member, root_envelope = family_interface(
            model, variant, excluded)
        for m in m_values:
            active = active_coefficients(m, coefficient_at, member)
            constructed = active_window_rank_from_active(q, m, active)
            direct = direct_active_family_audit_rank(q, m, active)
            require(constructed == direct,
                    ("active family rank", model, variant, excluded, m,
                     constructed, direct))
            fixed_ranks = {}
            fixed_offsets = {}
            for d in sorted(active):
                fixed = point.window_rank(q, d, active[d], m)
                fixed_direct = point.direct_fixed_type_audit_rank(
                    q, d, active[d], m)
                require(fixed == fixed_direct,
                        ("active fixed rank", model, m, d, fixed, fixed_direct))
                fixed_ranks[str(d)] = fixed
                fixed_offsets[str(d)] = fixed - 2 * m
                fixed_type_checks += 1
            if active:
                require(constructed == max(fixed_ranks.values()),
                        ("active maximum", model, m))
                attainers = [d for d in sorted(active)
                             if fixed_ranks[str(d)] == constructed]
            else:
                require(constructed == m, ("empty active", model, m))
                attainers = []
                empty_active_checks += 1
            rank_checks += 1
            membership_queries += m
            infinite_root_checks += int(root_envelope == "unbounded")
            delayed_active_checks += int(bool(active) and min(active) >= 3)
            rows.append({
                "model": model, "variant": variant,
                "excluded_types": list(excluded), "root_envelope": root_envelope,
                "q": q, "m": m, "active_types": sorted(active),
                "active_coefficients": {str(d): str(active[d])
                                        for d in sorted(active)},
                "fixed_type_ranks": fixed_ranks,
                "fixed_type_offsets": fixed_offsets,
                "maximum_attainers": attainers,
                "direct_rank": direct, "active_window_rank": constructed,
            })

    old_rows = {row["m"]: row for row in rows
                if row["model"] == "unit_infinite"}
    new_rows = {row["m"]: row for row in rows
                if row["model"] == "unbounded_root"}
    modification_rows = []
    for m in CUSTOM_M_VALUES:
        old, new = old_rows[m], new_rows[m]
        require(old["active_types"] == new["active_types"],
                ("modification domain", m))
        direct_difference = new["direct_rank"] - old["direct_rank"]
        window_difference = (new["active_window_rank"]
                             - old["active_window_rank"])
        require(direct_difference == window_difference,
                ("infinite replacement", m))
        modification_rows.append({
            "m": m, "changed_coefficient_count": m,
            "old_rank": old["active_window_rank"],
            "new_rank": new["active_window_rank"],
            "rank_difference": window_difference,
        })

    replay_rows = [row for row in rows
                   if row["m"] in (1, 3, 5)
                   or row["model"] == "noncritical_geometric"
                   and row["m"] in (2, 8)]
    return {
        "arbitrary_family_rank_checks": rank_checks,
        "active_fixed_type_rank_checks": fixed_type_checks,
        "finite_membership_queries": membership_queries,
        "empty_active_checks": empty_active_checks,
        "infinite_root_rank_checks": infinite_root_checks,
        "delayed_active_checks": delayed_active_checks,
        "infinite_coefficient_replacement_pairs": len(modification_rows),
        "active_family_replays": replay_rows,
        "infinite_coefficient_replacement_replays": modification_rows,
        "representation_status": {
            "growing_active_window_exact": True,
            "uniform_finite_representation_classified": False,
            "minimal_family_onset_classified": False,
            "finite_root_envelope_required": False,
        },
        "violations": 0,
    }


def source_hashes() -> dict[str, str]:
    names = ("branch01_gaussian_second_model",
             "branch01_gaussian_limit_offset",
             "branch01_gaussian_infinite_offset",
             "branch01_gaussian_offset_onset",
             "branch01_gaussian_pointwise_window",
             "branch01_gaussian_active_window")
    return {name: hashlib.sha256(
        (ROOT / "src/typeb/transport" / (name + ".py")).read_bytes()).hexdigest()
            for name in names}


def theorem_status() -> dict[str, bool]:
    return {
        "gaussian_fixed_type_pointwise_window_classified": True,
        "gaussian_finite_family_pointwise_rank_classified": True,
        "gaussian_infinite_family_pointwise_first_rank_classified": True,
        "second_independent_model_pointwise_first_rank_classified": True,
        "gaussian_arbitrary_family_active_window_rank_classified": True,
        "gaussian_arbitrary_family_uniform_finite_representation_classified": False,
        "gaussian_minimal_family_onset_classified": False,
        "gaussian_infinite_root_envelope_classified": False,
        "gaussian_arbitrary_infinite_coefficient_sequence_classified": False,
        "original_problem_solved": False,
    }


def build_witness() -> dict:
    return {
        "branch": "01", "round": 31, "date": "2026-12-13",
        "theorem_ids": ["B01-T105"],
        "previous_round_commit": None,
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "source_sha256": source_hashes(),
        "scope": {
            "arbitrary_nonempty_type_set": True,
            "arbitrary_positive_coefficients": True,
            "all_positive_integer_m": True,
            "finite_root_envelope_required": False,
            "mathematical_q": "real q > 1",
            "executable_q": "integer q >= 2 with rational coefficients",
            "finite_audits_replace_general_proof": False,
        },
        "theorem_status": theorem_status(),
        "model_audit": build_model_audit(),
        "violations": 0,
    }


def make_witness(path: Path = WITNESS) -> None:
    require(not path.exists(), ("refuse to overwrite witness", str(path)))
    text = canonical_json(build_witness())
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def run_verification(path: Path = WITNESS) -> dict:
    text = path.read_text(encoding="utf-8")
    witness = json.loads(text)
    require(witness["round"] == 31 and witness["theorem_ids"] == ["B01-T105"],
            "round-031 identity")
    require(witness["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(witness["source_sha256"] == source_hashes(), "source hashes")
    require(witness["model_audit"] == build_model_audit(), "main audit")
    require(witness["theorem_status"] == theorem_status(), "theorem status")
    require(canonical_json(witness) == text, "canonical witness")
    return witness


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    if args.json:
        print(canonical_json(build_model_audit()), end="")
        return
    audit = run_verification(args.witness)["model_audit"] if args.verify else build_model_audit()
    print("Gaussian arbitrary-family active-window audit passed:",
          f"{audit['arbitrary_family_rank_checks']} family ranks,",
          f"{audit['active_fixed_type_rank_checks']} active fixed ranks,",
          f"{audit['infinite_root_rank_checks']} infinite-root ranks,",
          f"{audit['infinite_coefficient_replacement_pairs']} replacement pairs,",
          f"{audit['violations']} violations")


if __name__ == "__main__":
    main()
