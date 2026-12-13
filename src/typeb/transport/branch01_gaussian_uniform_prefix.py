"""Branch 01 round 032: uniform finite prefixes for finite-root families.

Only the proved envelope inequality, earliest-type window, and fixed windows
enter the construction.  Full active ranks and direct rank scans are audits.
No saved target, witness-based fitting, or solver is used.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_gaussian_active_window as active
from . import branch01_gaussian_pointwise_window as point
from . import branch01_gaussian_second_model as base

VerificationError = active.VerificationError
require = active.require
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-gaussian-uniform-prefix.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "fb18b21d502bf4957ad88d25aba07ae015970962e3a79aca39d33a4d05dfa093"
M_VALUES = (1, 2, 3, 4, 5, 6, 8, 12)
FAMILY_SPECS = (
    ("unit_infinite", "old", (), Fraction(1)),
    ("negative_critical_infinite", "old", (), Fraction(1)),
    ("noncritical_geometric", "old", (), Fraction(3, 2)),
    ("root_change_infinite", "old", (), Fraction(16)),
    ("root_change_infinite", "new", (), Fraction(3)),
    ("root_change_infinite", "old", (1, 2, 4), Fraction(2)),
    ("subcritical_even", "old", (), Fraction(1, 2)),
    ("early_counterexample", "old", (), Fraction(3)),
)
CUSTOM_FAMILIES = ("subcritical_even", "early_counterexample")


def family_interface(model: str, variant: str, excluded: tuple[int, ...]):
    """Return a member predicate, coefficient rule, and proved envelope input."""
    if model == "subcritical_even":
        require(variant == "old" and excluded == (), (model, variant, excluded))
        return (2, lambda d: Fraction(1, 2) ** d / (d + 1),
                lambda d: d % 2 == 0)
    if model == "early_counterexample":
        require(variant == "old" and excluded == (), (model, variant, excluded))
        return (2, lambda d: Fraction(3) if d == 1 else Fraction(1),
                lambda d: True)
    require(model not in CUSTOM_FAMILIES, model)
    q, coefficient_at, member, envelope = active.family_interface(
        model, variant, excluded)
    require(envelope == "finite", (model, "finite root required"))
    return q, coefficient_at, member


def earliest_type(member: active.Member) -> int:
    """Find min D; nonemptiness is a mathematical precondition."""
    d = 1
    while not member(d):
        d += 1
    return d


def uniform_prefix_certificate(q: int, beta: Fraction,
                               coefficient_at: active.CoefficientAt,
                               member: active.Member) -> dict:
    """Construct the proof-derived fixed prefix, independently of m."""
    require(type(q) is int and q >= 2 and isinstance(beta, Fraction) and beta > 0,
            (q, beta, "bad envelope parameters"))
    e = earliest_type(member)
    a_e = coefficient_at(e)
    require(isinstance(a_e, Fraction) and a_e > 0, ("bad earliest coefficient", a_e))
    c = max(1, base.ceil_log_q(beta, q))
    lower_e = point.window_data(q, e, a_e)["lower"]
    k = c - lower_e
    prefix = tuple(d for d in range(1, k + 1) if member(d))
    require(e <= k and prefix and prefix[0] == e,
            (q, beta, e, c, lower_e, k, prefix, "prefix closure"))
    for d in prefix:
        require(coefficient_at(d) <= beta ** d,
                ("prefix envelope", d, coefficient_at(d), beta))
    return {
        "q": q, "beta": str(beta), "earliest_type": e, "root_ceiling": c,
        "earliest_lower_offset": lower_e, "cutoff": k,
        "prefix_types": list(prefix),
        "prefix_coefficients": {str(d): str(coefficient_at(d)) for d in prefix},
        "m_independent": True,
    }


def uniform_prefix_rank_from_certificate(certificate: dict, m: int,
                                         coefficient_at: active.CoefficientAt,
                                         member: active.Member) -> int:
    """Evaluate only the fixed prefix; empty active prefix has rank m."""
    require(type(m) is int and m >= 1, ("bad m", m))
    prefix_active = {d: coefficient_at(d) for d in certificate["prefix_types"]
                     if d <= m}
    require(all(member(d) for d in prefix_active), "prefix membership drift")
    return active.active_window_rank_from_active(certificate["q"], m, prefix_active)


def uniform_prefix_rank(q: int, m: int, beta: Fraction,
                        coefficient_at: active.CoefficientAt,
                        member: active.Member) -> int:
    certificate = uniform_prefix_certificate(q, beta, coefficient_at, member)
    return uniform_prefix_rank_from_certificate(certificate, m, coefficient_at, member)


def direct_uniform_prefix_audit_rank(q: int, m: int,
                                     coefficient_at: active.CoefficientAt,
                                     member: active.Member) -> int:
    """Finite target audit only: scan the full active family's original ranks."""
    full = active.active_coefficients(m, coefficient_at, member)
    return active.direct_active_family_audit_rank(q, m, full)


def spec_id(model: str, variant: str, excluded: tuple[int, ...]) -> str:
    suffix = ":excluded-" + "-".join(map(str, excluded)) if excluded else ""
    return f"{model}:{variant}{suffix}"


def build_model_audit() -> dict:
    """Finite replay of B01-T106; the global envelope remains a proof input."""
    certificates = {}
    rows = []
    rank_checks = prefix_fixed_checks = empty_prefix_checks = 0
    removed_type_checks = strict_dominance_checks = envelope_audit_checks = 0
    early_counterexample_checks = 0
    for model, variant, excluded, beta in FAMILY_SPECS:
        name = spec_id(model, variant, excluded)
        q, coefficient_at, member = family_interface(model, variant, excluded)
        certificate = uniform_prefix_certificate(q, beta, coefficient_at, member)
        certificates[name] = certificate
        for d in range(1, max(max(M_VALUES), certificate["cutoff"] + 4) + 1):
            if member(d):
                require(coefficient_at(d) <= beta ** d,
                        ("finite envelope audit", name, d))
                envelope_audit_checks += 1

        for m in M_VALUES:
            full = active.active_coefficients(m, coefficient_at, member)
            direct = active.direct_active_family_audit_rank(q, m, full)
            growing = active.active_window_rank_from_active(q, m, full)
            prefix = uniform_prefix_rank_from_certificate(
                certificate, m, coefficient_at, member)
            require(direct == growing == prefix,
                    ("uniform prefix rank", name, m, direct, growing, prefix))
            prefix_types = [d for d in certificate["prefix_types"] if d <= m]
            removed = [d for d in sorted(full) if d > certificate["cutoff"]]
            prefix_ranks = {str(d): point.window_rank(q, d, full[d], m)
                            for d in prefix_types}
            if prefix_types:
                require(prefix == max(prefix_ranks.values()),
                        ("prefix maximum", name, m))
            else:
                require(prefix == m and not full, ("empty prefix", name, m))
                empty_prefix_checks += 1
            gaps = {}
            if removed:
                earliest_rank = point.window_rank(
                    q, certificate["earliest_type"],
                    coefficient_at(certificate["earliest_type"]), m)
                for d in removed:
                    tail_rank = point.window_rank(q, d, full[d], m)
                    require(tail_rank < earliest_rank,
                            ("strict high-type dominance", name, m, d,
                             tail_rank, earliest_rank))
                    gaps[str(d)] = earliest_rank - tail_rank
                    strict_dominance_checks += 1
            rank_checks += 1
            prefix_fixed_checks += len(prefix_types)
            removed_type_checks += len(removed)
            rows.append({
                "model": name, "q": q, "m": m,
                "full_active_types": sorted(full),
                "prefix_active_types": prefix_types,
                "removed_high_types": removed,
                "prefix_fixed_type_ranks": prefix_ranks,
                "strict_dominance_gaps": gaps,
                "direct_rank": direct, "growing_active_rank": growing,
                "uniform_prefix_rank": prefix,
            })
            if model == "early_counterexample":
                early_counterexample_checks += 1

    counterexample = []
    for row in rows:
        if row["model"] == "early_counterexample:old":
            item = {"m": row["m"], "actual_rank": row["direct_rank"],
                    "uniform_prefix_rank": row["uniform_prefix_rank"]}
            if row["m"] == 1:
                item["rejected_final_line_prefix_candidate"] = 3
                require(row["direct_rank"] == 2 and item[
                    "rejected_final_line_prefix_candidate"] == 3,
                    "round-030 counterexample replay")
            counterexample.append(item)
    replay_rows = [row for row in rows
                   if row["m"] in (1, 3, 6)
                   or row["model"] == "noncritical_geometric:old"
                   and row["m"] == 12]
    return {
        "uniform_prefix_rank_checks": rank_checks,
        "prefix_fixed_type_rank_checks": prefix_fixed_checks,
        "empty_prefix_checks": empty_prefix_checks,
        "removed_high_type_checks": removed_type_checks,
        "strict_high_type_dominance_checks": strict_dominance_checks,
        "finite_envelope_audit_checks": envelope_audit_checks,
        "early_counterexample_rank_checks": early_counterexample_checks,
        "uniform_prefix_certificates": certificates,
        "uniform_prefix_replays": replay_rows,
        "early_counterexample_replays": counterexample,
        "scope": {
            "finite_geometric_envelope_required": True,
            "optimal_envelope_required": False,
            "all_small_m_included": True,
            "minimal_prefix_claimed": False,
            "minimal_family_onset_classified": False,
            "infinite_root_case_included": False,
        },
        "violations": 0,
    }


def source_hashes() -> dict[str, str]:
    names = ("branch01_gaussian_second_model",
             "branch01_gaussian_limit_offset",
             "branch01_gaussian_infinite_offset",
             "branch01_gaussian_offset_onset",
             "branch01_gaussian_pointwise_window",
             "branch01_gaussian_active_window",
             "branch01_gaussian_uniform_prefix")
    return {name: hashlib.sha256(
        (ROOT / "src/typeb/transport" / (name + ".py")).read_bytes()).hexdigest()
            for name in names}


def theorem_status() -> dict[str, bool]:
    return {
        "gaussian_infinite_family_pointwise_first_rank_classified": True,
        "second_independent_model_pointwise_first_rank_classified": True,
        "gaussian_arbitrary_family_active_window_rank_classified": True,
        "gaussian_finite_root_family_uniform_finite_prefix_classified": True,
        "gaussian_arbitrary_family_uniform_finite_representation_classified": False,
        "gaussian_minimal_family_onset_classified": False,
        "gaussian_infinite_root_envelope_classified": False,
        "gaussian_arbitrary_infinite_coefficient_sequence_classified": False,
        "original_problem_solved": False,
    }


def build_witness() -> dict:
    return {
        "branch": "01", "round": 32, "date": "2026-12-13",
        "theorem_ids": ["B01-T106"],
        "previous_round_commit": None,
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "source_sha256": source_hashes(),
        "scope": {
            "arbitrary_nonempty_type_set_with_finite_geometric_envelope": True,
            "arbitrary_positive_coefficients_under_envelope": True,
            "all_positive_integer_m": True,
            "optimal_root_envelope_required": False,
            "mathematical_q": "real q > 1",
            "executable_q": "integer q >= 2 with rational coefficients and envelope",
            "finite_audits_replace_general_proof": False,
        },
        "theorem_status": theorem_status(),
        "model_audit": build_model_audit(),
        "violations": 0,
    }


def make_witness(path: Path = WITNESS) -> None:
    require(not path.exists(), ("refuse to overwrite witness", str(path)))
    text = active.canonical_json(build_witness())
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def run_verification(path: Path = WITNESS) -> dict:
    text = path.read_text(encoding="utf-8")
    witness = json.loads(text)
    require(witness["round"] == 32 and witness["theorem_ids"] == ["B01-T106"],
            "round-032 identity")
    require(witness["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(witness["source_sha256"] == source_hashes(), "source hashes")
    require(witness["model_audit"] == build_model_audit(), "main audit")
    require(witness["theorem_status"] == theorem_status(), "theorem status")
    require(active.canonical_json(witness) == text, "canonical witness")
    return witness


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    if args.json:
        print(active.canonical_json(build_model_audit()), end="")
        return
    audit = run_verification(args.witness)["model_audit"] if args.verify else build_model_audit()
    print("Gaussian finite-root uniform-prefix audit passed:",
          f"{audit['uniform_prefix_rank_checks']} family ranks,",
          f"{audit['strict_high_type_dominance_checks']} strict tail dominances,",
          f"{audit['empty_prefix_checks']} empty prefixes,",
          f"{audit['violations']} violations")


if __name__ == "__main__":
    main()
