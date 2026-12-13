"""Branch 01 round 036: earliest attainers and exact minimal prefixes.

The main construction applies B01-T112's proof-derived terminal reduction.
Complete-family, deletion, attainer, and smaller-cutoff scans are finite audits
only.  No saved target, witness fitting, or solver enters the construction.
Mathematical q is real q>1; executable q is an integer >=2.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_gaussian_activation_criterion as previous
from . import branch01_gaussian_pointwise_window as point
from . import branch01_gaussian_second_model as base

VerificationError = base.VerificationError
require = base.require
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-gaussian-earliest-attainer.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "56b518bfe533f13b756bbb45297f4e323310345fbbd679d178ec34542f85bdc5"
AUDIT_Q = (2, 3)
AUDIT_M = tuple(range(1, 9))


def q_power(q: int, exponent: int) -> Fraction:
    return base.q_power(q, exponent)


def models_at(q: int) -> tuple[str, ...]:
    require(q in AUDIT_Q, q)
    return previous.models_at(q) + ("tied_substitutes",)


def coefficient_at(q: int, d: int, model: str) -> Fraction:
    require(type(q) is int and q >= 2 and type(d) is int and d >= 1,
            (q, d, model))
    if model == "tied_substitutes":
        require(d in (1, 2), (q, d, model))
        return Fraction(1) if d == 1 else q_power(q, 2)
    require(model in previous.models_at(q), (q, d, model))
    return previous.coefficient_at(q, d, model)


def domain_contains(model: str, d: int) -> bool:
    if model == "single_negative":
        return d == 2
    if model == "tied_substitutes":
        return d in (1, 2)
    return d >= 1


def terminal_start(offset: int, attainer_onset: int, affine_onset: int,
                   earlier_exact_onsets: dict[int, int] | None = None) -> int:
    """B01-T112 equation (6), including strict separation from baseline m."""
    require(type(offset) is int and type(attainer_onset) is int
            and attainer_onset >= 1 and type(affine_onset) is int
            and affine_onset >= 1, (offset, attainer_onset, affine_onset))
    values = [affine_onset, attainer_onset, 1 - offset]
    for d, onset in (earlier_exact_onsets or {}).items():
        require(type(d) is int and d >= 1 and type(onset) is int and onset >= d,
                (d, onset))
        values.append(onset)
    return max(values)


def minimal_prefix_cutoff(terminal_attainer: int, terminal_onset: int,
                          early_earliest_attainers: dict[int, int]) -> int:
    """B01-T112 equation (8); consumes a complete certified early window."""
    require(type(terminal_attainer) is int and terminal_attainer >= 1,
            terminal_attainer)
    require(type(terminal_onset) is int and terminal_onset >= 1, terminal_onset)
    require(set(early_earliest_attainers) == set(range(1, terminal_onset)),
            (terminal_onset, early_earliest_attainers))
    for m, value in early_earliest_attainers.items():
        require(type(m) is int and m >= 1 and type(value) is int
                and 0 <= value <= m, (m, value))
    return max([terminal_attainer, *early_earliest_attainers.values()])


def model_certificate(q: int, model: str) -> dict:
    require(model in models_at(q), (q, model))
    if model == "tied_substitutes":
        offset, attainer, affine_onset = -1, 1, 1
        attainer_onset = previous.exact_onset(q, 1, Fraction(1))
        second_onset = previous.exact_onset(q, 2, q_power(q, 2))
        require(attainer_onset == 1 and second_onset == 2,
                (q, "tied onsets", attainer_onset, second_onset))
        require(previous.final_offset(q, 2, q_power(q, 2)) == -1,
                (q, "second tied offset"))
        sufficient_cutoff = None
    else:
        old = previous.model_certificate(q, model)
        offset = old["offset"]
        attainer = old["attainer"]
        affine_onset = old["affine_onset"]
        attainer_onset = old["attainer_exact_onset"]
        sufficient_cutoff = old["cutoff_from_affine_onset"]
    earlier_types = tuple(d for d in range(1, attainer)
                          if domain_contains(model, d))
    earlier_onsets = {
        d: previous.exact_onset(q, d, coefficient_at(q, d, model))
        for d in earlier_types
    }
    start = terminal_start(offset, attainer_onset, affine_onset, earlier_onsets)
    # These values are the proof-derived early branches, not audit-derived fits.
    if model in ("positive", "negative_height", "tied_substitutes"):
        require(start == 2, (q, model, start))
        early = {1: 0}
        expected_cutoff = 1
    elif model == "delayed_attainer":
        require(start == 4, (q, model, start))
        early = {1: 0, 2: 1, 3: 1}
        expected_cutoff = 2
    else:
        require(model == "single_negative" and start == 4, (q, model, start))
        early = {1: 0, 2: 0, 3: 0}
        expected_cutoff = 2
    cutoff = minimal_prefix_cutoff(attainer, start, early)
    require(cutoff == expected_cutoff, (q, model, cutoff, expected_cutoff))
    prefix = tuple(d for d in range(1, cutoff + 1) if domain_contains(model, d))
    require(attainer in prefix, (q, model, "terminal attainer omitted"))
    return {
        "q": q,
        "model": model,
        "offset": offset,
        "terminal_attainer": attainer,
        "terminal_attainer_exact_onset": attainer_onset,
        "affine_onset": affine_onset,
        "earlier_exact_onsets": {str(d): value for d, value in earlier_onsets.items()},
        "terminal_start": start,
        "early_earliest_attainers": {str(m): value for m, value in early.items()},
        "minimal_cutoff": cutoff,
        "minimal_prefix_types": list(prefix),
        "round035_sufficient_cutoff": sufficient_cutoff,
        "minimal_fixed_prefix_claimed": True,
        "universal_representing_core_claimed": False,
    }


def certified_rank(certificate: dict, m: int) -> int:
    """Proof-derived full rank for the audited models."""
    require(type(m) is int and m >= 1, m)
    model = certificate["model"]
    if model in ("positive", "negative_height", "tied_substitutes"):
        return 2 * m - 1
    if model == "delayed_attainer":
        return 2 * m if m >= certificate["affine_onset"] else 2 * m - 1
    require(model == "single_negative", model)
    return 2 * m - 3 if m >= certificate["affine_onset"] else m


def certified_earliest_attainer(certificate: dict, m: int) -> int:
    require(type(m) is int and m >= 1, m)
    if m >= certificate["terminal_start"]:
        return certificate["terminal_attainer"]
    key = str(m)
    require(key in certificate["early_earliest_attainers"],
            (certificate["model"], m, "incomplete early certificate"))
    return certificate["early_earliest_attainers"][key]


def active_coefficients(q: int, m: int, model: str,
                        prefix_cutoff: int | None = None,
                        selected_types: tuple[int, ...] | None = None) -> dict[int, Fraction]:
    require(type(m) is int and m >= 1, m)
    if selected_types is not None:
        types = tuple(d for d in selected_types if domain_contains(model, d) and d <= m)
    elif model == "tied_substitutes":
        types = tuple(d for d in (1, 2) if d <= m)
    else:
        return previous.active_coefficients(q, m, model, prefix_cutoff)
    if prefix_cutoff is not None:
        require(type(prefix_cutoff) is int and prefix_cutoff >= 0, prefix_cutoff)
        types = tuple(d for d in types if d <= prefix_cutoff)
    return {d: coefficient_at(q, d, model) for d in types}


def constructed_minimal_prefix_rank(certificate: dict, m: int) -> int:
    coefficients = active_coefficients(
        certificate["q"], m, certificate["model"], certificate["minimal_cutoff"])
    return point.finite_family_window_rank(coefficients, certificate["q"], m)


def direct_family_rank_audit(q: int, m: int, model: str,
                             prefix_cutoff: int | None = None,
                             selected_types: tuple[int, ...] | None = None,
                             excluded_type: int | None = None) -> int:
    """Finite target audit only: directly scan the selected active family."""
    coefficients = active_coefficients(q, m, model, prefix_cutoff, selected_types)
    if excluded_type is not None:
        coefficients.pop(excluded_type, None)
    return base.subset_family_rank(coefficients, q, m)


def direct_earliest_attainer_audit(q: int, m: int, model: str) -> int:
    """Finite target audit of B01-T112 equation (2), including baseline zero."""
    coefficients = active_coefficients(q, m, model)
    rank = base.subset_family_rank(coefficients, q, m)
    if rank == m:
        return 0
    for d in sorted(coefficients):
        if base.fixed_type_rank(coefficients[d], q, m, d) == rank:
            return d
    raise VerificationError((q, m, model, rank, "missing attainer"))


def direct_strict_attainment_audit(q: int, model: str, deleted: int) -> list[int]:
    """Finite target audit of B01-T113's strict sole-attainment event."""
    require(domain_contains(model, deleted), (q, model, deleted))
    events = []
    for m in AUDIT_M:
        if deleted > m:
            continue
        coefficient = coefficient_at(q, deleted, model)
        own_rank = base.fixed_type_rank(coefficient, q, m, deleted)
        deleted_rank = direct_family_rank_audit(q, m, model, excluded_type=deleted)
        if own_rank > deleted_rank:
            events.append(m)
    return events


def build_model_audit() -> dict:
    certificates = []
    rank_rows = []
    failing_cutoffs = []
    strict_rows = []
    alternative_rows = []
    tied_fixed_rows = []
    direct_full_checks = direct_minimal_prefix_checks = 0
    constructed_minimal_prefix_checks = larger_prefix_checks = 0
    direct_earliest_checks = terminal_earliest_checks = 0
    baseline_earliest_rows = 0
    strict_deletion_checks = strict_attainment_events = 0
    alternative_rank_checks = tied_fixed_rank_checks = 0

    for q in AUDIT_Q:
        for model in models_at(q):
            certificate = model_certificate(q, model)
            certificates.append(certificate)
            cutoff = certificate["minimal_cutoff"]
            direct_ranks = {}
            for m in AUDIT_M:
                rank = certified_rank(certificate, m)
                direct = direct_family_rank_audit(q, m, model)
                direct_prefix = direct_family_rank_audit(q, m, model, cutoff)
                constructed = constructed_minimal_prefix_rank(certificate, m)
                larger = direct_family_rank_audit(q, m, model, cutoff + 1)
                require(direct == direct_prefix == constructed == larger == rank,
                        (q, model, m, direct, direct_prefix, constructed, larger, rank))
                direct_ranks[m] = direct
                direct_full_checks += 1
                direct_minimal_prefix_checks += 1
                constructed_minimal_prefix_checks += 1
                larger_prefix_checks += 1

                earliest = certified_earliest_attainer(certificate, m)
                direct_earliest = direct_earliest_attainer_audit(q, m, model)
                require(earliest == direct_earliest,
                        (q, model, m, earliest, direct_earliest))
                direct_earliest_checks += 1
                if m >= certificate["terminal_start"]:
                    require(earliest == certificate["terminal_attainer"],
                            (q, model, m, "terminal attainer"))
                    terminal_earliest_checks += 1
                if earliest == 0:
                    require(rank == m, (q, model, m, "baseline attainer"))
                    baseline_earliest_rows += 1
                rank_rows.append({
                    "q": q, "model": model, "m": m,
                    "certified_rank": rank,
                    "direct_full_rank": direct,
                    "direct_minimal_prefix_rank": direct_prefix,
                    "constructed_minimal_prefix_rank": constructed,
                    "larger_prefix_rank": larger,
                    "certified_earliest_attainer": earliest,
                    "direct_earliest_attainer": direct_earliest,
                    "terminal": m >= certificate["terminal_start"],
                })

            for smaller in range(cutoff):
                failures = [m for m in AUDIT_M
                            if direct_family_rank_audit(q, m, model, smaller)
                            != direct_ranks[m]]
                require(failures, (q, model, smaller, "smaller cutoff represented"))
                failing_cutoffs.append({
                    "q": q, "model": model, "cutoff": smaller,
                    "first_failure": failures[0], "failure_orders": failures,
                })

            strict_types = ((1, 2) if model == "tied_substitutes" else
                            tuple(d for d in range(1, cutoff + 1)
                                  if domain_contains(model, d)))
            for deleted in strict_types:
                events = direct_strict_attainment_audit(q, model, deleted)
                strict_deletion_checks += sum(m >= deleted for m in AUDIT_M)
                strict_attainment_events += len(events)
                strict_rows.append({
                    "q": q, "model": model, "deleted_type": deleted,
                    "strict_sole_attainment_orders_in_audit": events,
                    "finite_audit_only_not_a_nonexistence_proof": True,
                })

            if model == "tied_substitutes" or (q == 2 and model == "delayed_attainer"):
                checks = 0
                for m in AUDIT_M:
                    alternative = direct_family_rank_audit(
                        q, m, model, selected_types=(2,))
                    require(alternative == direct_ranks[m],
                            (q, model, m, "alternative singleton", alternative,
                             direct_ranks[m]))
                    checks += 1
                    alternative_rank_checks += 1
                alternative_rows.append({
                    "q": q, "model": model, "representing_subset": [2],
                    "checked_orders": list(AUDIT_M), "rank_checks": checks,
                    "minimal_prefix_is_not_a_universal_core": True,
                })

    for q in AUDIT_Q:
        for d in (1, 2):
            coefficient = coefficient_at(q, d, "tied_substitutes")
            offset = previous.final_offset(q, d, coefficient)
            onset = previous.exact_onset(q, d, coefficient)
            require(offset == -1 and onset == d, (q, d, offset, onset))
            for m in range(d, 9):
                direct = base.fixed_type_rank(coefficient, q, m, d)
                require(direct == 2 * m - 1, (q, d, m, direct))
                tied_fixed_rank_checks += 1
            tied_fixed_rows.append({
                "q": q, "d": d, "coefficient": str(coefficient),
                "final_offset": offset, "exact_onset": onset,
                "checked_orders": list(range(d, 9)),
            })

    require(len(certificates) == 9 and len(rank_rows) == 72,
            (len(certificates), len(rank_rows)))
    require(len(failing_cutoffs) == 12 and len(alternative_rows) == 3,
            (len(failing_cutoffs), len(alternative_rows)))
    require(len(strict_rows) == 12 and len(tied_fixed_rows) == 4,
            (len(strict_rows), len(tied_fixed_rows)))
    return {
        "model_certificates": certificates,
        "direct_full_rank_checks": direct_full_checks,
        "direct_minimal_prefix_rank_checks": direct_minimal_prefix_checks,
        "constructed_minimal_prefix_rank_checks": constructed_minimal_prefix_checks,
        "larger_prefix_rank_checks": larger_prefix_checks,
        "direct_earliest_attainer_checks": direct_earliest_checks,
        "terminal_earliest_attainer_checks": terminal_earliest_checks,
        "baseline_earliest_attainer_rows": baseline_earliest_rows,
        "failing_smaller_cutoffs": len(failing_cutoffs),
        "strict_deletion_checks": strict_deletion_checks,
        "strict_attainment_events": strict_attainment_events,
        "alternative_singleton_rank_checks": alternative_rank_checks,
        "tied_fixed_rank_checks": tied_fixed_rank_checks,
        "rank_replays": rank_rows,
        "failing_cutoff_replays": failing_cutoffs,
        "strict_indispensability_replays": strict_rows,
        "alternative_singleton_replays": alternative_rows,
        "tied_fixed_type_replays": tied_fixed_rows,
        "scope": {
            "mathematical_q": "real q > 1",
            "executable_q": "integer q >= 2 with exact rational arithmetic",
            "earliest_attainer_prefix_criterion": True,
            "minimal_fixed_prefix_cutoff_classified": True,
            "finite_terminal_reduction_proved": True,
            "strict_sole_attainment_iff_universally_indispensable": True,
            "minimal_prefix_is_universal_representing_core": False,
            "all_inclusion_minimal_representing_subfamilies_classified": False,
            "uniform_decision_algorithm_for_arbitrary_coefficients": False,
            "non_affine_eventual_rank_classified": False,
            "arbitrary_infinite_coefficient_sequence_classified": False,
            "original_problem_solved": False,
        },
        "violations": 0,
    }


def audit_payload() -> dict:
    return {"schema": "typeb.branch01.gaussian.earliest-attainer.audit.v1",
            "round": 36, "result": build_model_audit()}


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.gaussian.earliest-attainer.witness.v1",
        "round": 36,
        "claim_ids": ["B01-T112", "B01-T113"],
        "claims": [
            "For an activated max-rank system with baseline m, prefix B represents order m iff B is at least the earliest required attainer kappa(m); fixed finite-prefix existence is equivalent to sup kappa being finite, and its maximum is the exact minimal prefix cutoff. For Gaussian families, earliest maximal-offset attainment makes kappa eventually constant and reduces the cutoff to a certified finite early window.",
            "A type belongs to every all-order representing subfamily iff deleting it strictly lowers the rank at some order. The minimal fixed prefix need not be a universal core: for arbitrary real q>1, D={1,2}, A_1=1, A_2=q^2 have minimal prefix {1}, representing singleton {2}, and no universally indispensable type.",
        ],
        "main_module": "src/typeb/transport/branch01_gaussian_earliest_attainer.py",
        "independent_verifier": "测试/只读分支01第036轮高斯最早达到者验证.py",
        "theorem": "文档/分支01/定理/高斯最早达到者与最小固定前缀.md",
        "previous_round_witness": "见证/运输/branch01-gaussian-activation-criterion.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Uses only the proved terminal start, terminal attainer, and certified early earliest-attainer window. Complete-family, deletion, attainer, and smaller-cutoff scans are finite audits only; no saved target or solver fitting.",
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
    require(payload["schema"] == "typeb.branch01.gaussian.earliest-attainer.witness.v1",
            "schema")
    require(payload["claim_ids"] == ["B01-T112", "B01-T113"]
            and payload["round"] == 36, "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_model_audit(), "witness replay")
    return {
        "status": "verified", "round": 36, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "counts": {key: value for key, value in payload["result"].items()
                   if isinstance(value, int) and
                   (key.endswith("checks") or key.endswith("events")
                    or key.endswith("rows") or key.endswith("cutoffs"))},
    }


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
