"""Branch 01 round 035: finite excess activation and fixed prefixes.

The cutoff and rank formulas are proof-derived.  Original active-family scans
are isolated finite audits; no saved target, witness fitting, or solver enters
the construction.  Mathematical q is real q>1; executable q is an integer >=2.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_gaussian_infinite_root_boundary as previous
from . import branch01_gaussian_limit_offset as limit
from . import branch01_gaussian_offset_onset as onset
from . import branch01_gaussian_pointwise_window as point
from . import branch01_gaussian_second_model as base

VerificationError = base.VerificationError
require = base.require
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-gaussian-activation-criterion.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "1d70021351e90d610481bc1b3b9c80971ae9c8aba63a0904abfdf1af482504b9"
AUDIT_Q = (2, 3)
AUDIT_M = tuple(range(1, 9))
OFFSET_D = tuple(range(1, 9))


def q_power(q: int, exponent: int) -> Fraction:
    return base.q_power(q, exponent)


def final_offset(q: int, d: int, coefficient: Fraction) -> int:
    return limit.eventual_offset_data(q, d, coefficient)["eventual_offset"]


def exact_onset(q: int, d: int, coefficient: Fraction) -> int:
    return onset.fixed_onset_data(q, d, coefficient)["exact_onset"]


def coefficient_at(q: int, d: int, model: str) -> Fraction:
    require(type(q) is int and q >= 2 and type(d) is int and d >= 1,
            (q, d, model))
    if model == "positive":
        return previous.positive_coefficient(q, d, previous.certified_margin(q))
    if model == "negative_height":
        return Fraction(1) if d == 1 else q_power(q, -d * d)
    if model == "delayed_attainer":
        require(q == 2, (q, model))
        if d == 1:
            return Fraction(1)
        if d == 2:
            return Fraction(5)
        return previous.positive_coefficient(q, d, 2)
    if model == "single_negative":
        require(d == 2, (q, d, model))
        return q_power(q, -3)
    raise VerificationError((q, d, model))


def models_at(q: int) -> tuple[str, ...]:
    require(q in AUDIT_Q, q)
    return (("positive", "negative_height", "delayed_attainer", "single_negative")
            if q == 2 else ("positive", "negative_height", "single_negative"))


def activation_cutoff(offset: int, attainer_onset: int,
                      affine_onset: int | None = None,
                      last_excess: dict[int, int] | None = None) -> int:
    """B01-T110 cutoff; no coefficient fitting or target lookup."""
    require(type(offset) is int and type(attainer_onset) is int
            and attainer_onset >= 1, (offset, attainer_onset))
    values = [1, -offset, attainer_onset]
    if affine_onset is not None:
        require(type(affine_onset) is int and affine_onset >= 1, affine_onset)
        values.append(affine_onset)
    for d, last in (last_excess or {}).items():
        require(type(d) is int and d >= 1 and type(last) is int and last >= d,
                (d, last))
        values.append(last + 1)
    return max(values)


def model_certificate(q: int, model: str) -> dict:
    require(model in models_at(q), (q, model))
    if model in ("positive", "negative_height"):
        offset, attainer, affine_onset = -1, 1, 1
        last_excess = {}
    elif model == "delayed_attainer":
        offset, attainer = 0, 2
        attainer_onset = exact_onset(q, 2, Fraction(5))
        require(attainer_onset == 4, (q, "delayed attainer onset"))
        affine_onset = attainer_onset
        last_excess = {}
    else:
        offset, attainer = -3, 2
        attainer_onset = exact_onset(q, 2, q_power(q, -3))
        require(attainer_onset == 3, (q, "single negative onset"))
        require(point.window_rank(q, 2, q_power(q, -3), 2) == 2,
                (q, "single initial rank"))
        affine_onset = attainer_onset
        last_excess = {2: 2}
    attainer_onset = exact_onset(q, attainer, coefficient_at(q, attainer, model))
    require(final_offset(q, attainer, coefficient_at(q, attainer, model)) == offset,
            (q, model, "attainer offset"))
    from_affine = activation_cutoff(offset, attainer_onset, affine_onset)
    from_excess = activation_cutoff(offset, attainer_onset,
                                    last_excess=last_excess)
    require(from_affine == from_excess, (q, model, "two cutoff certificates"))
    prefix = ((attainer,) if model == "single_negative"
              else tuple(range(1, from_affine + 1)))
    require(attainer in prefix, (q, model, "attainer omitted"))
    return {
        "q": q, "model": model, "offset": offset, "attainer": attainer,
        "attainer_exact_onset": attainer_onset,
        "affine_onset": affine_onset,
        "last_excess": {str(d): value for d, value in last_excess.items()},
        "cutoff_from_affine_onset": from_affine,
        "cutoff_from_excess_activation": from_excess,
        "prefix_types": list(prefix),
        "minimal_cutoff_claimed": False,
        "minimal_prefix_claimed": False,
    }


def certified_rank(certificate: dict, m: int) -> int:
    """Proof-derived full rank for each audited model, never a rank scan."""
    require(type(m) is int and m >= 1, m)
    model, offset = certificate["model"], certificate["offset"]
    if model in ("positive", "negative_height"):
        return 2 * m - 1
    if model == "delayed_attainer":
        return (2 * m + offset if m >= certificate["affine_onset"]
                else 2 * m - 1)
    require(model == "single_negative", model)
    if m >= certificate["affine_onset"]:
        return 2 * m + offset
    return {1: 1, 2: 2}[m]


def active_coefficients(q: int, m: int, model: str,
                        prefix_cutoff: int | None = None) -> dict[int, Fraction]:
    """Finite audit input only; D=N except for the explicitly single-type model."""
    require(type(m) is int and m >= 1, m)
    if model == "single_negative":
        types = (2,) if m >= 2 else ()
    else:
        types = tuple(range(1, m + 1))
    if prefix_cutoff is not None:
        types = tuple(d for d in types if d <= prefix_cutoff)
    return {d: coefficient_at(q, d, model) for d in types}


def constructed_prefix_rank(certificate: dict, m: int) -> int:
    coefficients = active_coefficients(
        certificate["q"], m, certificate["model"],
        certificate["cutoff_from_affine_onset"])
    return point.finite_family_window_rank(coefficients, certificate["q"], m)


def direct_activation_audit_rank(q: int, m: int, model: str,
                                 prefix_cutoff: int | None = None) -> int:
    """Finite target audit only: scan original ranks of the active family."""
    coefficients = active_coefficients(q, m, model, prefix_cutoff)
    return base.subset_family_rank(coefficients, q, m)


def quadratic_offset(d: int) -> int:
    require(type(d) is int and d >= 1, d)
    return d * d - d


def build_model_audit() -> dict:
    certificates = []
    rank_rows = []
    excess_rows = []
    offset_rows = []
    negative_height_rows = []
    quadratic_rows = []
    direct_full_checks = direct_prefix_checks = constructed_prefix_checks = 0
    active_pass_checks = postonset_checks = preonset_rows = 0
    final_offset_checks = 0

    for q in AUDIT_Q:
        for model in models_at(q):
            certificate = model_certificate(q, model)
            certificates.append(certificate)
            scan_last_excess = {}
            for d in ((2,) if model == "single_negative" else OFFSET_D):
                offset = final_offset(q, d, coefficient_at(q, d, model))
                require(offset <= certificate["offset"],
                        (q, model, d, offset, certificate["offset"]))
                final_offset_checks += 1
                offset_rows.append({"q": q, "model": model, "d": d,
                                    "coefficient": str(coefficient_at(q, d, model)),
                                    "final_offset": offset,
                                    "final_height": offset + d})
                if model == "negative_height" and d >= 2:
                    require(offset == 1 - 2 * d and offset + d < 0,
                            (q, d, "negative final height"))
                    negative_height_rows.append({"q": q, "d": d,
                                                 "final_offset": offset,
                                                 "final_height": offset + d})
            for m in AUDIT_M:
                constructed = certified_rank(certificate, m)
                prefix = constructed_prefix_rank(certificate, m)
                direct = direct_activation_audit_rank(q, m, model)
                direct_prefix = direct_activation_audit_rank(
                    q, m, model, certificate["cutoff_from_affine_onset"])
                require(direct == direct_prefix == prefix == constructed,
                        (q, model, m, direct, direct_prefix, prefix, constructed))
                direct_full_checks += 1
                direct_prefix_checks += 1
                constructed_prefix_checks += 1
                active = active_coefficients(q, m, model)
                for d, coefficient in active.items():
                    require(base.gaussian_ratio(q, m, d, constructed) >= coefficient,
                            (q, model, m, d, "certified rank passage"))
                    active_pass_checks += 1
                    fixed_rank = point.window_rank(q, d, coefficient, m)
                    if fixed_rank > 2 * m + certificate["offset"]:
                        excess_rows.append({"q": q, "model": model, "d": d, "m": m,
                                            "fixed_rank": fixed_rank,
                                            "final_line": 2 * m + certificate["offset"]})
                        scan_last_excess[d] = m
                postonset = m >= certificate["affine_onset"]
                if postonset:
                    require(constructed == 2 * m + certificate["offset"],
                            (q, model, m, "postonset line"))
                    postonset_checks += 1
                else:
                    preonset_rows += 1
                rank_rows.append({
                    "q": q, "model": model, "m": m,
                    "direct_full_rank": direct,
                    "direct_prefix_rank": direct_prefix,
                    "constructed_prefix_rank": prefix,
                    "certified_rank": constructed,
                    "postonset": postonset,
                    "active_types": list(active),
                })
            expected_last = {int(d): value for d, value
                             in certificate["last_excess"].items()}
            require(scan_last_excess == expected_last,
                    (q, model, scan_last_excess, expected_last))

    for q in AUDIT_Q:
        for d in OFFSET_D:
            coefficient = previous.quadratic_coefficient(q, d)
            offset = final_offset(q, d, coefficient)
            require(offset == quadratic_offset(d), (q, d, offset))
            if d > 1:
                require(quadratic_offset(d) > quadratic_offset(d - 1),
                        (q, d, "unbounded quadratic offsets"))
            quadratic_rows.append({"q": q, "d": d, "coefficient": str(coefficient),
                                   "final_offset": offset})

    require(len(certificates) == 7 and len(rank_rows) == 56,
            (len(certificates), len(rank_rows)))
    require(len(excess_rows) == 2 and len(negative_height_rows) == 14,
            (len(excess_rows), len(negative_height_rows)))
    return {
        "model_certificates": certificates,
        "direct_full_rank_checks": direct_full_checks,
        "direct_prefix_rank_checks": direct_prefix_checks,
        "constructed_prefix_rank_checks": constructed_prefix_checks,
        "active_type_pass_checks": active_pass_checks,
        "postonset_line_checks": postonset_checks,
        "preonset_rows": preonset_rows,
        "final_offset_checks": final_offset_checks,
        "excess_activation_events": len(excess_rows),
        "negative_final_height_replays": len(negative_height_rows),
        "quadratic_unbounded_offset_replays": len(quadratic_rows),
        "rank_replays": rank_rows,
        "excess_activation_replays": excess_rows,
        "final_offset_replays": offset_rows,
        "negative_height_replays": negative_height_rows,
        "quadratic_offset_replays": quadratic_rows,
        "scope": {
            "mathematical_q": "real q > 1",
            "executable_q": "integer q >= 2 with exact rational arithmetic",
            "fixed_prefix_iff_eventual_affine_rank": True,
            "eventual_prefix_implies_all_order_prefix": True,
            "finite_excess_activation_criterion": True,
            "finite_negative_height_sufficient": True,
            "finite_negative_height_necessary": False,
            "uniform_decision_algorithm_for_arbitrary_coefficients": False,
            "non_affine_eventual_rank_classified": False,
            "arbitrary_infinite_coefficient_sequence_classified": False,
            "minimal_prefix_classified": False,
            "original_problem_solved": False,
        },
        "violations": 0,
    }


def audit_payload() -> dict:
    return {"schema": "typeb.branch01.gaussian.activation-criterion.audit.v1",
            "round": 35, "result": build_model_audit()}


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.gaussian.activation-criterion.witness.v1",
        "round": 35, "claim_ids": ["B01-T110", "B01-T111"],
        "claims": [
            "For an arbitrary Gaussian family, fixed finite-prefix existence, eventual fixed-prefix representation, eventual affine full rank of slope two, and finite excess activation above the maximal final offset are equivalent; an explicit all-order prefix cutoff is constructed.",
            "Finiteness of negative final-height types is sufficient but not necessary: A_1=1 and A_d=q^(-d^2) for d>=2 have infinitely many negative-height types but the singleton prefix {1} gives rank 2m-1 for every m.",
        ],
        "main_module": "src/typeb/transport/branch01_gaussian_activation_criterion.py",
        "independent_verifier": "测试/只读分支01第035轮高斯激活判据验证.py",
        "theorem": "文档/分支01/定理/高斯固定前缀的激活时刻判据.md",
        "previous_round_witness": "见证/运输/branch01-gaussian-infinite-root-boundary.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Uses only final offsets, exact attainer onsets, certified excess times, and the proved cutoff. Direct active-family scans and finite excess searches are audits only; no saved target or solver fitting.",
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
    require(payload["schema"] == "typeb.branch01.gaussian.activation-criterion.witness.v1",
            "schema")
    require(payload["claim_ids"] == ["B01-T110", "B01-T111"]
            and payload["round"] == 35, "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_model_audit(), "witness replay")
    return {"status": "verified", "round": 35,
            "claim_ids": payload["claim_ids"], "witness": path_label(path),
            "result_sha256": canonical_sha256(payload["result"]),
            "counts": {key: value for key, value in payload["result"].items()
                       if isinstance(value, int) and
                       (key.endswith("checks") or key.endswith("events")
                        or key.endswith("replays"))}}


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
