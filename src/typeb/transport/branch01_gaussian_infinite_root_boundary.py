"""Branch 01 round 034: opposite fixed-prefix behavior at infinite root.

The two rank formulas and exponent margins are proof-derived.  Direct original
rank scans are isolated finite audits; no saved target, witness fitting, or
solver enters the construction.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_gaussian_pointwise_window as point
from . import branch01_gaussian_second_model as base

VerificationError = base.VerificationError
require = base.require
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-gaussian-infinite-root-boundary.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "85c8d7a88c4fc57284024abe7a6c1679c795bd640598f2b3d5d0796f7f1846cc"
POSITIVE_Q = (2, 3, 5)
QUADRATIC_Q = (2, 3)
POSITIVE_M = tuple(range(1, 13))
QUADRATIC_M = tuple(range(1, 11))


def q_power(q: int, exponent: int) -> Fraction:
    return base.q_power(q, exponent)


def product_lower_bound(q: int) -> Fraction:
    return base.product_lower_bound(q)


def certified_margin(q: int) -> int:
    """Least n with gamma*q**n > 1 for the rational lower bound gamma."""
    gamma = product_lower_bound(q)
    n = base.ceil_log_q(1 / gamma, q)
    if gamma * q_power(q, n) <= 1:
        n += 1
    require(gamma * q_power(q, n) > 1, (q, n, "strict product margin"))
    return n


def positive_coefficient(q: int, d: int, margin: int) -> Fraction:
    require(type(d) is int and d >= 1, d)
    if d == 1:
        return Fraction(1)
    return q_power(q, d * (d - 1) - margin)


def quadratic_coefficient(q: int, d: int) -> Fraction:
    require(type(d) is int and d >= 1, d)
    return q_power(q, d ** 3)


def positive_rank(q: int, m: int) -> int:
    """B01-T108: the saturated first type represents all infinite-root types."""
    require(type(q) is int and q >= 2 and type(m) is int and m >= 1, (q, m))
    return 2 * m - 1


def quadratic_rank(q: int, m: int) -> int:
    """B01-T109: exact eventual quadratic rank after the certified margin."""
    require(type(q) is int and q >= 2 and type(m) is int and m >= 1, (q, m))
    require(m >= certified_margin(q), (q, m, "before certified onset"))
    return m * m + m


def quadratic_excess(m: int, d: int) -> int:
    """Exponent surplus at r=m^2+m for every non-latest type d<m."""
    require(type(m) is int and m >= 2 and type(d) is int and 1 <= d < m,
            (m, d))
    return d * (m * m - m) + d * d - d ** 3


def direct_infinite_root_boundary_audit_rank(q: int, m: int, model: str) -> int:
    """Finite target audit only: scan the original active family's ranks."""
    margin = certified_margin(q)
    if model == "positive":
        coefficients = {d: positive_coefficient(q, d, margin)
                        for d in range(1, m + 1)}
    else:
        require(model == "quadratic", model)
        coefficients = {d: quadratic_coefficient(q, d) for d in range(1, m + 1)}
    return base.subset_family_rank(coefficients, q, m)


def root_replays(q: int, margin: int) -> dict:
    degrees = (2, 3, 4, 6, 8)
    positive = [Fraction(d * (d - 1) - margin, d) for d in degrees]
    quadratic = [Fraction(d * d) for d in degrees]
    require(all(positive[index + 1] > positive[index]
                for index in range(len(positive) - 1)), (q, "positive roots"))
    require(all(value > 0 for value in quadratic), (q, "quadratic roots"))
    return {"degrees": list(degrees),
            "positive_log_q_roots": [str(value) for value in positive],
            "quadratic_log_q_roots": [str(value) for value in quadratic],
            "positive_unbounded_proof": "d-1-margin/d tends to infinity",
            "quadratic_unbounded_proof": "d^2 tends to infinity"}


def build_model_audit() -> dict:
    positive_rows = []
    quadratic_rows = []
    obstruction_rows = []
    model_certificates = {}
    positive_direct_checks = positive_pass_checks = positive_prefix_checks = 0
    quadratic_direct_checks = quadratic_formula_checks = 0
    quadratic_pass_checks = quadratic_margin_checks = quadratic_previous_checks = 0
    preonset_rows = 0

    for q in POSITIVE_Q:
        margin = certified_margin(q)
        gamma = product_lower_bound(q)
        model_certificates[str(q)] = {
            "positive_margin": margin, "product_lower_bound": str(gamma),
            "strict_margin_value": str(gamma * q_power(q, margin)),
            "root_replays": root_replays(q, margin),
        }
        for m in POSITIVE_M:
            constructed = positive_rank(q, m)
            first_prefix = point.window_rank(q, 1, Fraction(1), m)
            require(first_prefix == constructed, (q, m, "one-type prefix"))
            positive_prefix_checks += 1
            for d in range(1, m + 1):
                coefficient = positive_coefficient(q, d, margin)
                require(base.gaussian_ratio(q, m, d, constructed) >= coefficient,
                        (q, m, d, "positive passing rank"))
                positive_pass_checks += 1
                if d >= 2:
                    require(gamma * q_power(q, d * (d - 1)) >= coefficient,
                            (q, m, d, "positive product proof"))
            direct = direct_infinite_root_boundary_audit_rank(q, m, "positive")
            require(direct == constructed, (q, m, direct, constructed))
            positive_direct_checks += 1
            positive_rows.append({"q": q, "m": m, "margin": margin,
                                  "constructed_rank": constructed,
                                  "single_type_prefix_rank": first_prefix,
                                  "direct_rank": direct})

    for q in QUADRATIC_Q:
        margin = certified_margin(q)
        gamma = product_lower_bound(q)
        require(margin == (2 if q == 2 else 1), (q, "quadratic margin"))
        for m in QUADRATIC_M:
            direct = direct_infinite_root_boundary_audit_rank(q, m, "quadratic")
            quadratic_direct_checks += 1
            certified = m >= margin
            constructed = quadratic_rank(q, m) if certified else None
            previous_ratio = None
            if not certified:
                preonset_rows += 1
            else:
                r = m * m + m
                latest = quadratic_coefficient(q, m)
                latest_ratio = base.gaussian_ratio(q, m, m, r)
                previous_ratio = base.gaussian_ratio(q, m, m, r - 1)
                require(latest_ratio > latest, (q, m, "critical latest pass"))
                require(previous_ratio < latest, (q, m, "previous latest failure"))
                require(q_power(q, m ** 3 - m) / gamma < latest,
                        (q, m, "previous upper-envelope proof"))
                quadratic_previous_checks += 1
                for d in range(1, m + 1):
                    coefficient = quadratic_coefficient(q, d)
                    require(base.gaussian_ratio(q, m, d, r) >= coefficient,
                            (q, m, d, "quadratic passing rank"))
                    quadratic_pass_checks += 1
                    if d < m:
                        excess = quadratic_excess(m, d)
                        require(excess >= m, (q, m, d, "excess below margin"))
                        require(gamma * q_power(q, excess) > 1,
                                (q, m, d, "strict excess margin"))
                        quadratic_margin_checks += 1
                require(direct == constructed, (q, m, direct, constructed))
                quadratic_formula_checks += 1
            quadratic_rows.append({"q": q, "m": m, "margin": margin,
                                   "certified": certified,
                                   "constructed_rank": constructed,
                                   "direct_rank": direct,
                                   "latest_previous_ratio": str(previous_ratio)
                                   if previous_ratio is not None else None})

        n = 8
        full_rank = quadratic_rank(q, n)
        for size in range(1, 5):
            for subset in itertools.combinations((1, 2, 3, 4), size):
                prefix_rank = max(point.window_rank(
                    q, d, quadratic_coefficient(q, d), n) for d in subset)
                require(full_rank > prefix_rank,
                        (q, subset, full_rank, prefix_rank, "fixed prefix obstruction"))
                obstruction_rows.append({"q": q, "m": n, "prefix_types": list(subset),
                                         "prefix_rank": prefix_rank,
                                         "quadratic_rank": full_rank,
                                         "strict_gap": full_rank - prefix_rank})

    return {
        "positive_direct_rank_checks": positive_direct_checks,
        "positive_active_type_pass_checks": positive_pass_checks,
        "positive_single_type_prefix_checks": positive_prefix_checks,
        "quadratic_direct_rank_checks": quadratic_direct_checks,
        "quadratic_exact_formula_checks": quadratic_formula_checks,
        "quadratic_active_type_pass_checks": quadratic_pass_checks,
        "quadratic_nonlatest_margin_checks": quadratic_margin_checks,
        "quadratic_previous_rank_failure_checks": quadratic_previous_checks,
        "quadratic_preonset_audit_rows": preonset_rows,
        "finite_prefix_subset_obstructions": len(obstruction_rows),
        "root_growth_certificate_sets": len(POSITIVE_Q),
        "model_certificates": model_certificates,
        "positive_rank_replays": positive_rows,
        "quadratic_rank_replays": quadratic_rows,
        "finite_prefix_obstruction_replays": obstruction_rows,
        "scope": {
            "mathematical_q": "real q > 1",
            "executable_q": "integer q >= 2 with exact rational arithmetic",
            "positive_model_all_m": True,
            "positive_model_single_type_prefix": True,
            "quadratic_model_eventual_exact_rank": True,
            "quadratic_model_has_fixed_finite_prefix": False,
            "finite_geometric_envelope_is_necessary_for_prefix": False,
            "general_infinite_root_classified": False,
            "general_activation_criterion_classified": False,
            "original_problem_solved": False,
        },
        "violations": 0,
    }


def audit_payload() -> dict:
    return {"schema": "typeb.branch01.gaussian.infinite-root-boundary.audit.v1",
            "round": 34, "result": build_model_audit()}


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.gaussian.infinite-root-boundary.witness.v1",
        "round": 34, "claim_ids": ["B01-T108", "B01-T109"],
        "claims": [
            "An explicit infinite-root Gaussian family with a saturated first type has rank 2m-1 for every m and is represented by the singleton prefix {1}.",
            "For A_d=q^(d^3), the full rank is exactly m^2+m after the explicit product-margin onset, so no fixed finite prefix can represent the family eventually.",
        ],
        "main_module": "src/typeb/transport/branch01_gaussian_infinite_root_boundary.py",
        "independent_verifier": "测试/只读分支01第034轮高斯无限根边界验证.py",
        "theorem": "文档/分支01/定理/高斯无限根固定前缀的正反边界.md",
        "previous_round_witness": "见证/运输/branch01-gaussian-minimal-onset.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Uses only proved formulas and exponent margins; direct active-family scans and Gaussian-ratio evaluations are finite audits; no saved target or solver fitting.",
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
    require(payload["schema"] == "typeb.branch01.gaussian.infinite-root-boundary.witness.v1",
            "schema")
    require(payload["claim_ids"] == ["B01-T108", "B01-T109"] and
            payload["round"] == 34, "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_model_audit(), "witness replay")
    return {"status": "verified", "round": 34,
            "claim_ids": payload["claim_ids"], "witness": path_label(path),
            "result_sha256": canonical_sha256(payload["result"]),
            "counts": {key: value for key, value in payload["result"].items()
                       if key.endswith("checks") or key.endswith("obstructions")}}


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
