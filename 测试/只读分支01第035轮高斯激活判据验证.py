#!/usr/bin/env python3
"""Independent round-035 audit: stdlib Gaussian Pascal recurrence only.

Normal audit construction reads no repository file and imports no project module.
Only --verify reads the unique witness after the independent result is rebuilt.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-gaussian-activation-criterion.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "1d70021351e90d610481bc1b3b9c80971ae9c8aba63a0904abfdf1af482504b9"
AUDIT_Q = (2, 3)
AUDIT_M = tuple(range(1, 9))
OFFSET_D = tuple(range(1, 9))


class VerificationError(AssertionError):
    pass


def require(condition: bool, detail: object) -> None:
    if not condition:
        raise VerificationError(detail)


def ceil_fraction(value: Fraction) -> int:
    return -((-value.numerator) // value.denominator)


def q_power(q: int, exponent: int) -> Fraction:
    require(type(q) is int and q >= 2 and type(exponent) is int, (q, exponent))
    return Fraction(q ** exponent) if exponent >= 0 else Fraction(1, q ** (-exponent))


def ceil_log_q(value: Fraction, q: int) -> int:
    exponent = 0
    while q_power(q, exponent) < value:
        exponent += 1
    while q_power(q, exponent - 1) >= value:
        exponent -= 1
    return exponent


@lru_cache(maxsize=None)
def product_lower_bound(q: int) -> Fraction:
    finite = Fraction(1)
    for j in range(1, 9):
        finite *= 1 - Fraction(1, q ** j)
    tail = 1 - Fraction(1, (q - 1) * q ** 8)
    require(0 < tail < 1 and 0 < finite < 1, (q, "product bound"))
    return finite * tail


@lru_cache(maxsize=None)
def certified_margin(q: int) -> int:
    gamma = product_lower_bound(q)
    n = ceil_log_q(1 / gamma, q)
    if gamma * q_power(q, n) <= 1:
        n += 1
    require(gamma * q_power(q, n) > 1, (q, n))
    return n


@lru_cache(maxsize=None)
def gaussian(q: int, n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n - 1, k - 1) + q ** k * gaussian(q, n - 1, k)


@lru_cache(maxsize=None)
def ratio(q: int, m: int, d: int, r: int) -> Fraction:
    require(q >= 2 and 1 <= d <= m and r >= m, (q, m, d, r))
    return Fraction(gaussian(q, r, m), gaussian(q, r, m - d))


def positive_coefficient(q: int, d: int, margin: int) -> Fraction:
    return Fraction(1) if d == 1 else q_power(q, d * (d - 1) - margin)


def coefficient_at(q: int, d: int, model: str) -> Fraction:
    if model == "positive":
        return positive_coefficient(q, d, certified_margin(q))
    if model == "negative_height":
        return Fraction(1) if d == 1 else q_power(q, -d * d)
    if model == "delayed_attainer":
        require(q == 2, (q, model))
        if d == 1:
            return Fraction(1)
        if d == 2:
            return Fraction(5)
        return positive_coefficient(q, d, 2)
    if model == "single_negative":
        require(d == 2, (q, d, model))
        return q_power(q, -3)
    raise VerificationError((q, d, model))


def models_at(q: int) -> tuple[str, ...]:
    return (("positive", "negative_height", "delayed_attainer", "single_negative")
            if q == 2 else ("positive", "negative_height", "single_negative"))


def final_offset(q: int, d: int, coefficient: Fraction) -> int:
    exponent = ceil_log_q(coefficient, q)
    base = ceil_fraction(Fraction(exponent - d * d, d))
    critical_limit = q_power(q, d * (base + d))
    correction = int(coefficient == critical_limit and base + d < 0)
    return base + correction


@lru_cache(maxsize=None)
def direct_fixed_rank(q: int, d: int, coefficient: Fraction, m: int) -> int:
    require(m >= d, (q, d, m))
    r = m
    while ratio(q, m, d, r) < coefficient:
        r += 1
    return r


def exact_onset(q: int, d: int, coefficient: Fraction) -> int:
    """Independent finite replay of the first exact final-line order."""
    offset = final_offset(q, d, coefficient)
    m = max(d, -offset)
    while direct_fixed_rank(q, d, coefficient, m) != 2 * m + offset:
        m += 1
        require(m <= 100, (q, d, coefficient, "onset audit bound"))
    return m


def activation_cutoff(offset: int, attainer_onset: int,
                      affine_onset: int | None = None,
                      last_excess: dict[int, int] | None = None) -> int:
    values = [1, -offset, attainer_onset]
    if affine_onset is not None:
        values.append(affine_onset)
    for last in (last_excess or {}).values():
        values.append(last + 1)
    return max(values)


def model_certificate(q: int, model: str) -> dict:
    if model in ("positive", "negative_height"):
        offset, attainer, affine_onset = -1, 1, 1
        last_excess = {}
    elif model == "delayed_attainer":
        offset, attainer = 0, 2
        affine_onset = exact_onset(q, 2, Fraction(5))
        require(affine_onset == 4, (q, "delayed onset"))
        last_excess = {}
    else:
        require(model == "single_negative", model)
        offset, attainer = -3, 2
        affine_onset = exact_onset(q, 2, q_power(q, -3))
        require(affine_onset == 3, (q, "single onset"))
        require(direct_fixed_rank(q, 2, q_power(q, -3), 2) == 2,
                (q, "single initial rank"))
        last_excess = {2: 2}
    attainer_onset = exact_onset(q, attainer, coefficient_at(q, attainer, model))
    require(final_offset(q, attainer, coefficient_at(q, attainer, model)) == offset,
            (q, model, "attainer"))
    from_affine = activation_cutoff(offset, attainer_onset, affine_onset)
    from_excess = activation_cutoff(offset, attainer_onset,
                                    last_excess=last_excess)
    require(from_affine == from_excess, (q, model, "cutoffs"))
    prefix = ((attainer,) if model == "single_negative"
              else tuple(range(1, from_affine + 1)))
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
    model, offset = certificate["model"], certificate["offset"]
    if model in ("positive", "negative_height"):
        return 2 * m - 1
    if model == "delayed_attainer":
        return (2 * m + offset if m >= certificate["affine_onset"]
                else 2 * m - 1)
    if m >= certificate["affine_onset"]:
        return 2 * m + offset
    return {1: 1, 2: 2}[m]


def active_coefficients(q: int, m: int, model: str,
                        prefix_cutoff: int | None = None) -> dict[int, Fraction]:
    if model == "single_negative":
        types = (2,) if m >= 2 else ()
    else:
        types = tuple(range(1, m + 1))
    if prefix_cutoff is not None:
        types = tuple(d for d in types if d <= prefix_cutoff)
    return {d: coefficient_at(q, d, model) for d in types}


def direct_family_rank(q: int, m: int, model: str,
                       prefix_cutoff: int | None = None) -> int:
    coefficients = active_coefficients(q, m, model, prefix_cutoff)
    r = m
    while not all(ratio(q, m, d, r) >= coefficient
                  for d, coefficient in coefficients.items()):
        r += 1
    return r


def quadratic_offset(d: int) -> int:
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
                            (q, d, "negative height"))
                    negative_height_rows.append({"q": q, "d": d,
                                                 "final_offset": offset,
                                                 "final_height": offset + d})
            for m in AUDIT_M:
                constructed = certified_rank(certificate, m)
                direct = direct_family_rank(q, m, model)
                direct_prefix = direct_family_rank(
                    q, m, model, certificate["cutoff_from_affine_onset"])
                require(direct == direct_prefix == constructed,
                        (q, model, m, direct, direct_prefix, constructed))
                direct_full_checks += 1
                direct_prefix_checks += 1
                constructed_prefix_checks += 1
                active = active_coefficients(q, m, model)
                for d, coefficient in active.items():
                    require(ratio(q, m, d, constructed) >= coefficient,
                            (q, model, m, d, "passage"))
                    active_pass_checks += 1
                    fixed_rank = direct_fixed_rank(q, d, coefficient, m)
                    if fixed_rank > 2 * m + certificate["offset"]:
                        excess_rows.append({"q": q, "model": model, "d": d, "m": m,
                                            "fixed_rank": fixed_rank,
                                            "final_line": 2 * m + certificate["offset"]})
                        scan_last_excess[d] = m
                postonset = m >= certificate["affine_onset"]
                if postonset:
                    require(constructed == 2 * m + certificate["offset"],
                            (q, model, m, "line"))
                    postonset_checks += 1
                else:
                    preonset_rows += 1
                rank_rows.append({
                    "q": q, "model": model, "m": m,
                    "direct_full_rank": direct,
                    "direct_prefix_rank": direct_prefix,
                    "constructed_prefix_rank": direct_prefix,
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
            coefficient = q_power(q, d ** 3)
            offset = final_offset(q, d, coefficient)
            require(offset == quadratic_offset(d), (q, d, offset))
            if d > 1:
                require(quadratic_offset(d) > quadratic_offset(d - 1),
                        (q, d, "unbounded offsets"))
            quadratic_rows.append({"q": q, "d": d, "coefficient": str(coefficient),
                                   "final_offset": offset})

    require(len(certificates) == 7 and len(rank_rows) == 56, "model totals")
    require(len(excess_rows) == 2 and len(negative_height_rows) == 14,
            "activation totals")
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


def canonical_sha256(value: object) -> str:
    raw = json.dumps(value, ensure_ascii=False, sort_keys=True,
                     separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.gaussian.activation-criterion.witness.v1",
            "schema")
    require(payload["round"] == 35 and
            payload["claim_ids"] == ["B01-T110", "B01-T111"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "commit")
    require(payload["result"] == build_model_audit(), "independent replay")
    return {"status": "verified", "round": 35,
            "claim_ids": payload["claim_ids"], "witness": str(path),
            "result_sha256": canonical_sha256(payload["result"]),
            "independent": "stdlib Gaussian Pascal recurrence; no project import"}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    require(args.audit_json + args.verify == 1, "choose exactly one operation")
    if args.audit_json:
        print(json.dumps(audit_payload(), ensure_ascii=False,
                         indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness),
                         ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
