#!/usr/bin/env python3
"""Independent round-034 replay using q-Pascal, not project imports.

Normal audit execution reads no repository file.  Only --verify reads the
frozen witness selected by the caller.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证/运输/branch01-gaussian-infinite-root-boundary.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "85c8d7a88c4fc57284024abe7a6c1679c795bd640598f2b3d5d0796f7f1846cc"
POSITIVE_Q = (2, 3, 5)
QUADRATIC_Q = (2, 3)
POSITIVE_M = tuple(range(1, 13))
QUADRATIC_M = tuple(range(1, 11))
J = 8


def require(condition, message) -> None:
    if not condition:
        raise RuntimeError(message)


def ceiling(value: Fraction) -> int:
    return -((-value.numerator) // value.denominator)


def power(q: int, exponent: int) -> Fraction:
    return Fraction(q ** exponent) if exponent >= 0 else Fraction(1, q ** (-exponent))


def integer_log(value: Fraction, q: int) -> int:
    require(value > 0, value)
    e = 0
    while power(q, e) < value:
        e += 1
    while power(q, e - 1) >= value:
        e -= 1
    return e


@lru_cache(maxsize=None)
def pochhammer_lower(q: int) -> Fraction:
    initial = Fraction(1)
    for j in range(1, J + 1):
        initial *= Fraction(q ** j - 1, q ** j)
    tail = Fraction((q - 1) * q ** J - 1, (q - 1) * q ** J)
    require(0 < initial < 1 and 0 < tail < 1, q)
    return initial * tail


@lru_cache(maxsize=None)
def gaussian(q: int, n: int, k: int) -> int:
    """Integer q-Pascal recurrence: G(n,k)=G(n-1,k-1)+q^k G(n-1,k)."""
    require(type(q) is int and q >= 2 and type(n) is int and n >= 0 and
            type(k) is int, (q, n, k))
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n - 1, k - 1) + q ** k * gaussian(q, n - 1, k)


def dominates(a: Fraction, q: int, m: int, d: int, r: int) -> bool:
    require(type(a) is Fraction and a > 0 and 1 <= d <= m <= r, (a, q, m, d, r))
    return (a.numerator * gaussian(q, r, m - d) <=
            a.denominator * gaussian(q, r, m))


def fixed_rank(a: Fraction, q: int, m: int, d: int) -> int:
    r = m
    while not dominates(a, q, m, d, r):
        r += 1
    return r


def family_rank(a: dict[int, Fraction], q: int, m: int) -> int:
    require(all(1 <= d <= m and value > 0 for d, value in a.items()), (q, m))
    r = m
    while not all(dominates(a[d], q, m, d, r) for d in a):
        r += 1
    return r


def ratio(q: int, m: int, d: int, r: int) -> Fraction:
    require(1 <= d <= m <= r, (q, m, d, r))
    return Fraction(gaussian(q, r, m), gaussian(q, r, m - d))


def margin(q: int) -> int:
    gamma = pochhammer_lower(q)
    n = integer_log(1 / gamma, q)
    if gamma * power(q, n) <= 1:
        n += 1
    require(gamma * power(q, n) > 1, (q, n))
    return n


def positive_coefficient(q: int, d: int, n: int) -> Fraction:
    require(d >= 1, d)
    return Fraction(1) if d == 1 else power(q, d * (d - 1) - n)


def quadratic_coefficient(q: int, d: int) -> Fraction:
    require(d >= 1, d)
    return power(q, d ** 3)


def positive_rank(q: int, m: int) -> int:
    require(q >= 2 and m >= 1, (q, m))
    return 2 * m - 1


def quadratic_rank(q: int, m: int) -> int:
    require(q >= 2 and m >= margin(q), (q, m))
    return m * m + m


def excess(m: int, d: int) -> int:
    require(m >= 2 and 1 <= d < m, (m, d))
    return d * (m * m - m) + d * d - d ** 3


def direct_rank(q: int, m: int, model: str) -> int:
    n = margin(q)
    if model == "positive":
        coefficients = {d: positive_coefficient(q, d, n)
                        for d in range(1, m + 1)}
    else:
        require(model == "quadratic", model)
        coefficients = {d: quadratic_coefficient(q, d) for d in range(1, m + 1)}
    return family_rank(coefficients, q, m)


def root_replays(q: int, n: int) -> dict:
    degrees = (2, 3, 4, 6, 8)
    positive = [Fraction(d * (d - 1) - n, d) for d in degrees]
    quadratic = [Fraction(d * d) for d in degrees]
    require(all(positive[index + 1] > positive[index]
                for index in range(len(positive) - 1)), q)
    require(all(value > 0 for value in quadratic), q)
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
        n = margin(q)
        gamma = pochhammer_lower(q)
        model_certificates[str(q)] = {
            "positive_margin": n, "product_lower_bound": str(gamma),
            "strict_margin_value": str(gamma * power(q, n)),
            "root_replays": root_replays(q, n),
        }
        for m in POSITIVE_M:
            constructed = positive_rank(q, m)
            first_prefix = fixed_rank(Fraction(1), q, m, 1)
            require(first_prefix == constructed, (q, m, "one-type prefix"))
            positive_prefix_checks += 1
            for d in range(1, m + 1):
                coefficient = positive_coefficient(q, d, n)
                require(ratio(q, m, d, constructed) >= coefficient,
                        (q, m, d, "positive passing rank"))
                positive_pass_checks += 1
                if d >= 2:
                    require(gamma * power(q, d * (d - 1)) >= coefficient,
                            (q, m, d, "positive product proof"))
            direct = direct_rank(q, m, "positive")
            require(direct == constructed, (q, m, direct, constructed))
            positive_direct_checks += 1
            positive_rows.append({"q": q, "m": m, "margin": n,
                                  "constructed_rank": constructed,
                                  "single_type_prefix_rank": first_prefix,
                                  "direct_rank": direct})

    for q in QUADRATIC_Q:
        n = margin(q)
        gamma = pochhammer_lower(q)
        require(n == (2 if q == 2 else 1), (q, "quadratic margin"))
        for m in QUADRATIC_M:
            direct = direct_rank(q, m, "quadratic")
            quadratic_direct_checks += 1
            certified = m >= n
            constructed = quadratic_rank(q, m) if certified else None
            previous_ratio = None
            if not certified:
                preonset_rows += 1
            else:
                r = m * m + m
                latest = quadratic_coefficient(q, m)
                latest_ratio = ratio(q, m, m, r)
                previous_ratio = ratio(q, m, m, r - 1)
                require(latest_ratio > latest, (q, m, "critical latest pass"))
                require(previous_ratio < latest, (q, m, "previous latest failure"))
                require(power(q, m ** 3 - m) / gamma < latest,
                        (q, m, "previous upper-envelope proof"))
                quadratic_previous_checks += 1
                for d in range(1, m + 1):
                    coefficient = quadratic_coefficient(q, d)
                    require(ratio(q, m, d, r) >= coefficient,
                            (q, m, d, "quadratic passing rank"))
                    quadratic_pass_checks += 1
                    if d < m:
                        surplus = excess(m, d)
                        require(surplus >= m, (q, m, d, "excess below margin"))
                        require(gamma * power(q, surplus) > 1,
                                (q, m, d, "strict excess margin"))
                        quadratic_margin_checks += 1
                require(direct == constructed, (q, m, direct, constructed))
                quadratic_formula_checks += 1
            quadratic_rows.append({"q": q, "m": m, "margin": n,
                                   "certified": certified,
                                   "constructed_rank": constructed,
                                   "direct_rank": direct,
                                   "latest_previous_ratio": str(previous_ratio)
                                   if previous_ratio is not None else None})

        n = 8
        full_rank = quadratic_rank(q, n)
        for size in range(1, 5):
            for subset in itertools.combinations((1, 2, 3, 4), size):
                prefix_rank = max(fixed_rank(quadratic_coefficient(q, d), q, n, d)
                                  for d in subset)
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


def canonical_sha256(value: object) -> str:
    raw = json.dumps(value, ensure_ascii=False, sort_keys=True,
                     separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def path_label(path: Path) -> str:
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] ==
            "typeb.branch01.gaussian.infinite-root-boundary.witness.v1", "schema")
    require(payload["claim_ids"] == ["B01-T108", "B01-T109"] and
            payload["round"] == 34, "ownership")
    require(payload["previous_round_witness_sha256"] ==
            PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_model_audit(), "independent witness replay")
    return {"status": "verified", "round": 34,
            "claim_ids": payload["claim_ids"], "witness": path_label(path),
            "result_sha256": canonical_sha256(payload["result"]),
            "counts": {key: value for key, value in payload["result"].items()
                       if key.endswith("checks") or key.endswith("obstructions")}}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    args = parser.parse_args()
    require(args.verify + args.audit_json == 1, "choose exactly one operation")
    if args.audit_json:
        payload = {"schema": "typeb.branch01.gaussian.infinite-root-boundary.audit.v1",
                   "round": 34, "result": build_model_audit()}
        print(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness),
                         ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
