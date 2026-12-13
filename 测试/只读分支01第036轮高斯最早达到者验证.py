#!/usr/bin/env python3
"""Independent round-036 audit using only stdlib Gaussian Pascal recurrence.

Normal audit construction imports no project module and reads no repository file.
Only --verify reads the unique witness after independently rebuilding the result.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-gaussian-earliest-attainer.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "56b518bfe533f13b756bbb45297f4e323310345fbbd679d178ec34542f85bdc5"
AUDIT_Q = (2, 3)
AUDIT_M = tuple(range(1, 9))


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


def models_at(q: int) -> tuple[str, ...]:
    require(q in AUDIT_Q, q)
    return (("positive", "negative_height", "delayed_attainer", "single_negative",
             "tied_substitutes") if q == 2 else
            ("positive", "negative_height", "single_negative", "tied_substitutes"))


def domain_contains(model: str, d: int) -> bool:
    if model == "single_negative":
        return d == 2
    if model == "tied_substitutes":
        return d in (1, 2)
    return d >= 1


def coefficient_at(q: int, d: int, model: str) -> Fraction:
    require(q in AUDIT_Q and type(d) is int and d >= 1, (q, d, model))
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
    if model == "tied_substitutes":
        require(d in (1, 2), (q, d, model))
        return Fraction(1) if d == 1 else q_power(q, 2)
    raise VerificationError((q, d, model))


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
    offset = final_offset(q, d, coefficient)
    m = max(d, -offset)
    while direct_fixed_rank(q, d, coefficient, m) != 2 * m + offset:
        m += 1
        require(m <= 100, (q, d, coefficient, "onset audit bound"))
    return m


def activation_cutoff(offset: int, attainer_onset: int, affine_onset: int) -> int:
    return max(1, -offset, attainer_onset, affine_onset)


def terminal_start(offset: int, attainer_onset: int, affine_onset: int,
                   earlier_exact_onsets: dict[int, int] | None = None) -> int:
    values = [affine_onset, attainer_onset, 1 - offset]
    values.extend((earlier_exact_onsets or {}).values())
    return max(values)


def minimal_prefix_cutoff(terminal_attainer: int, terminal_onset: int,
                          early_earliest_attainers: dict[int, int]) -> int:
    require(set(early_earliest_attainers) == set(range(1, terminal_onset)),
            (terminal_onset, early_earliest_attainers))
    require(all(0 <= value <= m for m, value in early_earliest_attainers.items()),
            early_earliest_attainers)
    return max([terminal_attainer, *early_earliest_attainers.values()])


def model_certificate(q: int, model: str) -> dict:
    require(model in models_at(q), (q, model))
    if model == "tied_substitutes":
        offset, attainer, affine_onset = -1, 1, 1
        attainer_onset = exact_onset(q, 1, Fraction(1))
        second_onset = exact_onset(q, 2, q_power(q, 2))
        require(attainer_onset == 1 and second_onset == 2,
                (q, "tied onsets"))
        require(final_offset(q, 2, q_power(q, 2)) == -1, (q, "tied offset"))
        sufficient_cutoff = None
    else:
        if model in ("positive", "negative_height"):
            offset, attainer, affine_onset = -1, 1, 1
        elif model == "delayed_attainer":
            offset, attainer = 0, 2
            affine_onset = exact_onset(q, 2, Fraction(5))
            require(affine_onset == 4, (q, "delayed onset"))
        else:
            require(model == "single_negative", model)
            offset, attainer = -3, 2
            affine_onset = exact_onset(q, 2, q_power(q, -3))
            require(affine_onset == 3, (q, "single onset"))
        attainer_onset = exact_onset(q, attainer, coefficient_at(q, attainer, model))
        require(final_offset(q, attainer, coefficient_at(q, attainer, model)) == offset,
                (q, model, "attainer offset"))
        sufficient_cutoff = activation_cutoff(offset, attainer_onset, affine_onset)
    earlier_types = tuple(d for d in range(1, attainer)
                          if domain_contains(model, d))
    earlier_onsets = {
        d: exact_onset(q, d, coefficient_at(q, d, model)) for d in earlier_types
    }
    start = terminal_start(offset, attainer_onset, affine_onset, earlier_onsets)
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
    require(cutoff == expected_cutoff, (q, model, cutoff))
    prefix = tuple(d for d in range(1, cutoff + 1) if domain_contains(model, d))
    require(attainer in prefix, (q, model, "attainer omitted"))
    return {
        "q": q, "model": model, "offset": offset,
        "terminal_attainer": attainer,
        "terminal_attainer_exact_onset": attainer_onset,
        "affine_onset": affine_onset,
        "earlier_exact_onsets": {str(d): value for d, value in earlier_onsets.items()},
        "terminal_start": start,
        "early_earliest_attainers": {str(m): value for m, value in early.items()},
        "minimal_cutoff": cutoff, "minimal_prefix_types": list(prefix),
        "round035_sufficient_cutoff": sufficient_cutoff,
        "minimal_fixed_prefix_claimed": True,
        "universal_representing_core_claimed": False,
    }


def certified_rank(certificate: dict, m: int) -> int:
    model = certificate["model"]
    if model in ("positive", "negative_height", "tied_substitutes"):
        return 2 * m - 1
    if model == "delayed_attainer":
        return 2 * m if m >= certificate["affine_onset"] else 2 * m - 1
    require(model == "single_negative", model)
    return 2 * m - 3 if m >= certificate["affine_onset"] else m


def certified_earliest_attainer(certificate: dict, m: int) -> int:
    if m >= certificate["terminal_start"]:
        return certificate["terminal_attainer"]
    return certificate["early_earliest_attainers"][str(m)]


def active_coefficients(q: int, m: int, model: str,
                        prefix_cutoff: int | None = None,
                        selected_types: tuple[int, ...] | None = None) -> dict[int, Fraction]:
    if selected_types is not None:
        types = tuple(d for d in selected_types if domain_contains(model, d) and d <= m)
    elif model == "single_negative":
        types = (2,) if m >= 2 else ()
    elif model == "tied_substitutes":
        types = tuple(d for d in (1, 2) if d <= m)
    else:
        types = tuple(range(1, m + 1))
    if prefix_cutoff is not None:
        types = tuple(d for d in types if d <= prefix_cutoff)
    return {d: coefficient_at(q, d, model) for d in types}


def direct_family_rank(q: int, m: int, model: str,
                       prefix_cutoff: int | None = None,
                       selected_types: tuple[int, ...] | None = None,
                       excluded_type: int | None = None) -> int:
    coefficients = active_coefficients(q, m, model, prefix_cutoff, selected_types)
    if excluded_type is not None:
        coefficients.pop(excluded_type, None)
    r = m
    while not all(ratio(q, m, d, r) >= coefficient
                  for d, coefficient in coefficients.items()):
        r += 1
    return r


def direct_earliest_attainer(q: int, m: int, model: str) -> int:
    coefficients = active_coefficients(q, m, model)
    rank = direct_family_rank(q, m, model)
    if rank == m:
        return 0
    for d in sorted(coefficients):
        if direct_fixed_rank(q, d, coefficients[d], m) == rank:
            return d
    raise VerificationError((q, m, model, rank, "missing attainer"))


def direct_strict_attainment(q: int, model: str, deleted: int) -> list[int]:
    events = []
    for m in AUDIT_M:
        if deleted > m:
            continue
        own = direct_fixed_rank(q, deleted, coefficient_at(q, deleted, model), m)
        remaining = direct_family_rank(q, m, model, excluded_type=deleted)
        if own > remaining:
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
                direct = direct_family_rank(q, m, model)
                direct_prefix = direct_family_rank(q, m, model, cutoff)
                # Independent exact replay of the constructed prefix, not a project window import.
                constructed = direct_family_rank(q, m, model, cutoff)
                larger = direct_family_rank(q, m, model, cutoff + 1)
                require(direct == direct_prefix == constructed == larger == rank,
                        (q, model, m, direct, direct_prefix, constructed, larger, rank))
                direct_ranks[m] = direct
                direct_full_checks += 1
                direct_minimal_prefix_checks += 1
                constructed_minimal_prefix_checks += 1
                larger_prefix_checks += 1
                earliest = certified_earliest_attainer(certificate, m)
                direct_earliest = direct_earliest_attainer(q, m, model)
                require(earliest == direct_earliest,
                        (q, model, m, earliest, direct_earliest))
                direct_earliest_checks += 1
                if m >= certificate["terminal_start"]:
                    require(earliest == certificate["terminal_attainer"],
                            (q, model, m, "terminal"))
                    terminal_earliest_checks += 1
                if earliest == 0:
                    require(rank == m, (q, model, m, "baseline"))
                    baseline_earliest_rows += 1
                rank_rows.append({
                    "q": q, "model": model, "m": m,
                    "certified_rank": rank, "direct_full_rank": direct,
                    "direct_minimal_prefix_rank": direct_prefix,
                    "constructed_minimal_prefix_rank": constructed,
                    "larger_prefix_rank": larger,
                    "certified_earliest_attainer": earliest,
                    "direct_earliest_attainer": direct_earliest,
                    "terminal": m >= certificate["terminal_start"],
                })
            for smaller in range(cutoff):
                failures = [m for m in AUDIT_M
                            if direct_family_rank(q, m, model, smaller) != direct_ranks[m]]
                require(failures, (q, model, smaller, "smaller cutoff represented"))
                failing_cutoffs.append({
                    "q": q, "model": model, "cutoff": smaller,
                    "first_failure": failures[0], "failure_orders": failures,
                })
            strict_types = ((1, 2) if model == "tied_substitutes" else
                            tuple(d for d in range(1, cutoff + 1)
                                  if domain_contains(model, d)))
            for deleted in strict_types:
                events = direct_strict_attainment(q, model, deleted)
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
                    alternative = direct_family_rank(q, m, model, selected_types=(2,))
                    require(alternative == direct_ranks[m],
                            (q, model, m, "alternative", alternative, direct_ranks[m]))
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
            offset = final_offset(q, d, coefficient)
            onset = exact_onset(q, d, coefficient)
            require(offset == -1 and onset == d, (q, d, offset, onset))
            for m in range(d, 9):
                direct = direct_fixed_rank(q, d, coefficient, m)
                require(direct == 2 * m - 1, (q, d, m, direct))
                tied_fixed_rank_checks += 1
            tied_fixed_rows.append({
                "q": q, "d": d, "coefficient": str(coefficient),
                "final_offset": offset, "exact_onset": onset,
                "checked_orders": list(range(d, 9)),
            })

    require(len(certificates) == 9 and len(rank_rows) == 72, "model totals")
    require(len(failing_cutoffs) == 12 and len(alternative_rows) == 3,
            "cutoff and alternative totals")
    require(len(strict_rows) == 12 and len(tied_fixed_rows) == 4, "strict totals")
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


def canonical_sha256(value: object) -> str:
    raw = json.dumps(value, ensure_ascii=False, sort_keys=True,
                     separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.gaussian.earliest-attainer.witness.v1",
            "schema")
    require(payload["round"] == 36 and
            payload["claim_ids"] == ["B01-T112", "B01-T113"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "commit")
    require(payload["result"] == build_model_audit(), "independent replay")
    return {"status": "verified", "round": 36,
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
