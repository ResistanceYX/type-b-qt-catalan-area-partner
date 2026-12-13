#!/usr/bin/env python3
"""Independent round-032 verifier: q-Pascal and uniform finite prefixes."""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证/运输/branch01-gaussian-uniform-prefix.json"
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


def require(condition: bool, message: object) -> None:
    if not condition:
        raise AssertionError(message)


def q_power(q: int, exponent: int) -> Fraction:
    return Fraction(q ** exponent) if exponent >= 0 else Fraction(1, q ** (-exponent))


@lru_cache(maxsize=None)
def q_binomial(q: int, n: int, k: int) -> Fraction:
    """Independent q-Pascal recurrence, with no project import."""
    require(type(q) is int and q >= 2 and n >= 0, (q, n))
    if k < 0 or k > n:
        return Fraction(0)
    if k == 0 or k == n:
        return Fraction(1)
    return q_binomial(q, n - 1, k - 1) + q ** k * q_binomial(q, n - 1, k)


def ratio(q: int, m: int, d: int, u: int) -> Fraction:
    require(m >= d and m + u >= 0, (q, m, d, u, "inadmissible"))
    r = 2 * m + u
    return q_binomial(q, r, m) / q_binomial(q, r, m - d)


def ceil_fraction(value: Fraction) -> int:
    return -((-value.numerator) // value.denominator)


def ceil_log_q(a: Fraction, q: int) -> int:
    if a == 1:
        return 0
    if a > 1:
        exponent, value = 0, Fraction(1)
        while value < a:
            value *= q
            exponent += 1
        return exponent
    exponent, value = 0, Fraction(1)
    while value / q >= a:
        value /= q
        exponent -= 1
    return exponent


def onset_data(q: int, d: int, a: Fraction) -> dict:
    exponent = ceil_log_q(a, q)
    base_offset = ceil_fraction(Fraction(exponent - d * d, d))
    height = base_offset + d
    critical = q_power(q, d * height) == a
    final_offset = base_offset + int(critical and height < 0)
    height = final_offset + d
    start = max(d, -final_offset)
    onset = start
    lower = list(range(1 - d, final_offset)) if height > 0 else []
    if height < 0:
        while ratio(q, onset, d, final_offset) < a:
            onset += 1
    elif height > 0:
        while any(ratio(q, onset, d, u) >= a for u in lower):
            onset += 1
    return {"eventual_offset": final_offset, "admissible_start": start,
            "exact_onset": onset}


def mode_data(q: int, d: int, a: Fraction, u: int) -> dict:
    start = max(d, -u)
    height = u + d
    limiting = q_power(q, d * height)
    if height > 0:
        if limiting >= a:
            return {"offset": u, "mode": "always", "start": start,
                    "threshold": start}
        if ratio(q, start, d, u) < a:
            return {"offset": u, "mode": "never", "start": start,
                    "threshold": start - 1}
        last = start
        while ratio(q, last + 1, d, u) >= a:
            last += 1
        return {"offset": u, "mode": "initial", "start": start,
                "threshold": last}
    if height == 0:
        if a <= 1:
            return {"offset": u, "mode": "always", "start": start,
                    "threshold": start}
        return {"offset": u, "mode": "never", "start": start,
                "threshold": start - 1}
    if limiting <= a:
        return {"offset": u, "mode": "never", "start": start,
                "threshold": start - 1}
    first = start
    while ratio(q, first, d, u) < a:
        first += 1
    return {"offset": u, "mode": "final", "start": start, "threshold": first}


def mode_passes(mode: dict, m: int) -> bool:
    if m < mode["start"] or mode["mode"] == "never":
        return False
    if mode["mode"] == "always":
        return True
    if mode["mode"] == "initial":
        return m <= mode["threshold"]
    require(mode["mode"] == "final", mode)
    return m >= mode["threshold"]


@lru_cache(maxsize=None)
def window_data(q: int, d: int, a: Fraction) -> dict:
    final = onset_data(q, d, a)
    exponent = ceil_log_q(a, q)
    height_zero = max(1, ceil_fraction(Fraction(exponent, d)))
    upper = height_zero - d
    lower = min(final["eventual_offset"], 1 - d)
    modes = [mode_data(q, d, a, u) for u in range(lower, upper + 1)]
    require(modes[-1]["mode"] == "always", (q, d, a, "upper"))
    return {"lower": lower, "upper": upper, "modes": modes}


def window_rank(q: int, d: int, a: Fraction, m: int) -> int:
    return 2 * m + min(mode["offset"] for mode in window_data(q, d, a)["modes"]
                       if mode_passes(mode, m))


def direct_fixed_rank(q: int, d: int, a: Fraction, m: int) -> int:
    r = m
    while not a * q_binomial(q, r, m - d) <= q_binomial(q, r, m):
        r += 1
    return r


def direct_family_rank(active: dict[int, Fraction], q: int, m: int) -> int:
    r = m
    while not all(a * q_binomial(q, r, m - d) <= q_binomial(q, r, m)
                  for d, a in active.items()):
        r += 1
    return r


def family_window_rank(active: dict[int, Fraction], q: int, m: int) -> int:
    if not active:
        return m
    return max(window_rank(q, d, active[d], m) for d in sorted(active))


def family_q(model: str) -> int:
    return 3 if model == "noncritical_geometric" else 2


def family_member(model: str, excluded: tuple[int, ...], d: int) -> bool:
    if model == "subcritical_even":
        return d % 2 == 0
    if model == "early_counterexample":
        return True
    return d not in excluded


def coefficient(model: str, variant: str, d: int) -> Fraction:
    if model == "subcritical_even":
        return Fraction(1, 2) ** d / (d + 1)
    if model == "early_counterexample":
        return Fraction(3) if d == 1 else Fraction(1)
    if model == "unit_infinite":
        return Fraction(1)
    if model == "negative_critical_infinite":
        return Fraction(1, 4) if d == 1 else Fraction(1)
    if model == "noncritical_geometric":
        return Fraction(3, 2) ** d
    require(model == "root_change_infinite", model)
    if variant == "new" and d == 1:
        return Fraction(1, 4)
    if variant == "new" and d == 2:
        return Fraction(8)
    if variant == "new" and d == 4:
        return Fraction(1, 5)
    if d == 1:
        return Fraction(16)
    return Fraction(2) ** d / (d + 1)


def spec_id(model: str, variant: str, excluded: tuple[int, ...]) -> str:
    suffix = ":excluded-" + "-".join(map(str, excluded)) if excluded else ""
    return f"{model}:{variant}{suffix}"


def prefix_certificate(model: str, variant: str, excluded: tuple[int, ...],
                       beta: Fraction) -> dict:
    q = family_q(model)
    e = 1
    while not family_member(model, excluded, e):
        e += 1
    c = max(1, ceil_log_q(beta, q))
    lower_e = window_data(q, e, coefficient(model, variant, e))["lower"]
    k = c - lower_e
    prefix = tuple(d for d in range(1, k + 1)
                   if family_member(model, excluded, d))
    require(e <= k and prefix and prefix[0] == e, (model, "prefix closure"))
    for d in prefix:
        require(coefficient(model, variant, d) <= beta ** d,
                ("prefix envelope", model, d))
    return {
        "q": q, "beta": str(beta), "earliest_type": e, "root_ceiling": c,
        "earliest_lower_offset": lower_e, "cutoff": k,
        "prefix_types": list(prefix),
        "prefix_coefficients": {str(d): str(coefficient(model, variant, d))
                                for d in prefix},
        "m_independent": True,
    }


def full_active(model: str, variant: str, excluded: tuple[int, ...],
                m: int) -> dict[int, Fraction]:
    return {d: coefficient(model, variant, d) for d in range(1, m + 1)
            if family_member(model, excluded, d)}


def build_audit() -> dict:
    certificates = {}
    rows = []
    rank_checks = prefix_fixed_checks = empty_prefix_checks = 0
    removed_type_checks = strict_dominance_checks = envelope_audit_checks = 0
    early_counterexample_checks = 0
    for model, variant, excluded, beta in FAMILY_SPECS:
        name = spec_id(model, variant, excluded)
        q = family_q(model)
        certificate = prefix_certificate(model, variant, excluded, beta)
        certificates[name] = certificate
        for d in range(1, max(max(M_VALUES), certificate["cutoff"] + 4) + 1):
            if family_member(model, excluded, d):
                require(coefficient(model, variant, d) <= beta ** d,
                        ("finite envelope audit", name, d))
                envelope_audit_checks += 1

        for m in M_VALUES:
            full = full_active(model, variant, excluded, m)
            direct = direct_family_rank(full, q, m)
            growing = family_window_rank(full, q, m)
            prefix_types = [d for d in certificate["prefix_types"] if d <= m]
            prefix_coefficients = {d: full[d] for d in prefix_types}
            prefix = family_window_rank(prefix_coefficients, q, m)
            require(direct == growing == prefix,
                    ("uniform prefix rank", name, m))
            removed = [d for d in sorted(full) if d > certificate["cutoff"]]
            prefix_ranks = {str(d): window_rank(q, d, full[d], m)
                            for d in prefix_types}
            if prefix_types:
                require(prefix == max(prefix_ranks.values()),
                        ("prefix maximum", name, m))
            else:
                require(prefix == m and not full, ("empty prefix", name, m))
                empty_prefix_checks += 1
            gaps = {}
            if removed:
                e = certificate["earliest_type"]
                earliest_rank = window_rank(q, e, coefficient(model, variant, e), m)
                for d in removed:
                    tail_rank = window_rank(q, d, full[d], m)
                    require(tail_rank < earliest_rank,
                            ("strict high-type dominance", name, m, d))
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


def canonical_json(value: object) -> str:
    return json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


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


def verify(path: Path) -> dict:
    text = path.read_text(encoding="utf-8")
    witness = json.loads(text)
    require(witness["round"] == 32 and witness["theorem_ids"] == ["B01-T106"],
            "identity")
    require(witness["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(witness["source_sha256"] == source_hashes(), "source hashes")
    require(witness["model_audit"] == build_audit(), "independent audit")
    require(witness["theorem_status"] == theorem_status(), "theorem status")
    require(witness["scope"][
        "arbitrary_nonempty_type_set_with_finite_geometric_envelope"] is True,
        "finite-root scope")
    require(witness["scope"]["all_positive_integer_m"] is True,
            "all-small-m scope")
    require(canonical_json(witness) == text, "canonical witness")
    return witness


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    args = parser.parse_args()
    if args.json:
        print(canonical_json(build_audit()), end="")
        return
    audit = verify(args.witness)["model_audit"] if args.verify else build_audit()
    print("Independent Gaussian uniform-prefix audit passed:",
          f"{audit['uniform_prefix_rank_checks']} family ranks,",
          f"{audit['strict_high_type_dominance_checks']} strict tail dominances,",
          f"{audit['empty_prefix_checks']} empty prefixes,",
          f"{audit['violations']} violations")


if __name__ == "__main__":
    main()
