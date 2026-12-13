#!/usr/bin/env python3
"""Independent round-031 verifier: stdlib q-Pascal and active maxima."""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证/运输/branch01-gaussian-active-window.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "494150db07d5c8765df448dfe9653fd3886fe772371968f3c25fc70dea6911c2"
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


def family_active(model: str, variant: str, excluded: tuple[int, ...],
                  m: int) -> tuple[int, dict[int, Fraction], str]:
    if model in CUSTOM_FAMILIES:
        require(variant == "old" and excluded == (), (model, variant, excluded))
        active = {}
        for d in range(1, m + 1):
            member = (model == "unbounded_root"
                      or model == "odd_unbounded_root" and d % 2 == 1
                      or model == "high_type_unbounded_root" and d >= 5)
            if member:
                active[d] = Fraction(2 ** (d * d))
        return 2, active, "unbounded"

    require((model, variant, excluded) in EXISTING_FAMILIES,
            (model, variant, excluded))
    if model in ("unit_infinite", "negative_critical_infinite"):
        q = 2
    elif model == "noncritical_geometric":
        q = 3
    else:
        require(model == "root_change_infinite", model)
        q = 2
    active = {}
    for d in range(1, m + 1):
        if d in excluded:
            continue
        if model == "unit_infinite":
            a = Fraction(1)
        elif model == "negative_critical_infinite":
            a = Fraction(1, 4) if d == 1 else Fraction(1)
        elif model == "noncritical_geometric":
            a = Fraction(3, 2) ** d
        else:
            if variant == "new" and d == 1:
                a = Fraction(1, 4)
            elif variant == "new" and d == 2:
                a = Fraction(8)
            elif variant == "new" and d == 4:
                a = Fraction(1, 5)
            elif d == 1:
                a = Fraction(16)
            else:
                a = Fraction(2) ** d / (d + 1)
        active[d] = a
    return q, active, "finite"


def build_audit() -> dict:
    specifications = [(*item, EXISTING_M_VALUES) for item in EXISTING_FAMILIES]
    specifications += [(name, "old", (), CUSTOM_M_VALUES)
                       for name in CUSTOM_FAMILIES]
    rows = []
    rank_checks = fixed_type_checks = membership_queries = 0
    empty_active_checks = infinite_root_checks = delayed_active_checks = 0
    for model, variant, excluded, m_values in specifications:
        for m in m_values:
            q, active, root_envelope = family_active(model, variant, excluded, m)
            constructed = family_window_rank(active, q, m)
            direct = direct_family_rank(active, q, m)
            require(constructed == direct,
                    ("active family rank", model, variant, excluded, m))
            fixed_ranks = {}
            fixed_offsets = {}
            for d in sorted(active):
                fixed = window_rank(q, d, active[d], m)
                fixed_direct = direct_fixed_rank(q, d, active[d], m)
                require(fixed == fixed_direct,
                        ("active fixed rank", model, m, d))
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

    old_rows = {row["m"]: row for row in rows if row["model"] == "unit_infinite"}
    new_rows = {row["m"]: row for row in rows if row["model"] == "unbounded_root"}
    modification_rows = []
    for m in CUSTOM_M_VALUES:
        old, new = old_rows[m], new_rows[m]
        require(old["active_types"] == new["active_types"],
                ("modification domain", m))
        direct_difference = new["direct_rank"] - old["direct_rank"]
        window_difference = new["active_window_rank"] - old["active_window_rank"]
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


def canonical_json(value: object) -> str:
    return json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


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


def verify(path: Path) -> dict:
    text = path.read_text(encoding="utf-8")
    witness = json.loads(text)
    require(witness["round"] == 31 and witness["theorem_ids"] == ["B01-T105"],
            "identity")
    require(witness["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(witness["source_sha256"] == source_hashes(), "source hashes")
    require(witness["model_audit"] == build_audit(), "independent audit")
    require(witness["theorem_status"] == theorem_status(), "theorem status")
    require(witness["scope"]["finite_root_envelope_required"] is False,
            "root-free scope")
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
    print("Independent Gaussian active-window audit passed:",
          f"{audit['arbitrary_family_rank_checks']} family ranks,",
          f"{audit['active_fixed_type_rank_checks']} active fixed ranks,",
          f"{audit['infinite_root_rank_checks']} infinite-root ranks,",
          f"{audit['infinite_coefficient_replacement_pairs']} replacement pairs,",
          f"{audit['violations']} violations")


if __name__ == "__main__":
    main()
