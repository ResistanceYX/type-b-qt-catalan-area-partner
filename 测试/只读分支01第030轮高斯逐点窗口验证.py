#!/usr/bin/env python3
"""Independent round-030 verifier: stdlib q-Pascal, no project imports."""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证/运输/branch01-gaussian-pointwise-window.json"
FIXED_MODELS = {
    "positive_transient": (2, 1, Fraction(3)),
    "positive_critical": (2, 1, Fraction(2)),
    "zero_critical": (2, 1, Fraction(1)),
    "negative_transient": (2, 1, Fraction(9, 20)),
    "negative_critical": (2, 1, Fraction(1, 4)),
    "higher_dimensional_transient": (2, 2, Fraction(17)),
}
FAMILY_MODELS = (
    ("negative_critical", "old"), ("zero_critical", "old"),
    ("positive_critical", "old"), ("noncritical_finite", "old"),
    ("mixed_modification", "old"), ("mixed_modification", "new"),
)
FAMILY_M_VALUES = tuple(range(1, 9)) + (12,)


def require(condition: bool, message: object) -> None:
    if not condition:
        raise AssertionError(message)


def q_power(q: int, exponent: int) -> Fraction:
    if exponent >= 0:
        return Fraction(q ** exponent)
    return Fraction(1, q ** (-exponent))


@lru_cache(maxsize=None)
def q_binomial(q: int, n: int, k: int) -> Fraction:
    """Independent q-Pascal recurrence, not the main product formula."""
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
    return {"base_offset": base_offset, "eventual_offset": final_offset,
            "critical_height": height, "admissible_start": start,
            "exact_onset": onset, "lower_transient_offsets": lower}


def mode_data(q: int, d: int, a: Fraction, u: int) -> dict:
    start = max(d, -u)
    height = u + d
    limiting = q_power(q, d * height)
    common = {"offset": u, "start": start, "height": height,
              "limit": str(limiting)}
    if height > 0:
        if limiting >= a:
            return {**common, "mode": "always", "threshold": start}
        if ratio(q, start, d, u) < a:
            return {**common, "mode": "never", "threshold": start - 1}
        last = start
        while ratio(q, last + 1, d, u) >= a:
            last += 1
        return {**common, "mode": "initial", "threshold": last}
    if height == 0:
        if a <= 1:
            return {**common, "mode": "always", "threshold": start}
        return {**common, "mode": "never", "threshold": start - 1}
    if limiting <= a:
        return {**common, "mode": "never", "threshold": start - 1}
    first = start
    while ratio(q, first, d, u) < a:
        first += 1
    return {**common, "mode": "final", "threshold": first}


def mode_passes(mode: dict, m: int) -> bool:
    if m < mode["start"] or mode["mode"] == "never":
        return False
    if mode["mode"] == "always":
        return True
    if mode["mode"] == "initial":
        return m <= mode["threshold"]
    require(mode["mode"] == "final", mode)
    return m >= mode["threshold"]


def window_data(q: int, d: int, a: Fraction) -> dict:
    final = onset_data(q, d, a)
    exponent = ceil_log_q(a, q)
    height_zero = max(1, ceil_fraction(Fraction(exponent, d)))
    upper = height_zero - d
    lower = min(final["eventual_offset"], 1 - d)
    modes = [mode_data(q, d, a, u) for u in range(lower, upper + 1)]
    require(modes[-1]["mode"] == "always", (q, d, a, "upper"))
    return {"q": q, "d": d, "coefficient": str(a), "lower": lower,
            "upper": upper, "height_zero": height_zero,
            "final_offset": final["eventual_offset"],
            "final_height": final["eventual_offset"] + d,
            "admissible_start": final["admissible_start"],
            "exact_onset": final["exact_onset"], "modes": modes}


def window_rank(q: int, d: int, a: Fraction, m: int) -> int:
    modes = window_data(q, d, a)["modes"]
    return 2 * m + min(mode["offset"] for mode in modes
                       if mode_passes(mode, m))


def direct_fixed_rank(q: int, d: int, a: Fraction, m: int) -> int:
    r = m
    while not a * q_binomial(q, r, m - d) <= q_binomial(q, r, m):
        r += 1
    return r


def family_model(model: str, variant: str) -> tuple[int, dict[int, Fraction]]:
    if model == "negative_critical":
        return 2, {1: Fraction(1, 4)}
    if model == "zero_critical":
        return 2, {2: Fraction(1)}
    if model == "positive_critical":
        return 2, {2: Fraction(16)}
    if model == "noncritical_finite":
        return 3, {1: Fraction(1, 2), 2: Fraction(2), 3: Fraction(20)}
    require(model == "mixed_modification", model)
    coefficients = {1: Fraction(1, 4), 2: Fraction(16),
                    3: Fraction(3), 4: Fraction(1)}
    if variant == "new":
        coefficients.update({1: Fraction(8), 2: Fraction(1)})
    else:
        require(variant == "old", variant)
    return 2, coefficients


def direct_family_rank(coefficients: dict[int, Fraction], q: int,
                       m: int) -> int:
    active = {d: a for d, a in coefficients.items() if d <= m}
    r = m
    while not all(a * q_binomial(q, r, m - d) <= q_binomial(q, r, m)
                  for d, a in active.items()):
        r += 1
    return r


def family_window_rank(coefficients: dict[int, Fraction], q: int,
                       m: int) -> int:
    active = sorted(d for d in coefficients if d <= m)
    if not active:
        return m
    return max(window_rank(q, d, coefficients[d], m) for d in active)


def build_audit() -> dict:
    certificates = {name: window_data(q, d, a)
                    for name, (q, d, a) in FIXED_MODELS.items()}
    fixed_rows = []
    fixed_rank_checks = membership_checks = 0
    preonset_checks = preonset_sign_checks = postonset_checks = 0
    for name, (q, d, a) in FIXED_MODELS.items():
        data = certificates[name]
        onset = data["exact_onset"]
        final_offset = data["final_offset"]
        for m in range(d, onset + 5):
            direct = direct_fixed_rank(q, d, a, m)
            proved = window_rank(q, d, a, m)
            require(direct == proved, ("fixed rank", name, m, direct, proved))
            fixed_rank_checks += 1
            passing = []
            for mode in data["modes"]:
                u = mode["offset"]
                expected = mode_passes(mode, m)
                actual = m >= mode["start"] and ratio(q, m, d, u) >= a
                require(expected == actual, ("membership", name, m, u))
                membership_checks += 1
                if expected:
                    passing.append(u)
            require(passing and 2 * m + min(passing) == proved,
                    ("window minimum", name, m))
            if m < onset:
                preonset_checks += 1
                if m >= data["admissible_start"]:
                    difference = direct - (2 * m + final_offset)
                    require((data["final_height"] > 0 and difference < 0)
                            or (data["final_height"] < 0 and difference > 0),
                            ("one-sided sign", name, m, difference))
                    preonset_sign_checks += 1
            else:
                require(direct == 2 * m + final_offset,
                        ("postonset", name, m))
                postonset_checks += 1
            fixed_rows.append({
                "model": name, "q": q, "d": d, "coefficient": str(a),
                "m": m, "direct_rank": direct, "window_rank": proved,
                "passing_offsets": passing, "final_offset": final_offset,
                "exact_onset": onset,
            })

    family_rows = []
    family_rank_checks = family_fixed_type_checks = empty_active_checks = 0
    for model, variant in FAMILY_MODELS:
        q, coefficients = family_model(model, variant)
        for m in FAMILY_M_VALUES:
            direct = direct_family_rank(coefficients, q, m)
            proved = family_window_rank(coefficients, q, m)
            require(direct == proved,
                    ("family rank", model, variant, m, direct, proved))
            active = sorted(d for d in coefficients if d <= m)
            fixed_ranks = {str(d): window_rank(q, d, coefficients[d], m)
                           for d in active}
            if active:
                require(proved == max(fixed_ranks.values()),
                        ("family maximum", model, variant, m))
            else:
                require(proved == m, ("empty active", model, m))
                empty_active_checks += 1
            family_rank_checks += 1
            family_fixed_type_checks += len(active)
            family_rows.append({
                "model": model, "variant": variant, "q": q, "m": m,
                "active_types": active, "direct_rank": direct,
                "window_rank": proved, "fixed_type_ranks": fixed_ranks,
            })

    old_rows = {row["m"]: row for row in family_rows
                if row["model"] == "mixed_modification"
                and row["variant"] == "old"}
    new_rows = {row["m"]: row for row in family_rows
                if row["model"] == "mixed_modification"
                and row["variant"] == "new"}
    modification_rows = []
    for m in FAMILY_M_VALUES:
        old, new = old_rows[m], new_rows[m]
        require(new["direct_rank"] - old["direct_rank"]
                == new["window_rank"] - old["window_rank"],
                ("modification", m))
        modification_rows.append({
            "m": m, "old_direct_rank": old["direct_rank"],
            "new_direct_rank": new["direct_rank"],
            "direct_difference": new["direct_rank"] - old["direct_rank"],
            "window_difference": new["window_rank"] - old["window_rank"],
        })
    fixed_replays = [row for row in fixed_rows
                     if row["m"] in {row["d"], row["exact_onset"] - 1,
                                     row["exact_onset"]}]
    family_replays = [row for row in family_rows if row["m"] in {1, 4, 8}]
    mode_counts = {kind: sum(mode["mode"] == kind
                             for data in certificates.values()
                             for mode in data["modes"])
                   for kind in ("always", "never", "initial", "final")}
    return {
        "fixed_type_rank_checks": fixed_rank_checks,
        "window_membership_checks": membership_checks,
        "fixed_preonset_exact_rank_checks": preonset_checks,
        "fixed_preonset_one_sided_sign_checks": preonset_sign_checks,
        "fixed_postonset_rank_checks": postonset_checks,
        "fixed_window_offset_count": sum(mode_counts.values()),
        "fixed_window_mode_counts": mode_counts,
        "finite_family_rank_checks": family_rank_checks,
        "finite_family_fixed_type_checks": family_fixed_type_checks,
        "finite_family_empty_active_checks": empty_active_checks,
        "finite_modification_pointwise_pairs": len(modification_rows),
        "fixed_window_certificates": certificates,
        "fixed_replays": fixed_replays,
        "finite_family_replays": family_replays,
        "finite_modification_replays": modification_rows,
        "violations": 0,
    }


def canonical_json(value: object) -> str:
    return json.dumps(value, ensure_ascii=False, indent=2,
                      sort_keys=True) + "\n"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_hashes() -> dict[str, str]:
    names = ("branch01_gaussian_second_model",
             "branch01_gaussian_limit_offset",
             "branch01_gaussian_offset_onset",
             "branch01_gaussian_pointwise_window")
    return {name: sha256_file(ROOT / "src/typeb/transport" / (name + ".py"))
            for name in names}


def verify(path: Path) -> dict:
    text = path.read_text(encoding="utf-8")
    witness = json.loads(text)
    require(witness["round"] == 30 and witness["theorem_ids"]
            == ["B01-T103", "B01-T104"], "identity")
    require(witness["source_sha256"] == source_hashes(), "source hashes")
    require(witness["model_audit"] == build_audit(), "independent audit")
    status = witness["theorem_status"]
    for key in ("gaussian_fixed_type_pointwise_window_classified",
                "gaussian_preonset_pointwise_rank_classified",
                "gaussian_finite_family_pointwise_rank_classified"):
        require(status[key] is True, key)
    for key in ("gaussian_infinite_family_pointwise_first_rank_classified",
                "second_independent_model_pointwise_first_rank_classified",
                "gaussian_minimal_family_onset_classified",
                "gaussian_arbitrary_infinite_coefficient_sequence_classified",
                "gaussian_infinite_root_envelope_classified",
                "original_problem_solved"):
        require(status[key] is False, key)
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
    print("Independent Gaussian window audit passed:",
          f"{audit['fixed_type_rank_checks']} fixed-type ranks,",
          f"{audit['window_membership_checks']} window memberships,",
          f"{audit['finite_family_rank_checks']} finite-family ranks,",
          f"{audit['finite_modification_pointwise_pairs']} modification pairs,",
          f"{audit['violations']} violations")


if __name__ == "__main__":
    main()
