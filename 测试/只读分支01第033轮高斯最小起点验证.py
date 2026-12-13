#!/usr/bin/env python3
"""Independent round-033 verifier: q-Pascal and last finite defects."""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证/运输/branch01-gaussian-minimal-onset.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "48e2a295d569a21a4521f0c97a7027af47fa4b2270b129fdd23c44eb33e59ca5"
FAMILY_SPECS = (
    ("unit_infinite", "old", (), Fraction(1)),
    ("negative_critical_infinite", "old", (), Fraction(1)),
    ("noncritical_geometric", "old", (), Fraction(3, 2)),
    ("root_change_infinite", "old", (), Fraction(16)),
    ("root_change_infinite", "new", (), Fraction(3)),
    ("root_change_infinite", "old", (1, 2, 4), Fraction(2)),
    ("subcritical_even", "old", (), Fraction(1, 2)),
    ("early_counterexample", "old", (), Fraction(3)),
    ("single_negative_transient", "old", (), Fraction(1, 2)),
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
    if model == "single_negative_transient":
        return d == 1
    if model == "subcritical_even":
        return d % 2 == 0
    if model == "early_counterexample":
        return True
    return d not in excluded


def coefficient(model: str, variant: str, d: int) -> Fraction:
    if model == "single_negative_transient":
        return Fraction(9, 20)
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


def defect_row(fixed_prefix: dict, global_offset: int, model: str,
               variant: str, excluded: tuple[int, ...], m: int) -> dict:
    require(type(m) is int and m >= 1, ("bad m", m))
    q = fixed_prefix["q"]
    types = [d for d in fixed_prefix["prefix_types"] if d <= m]
    rank = m if not types else max(
        window_rank(q, d, coefficient(model, variant, d), m) for d in types)
    line = 2 * m + global_offset
    return {"m": m, "prefix_rank": rank, "eventual_rank": line,
            "defect": rank - line, "line_admissible": line >= m}


def minimal_certificate(model: str, variant: str, excluded: tuple[int, ...],
                        beta: Fraction) -> dict:
    fixed_prefix = prefix_certificate(model, variant, excluded, beta)
    q = fixed_prefix["q"]
    offsets = {}
    onsets = {}
    for d in fixed_prefix["prefix_types"]:
        data = onset_data(q, d, coefficient(model, variant, d))
        offsets[d] = data["eventual_offset"]
        onsets[d] = data["exact_onset"]
    global_offset = max(offsets.values())
    admissible_start = max(1, -global_offset)
    sufficient = max([admissible_start] + list(onsets.values()))
    for d in fixed_prefix["prefix_types"]:
        require(sufficient >= onsets[d] >= d, (d, "fixed onset bound"))
        require(window_rank(q, d, coefficient(model, variant, d), sufficient)
                == 2 * sufficient + offsets[d], (d, "sufficient fixed line"))
    sufficient_row = defect_row(fixed_prefix, global_offset, model, variant,
                                excluded, sufficient)
    require(sufficient_row["defect"] == 0, "sufficient family line")
    defects = [defect_row(fixed_prefix, global_offset, model, variant, excluded, m)
               for m in range(admissible_start, sufficient)]
    defective = [row["m"] for row in defects if row["defect"] != 0]
    minimal = max([admissible_start] + [m + 1 for m in defective])
    require(admissible_start <= minimal <= sufficient,
            (admissible_start, minimal, sufficient))
    if defective:
        require(defective[-1] == minimal - 1, "last-defect minimality")
    else:
        require(minimal == admissible_start, "empty-defect minimality")
    return {
        "q": q, "beta": str(beta), "uniform_prefix": fixed_prefix,
        "prefix_final_offsets": {str(d): offsets[d] for d in sorted(offsets)},
        "prefix_exact_onsets": {str(d): onsets[d] for d in sorted(onsets)},
        "global_offset": global_offset,
        "admissible_onset_lower_bound": admissible_start,
        "finite_sufficient_onset": sufficient,
        "initial_defects": defects,
        "initial_defective_points": defective,
        "last_defective_point": defective[-1] if defective else None,
        "minimal_onset": minimal,
        "minimal_within_admissible_ray": True,
        "independent_of_envelope_choice": True,
    }


def constructed_rank(certificate: dict, model: str, variant: str,
                     excluded: tuple[int, ...], m: int) -> int:
    row = defect_row(certificate["uniform_prefix"], certificate["global_offset"],
                     model, variant, excluded, m)
    if m >= certificate["minimal_onset"]:
        require(row["defect"] == 0, (m, "postonset defect"))
        return row["eventual_rank"]
    return row["prefix_rank"]


def build_model_audit() -> dict:
    certificates = {}
    rows = []
    rank_checks = admissible_defect_checks = postonset_checks = 0
    positive_defects = negative_defects = zero_defects = 0
    inadmissible_line_checks = minimality_checks = sufficient_ray_checks = 0
    improved_sufficient_bounds = 0
    for model, variant, excluded, beta in FAMILY_SPECS:
        name = spec_id(model, variant, excluded)
        q = family_q(model)
        certificate = minimal_certificate(model, variant, excluded, beta)
        certificates[name] = certificate
        m0 = certificate["admissible_onset_lower_bound"]
        sufficient = certificate["finite_sufficient_onset"]
        minimal = certificate["minimal_onset"]
        defective = set(certificate["initial_defective_points"])
        sufficient_ray_checks += len(certificate["uniform_prefix"]["prefix_types"])
        improved_sufficient_bounds += int(sufficient > minimal)
        for m in range(1, max(6, sufficient + 3) + 1):
            active = full_active(model, variant, excluded, m)
            direct = direct_family_rank(active, q, m)
            row = defect_row(certificate["uniform_prefix"],
                             certificate["global_offset"], model, variant, excluded, m)
            constructed = constructed_rank(certificate, model, variant, excluded, m)
            require(direct == row["prefix_rank"] == constructed,
                    ("minimal-onset rank", name, m, direct, row, constructed))
            line = row["eventual_rank"]
            if m < m0:
                require(not row["line_admissible"] and line < m,
                        ("inadmissible predecessor", name, m))
                inadmissible_line_checks += 1
            elif m < sufficient:
                require((direct != line) == (m in defective),
                        ("initial defect membership", name, m, direct, line))
                admissible_defect_checks += 1
                defect = row["defect"]
                positive_defects += int(defect > 0)
                negative_defects += int(defect < 0)
                zero_defects += int(defect == 0)
            if m >= minimal:
                require(direct == line, ("permanent line", name, m))
                postonset_checks += 1
            if minimal > m0 and m == minimal - 1:
                require(direct != line, ("last defect", name, m))
                minimality_checks += 1
            rank_checks += 1
            rows.append({"model": name, "q": q, "m": m,
                         "direct_rank": direct,
                         "prefix_rank": row["prefix_rank"],
                         "constructed_rank": constructed,
                         "eventual_rank": line,
                         "defect": row["defect"],
                         "line_admissible": row["line_admissible"],
                         "listed_initial_defect": m in defective})
        if minimal == m0:
            require(m0 == 1 or 2 * (m0 - 1) + certificate["global_offset"] < m0,
                    ("admissible lower bound", name))
            minimality_checks += 1

    expected = {
        "unit_infinite:old": (-1, 1, 2, 1, None),
        "root_change_infinite:old": (3, 1, 4, 1, None),
        "root_change_infinite:new": (0, 1, 4, 2, 1),
        "early_counterexample:old": (1, 1, 2, 2, 1),
        "single_negative_transient:old": (-2, 2, 4, 4, 3),
    }
    for name, values in expected.items():
        certificate = certificates[name]
        actual = (certificate["global_offset"],
                  certificate["admissible_onset_lower_bound"],
                  certificate["finite_sufficient_onset"],
                  certificate["minimal_onset"],
                  certificate["last_defective_point"])
        require(actual == values, (name, actual, values))

    tight = minimal_certificate("unit_infinite", "old", (), Fraction(1))
    loose = minimal_certificate("unit_infinite", "old", (), Fraction(4))
    require(tight["minimal_onset"] == loose["minimal_onset"] == 1,
            "envelope-independent onset")
    require((tight["finite_sufficient_onset"], loose["finite_sufficient_onset"])
            == (2, 3), "nonoptimal envelope bounds")
    for m in range(1, 7):
        require(constructed_rank(tight, "unit_infinite", "old", (), m)
                == constructed_rank(loose, "unit_infinite", "old", (), m),
                ("envelope-independent rank", m))

    replay_m = {1, 2, 3, 4, 6}
    replay_rows = [row for row in rows if row["m"] in replay_m and
                   (row["m"] in {1, 6} or row["defect"] != 0 or
                    row["m"] == certificates[row["model"]]["minimal_onset"])]
    return {
        "family_rank_checks": rank_checks,
        "admissible_initial_defect_checks": admissible_defect_checks,
        "positive_initial_defects": positive_defects,
        "negative_initial_defects": negative_defects,
        "zero_initial_defects": zero_defects,
        "inadmissible_line_checks": inadmissible_line_checks,
        "postonset_line_checks": postonset_checks,
        "minimal_onset_minimality_checks": minimality_checks,
        "sufficient_ray_fixed_type_checks": sufficient_ray_checks,
        "sufficient_bounds_strictly_improved": improved_sufficient_bounds,
        "envelope_independence_rank_checks": 6,
        "minimal_onset_certificates": certificates,
        "minimal_onset_replays": replay_rows,
        "envelope_independence_replay": {
            "tight": {"beta": tight["beta"],
                      "prefix_types": tight["uniform_prefix"]["prefix_types"],
                      "sufficient": tight["finite_sufficient_onset"],
                      "minimal": tight["minimal_onset"]},
            "loose": {"beta": loose["beta"],
                      "prefix_types": loose["uniform_prefix"]["prefix_types"],
                      "sufficient": loose["finite_sufficient_onset"],
                      "minimal": loose["minimal_onset"]},
        },
        "scope": {
            "finite_geometric_envelope_required": True,
            "arbitrary_nonempty_type_set": True,
            "all_positive_integer_m_defects": True,
            "minimal_permanent_onset_classified": True,
            "minimal_prefix_claimed": False,
            "infinite_root_case_included": False,
        },
        "violations": 0,
    }


def canonical_sha256(value: object) -> str:
    raw = json.dumps(value, ensure_ascii=False, sort_keys=True,
                     separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def verify_witness(path: Path) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.gaussian.minimal-onset.witness.v1",
            "schema")
    require(payload["claim_id"] == "B01-T107" and payload["round"] == 33,
            "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_model_audit(), "independent replay")
    return {"status": "verified", "round": 33, "claim_id": "B01-T107",
            "witness": str(path.relative_to(ROOT)),
            "result_sha256": canonical_sha256(payload["result"]),
            "counts": {key: value for key, value in payload["result"].items()
                       if key.endswith("checks") or key.endswith("defects")}}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    args = parser.parse_args()
    require(args.verify != args.audit_json, "choose exactly one operation")
    if args.audit_json:
        print(json.dumps({"schema": "typeb.branch01.gaussian.minimal-onset.audit.v1",
                          "round": 33, "result": build_model_audit()},
                         ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness),
                         ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
