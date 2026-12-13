#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 024.

No project module is imported. Normal execution reads no repository file.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

BETAS = (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4))
EARS = (2, 3, 5)
REPLAY_M = (3, 4, 8, 16, 32)
EXCITATIONS = ("single", "multi_above", "multi_below")


def require(condition, message) -> None:
    if not condition:
        raise RuntimeError(message)


def ceiling(x: Fraction) -> int:
    return (x.numerator + x.denominator - 1) // x.denominator


def dominance(a: Fraction, m: int, d: int, r: int) -> bool:
    require(type(a) is Fraction and a > 0, a)
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (m, d, r))
    return a.numerator * math.comb(r, m - d) <= a.denominator * math.comb(r, m)


def scan_fixed(a: Fraction, m: int, d: int) -> int:
    """An independent direct scan, with no saved or fitted candidate."""
    for r in range(m, 1000 * m + 1):
        if dominance(a, m, d, r):
            return r
    raise AssertionError((m, d, "fixed rank not found"))


def scan_family(a: dict[int, Fraction], m: int) -> int:
    require(set(a) == set(range(1, m + 1)), (m, "family domain"))
    for r in range(m, 1000 * m + 1):
        if all(dominance(a[d], m, d, r) for d in range(1, m + 1)):
            return r
    raise AssertionError((m, "family rank not found"))


def prefix_family(beta: Fraction, e: int, m: int) -> dict[int, Fraction]:
    require(beta in BETAS and e in EARS and e <= m, (beta, e, m))
    return {d: beta ** d * (Fraction(1, 2) if d < e else
                            Fraction(1) if d == e else Fraction(d, d + 1))
            for d in range(1, m + 1)}


def prefix_case(beta: Fraction, e: int, m: int) -> tuple[dict | None, int]:
    a = prefix_family(beta, e, m)
    re = scan_fixed(a[e], m, e)
    be = max(m, ceiling((1 + beta) * m - (beta + 1) * e - 1))
    require(re >= be, (beta, e, m, re, be))
    suffix = 0
    for d in range(e, m):
        # Independent cross multiplication of the recurrence test.
        require(beta * (m - d) <= re - m + d + 1, (beta, e, m, d, "ratio"))
        require(dominance(a[d + 1], m, d + 1, re), (beta, e, m, d, "tail"))
        suffix += 1
    require(dominance(a[e], m, e, re), (beta, e, m, "e"))
    rp = [scan_fixed(a[d], m, d) for d in range(1, e)]
    candidate = max(rp + [re])
    direct = scan_family(a, m)
    require(candidate == direct, (beta, e, m, candidate, direct))
    if m not in REPLAY_M:
        return None, suffix
    return {
        "beta": str(beta), "earliest_attainer": e, "core_count": m,
        "attainer_rank": re, "suffix_lower_bound": be,
        "prefix_ranks": rp, "predicted_rank": candidate,
        "direct_full_rank": direct, "suffix_dominance_checks": suffix,
        "exact_max_formula_verified": True,
    }, suffix


def audit_prefixes() -> dict:
    rows = []
    ranks = 0
    suffix = 0
    for beta in BETAS:
        for e in EARS:
            for m in tuple(range(e, 17)) + (24, 32):
                row, count = prefix_case(beta, e, m)
                ranks += 1
                suffix += count
                if row is not None:
                    rows.append(row)
    require((ranks, len(rows), suffix) == (188, 52, 1640),
            (ranks, len(rows), suffix))
    old = next(row for row in rows if row["beta"] == "1" and
               row["earliest_attainer"] == 3 and row["core_count"] == 3)
    require(old["attainer_rank"] == 3 and old["prefix_ranks"] == [4, 4] and
            old["direct_full_rank"] == 4, old)
    return {
        "exact_prefix_rank_checks": ranks,
        "suffix_recursive_and_dominance_checks": suffix,
        "prefix_rank_replays": rows,
        "old_minimal_counterexample_retained": True,
        "all_m_attainer_suffix_certificate_checked": True,
        "violations": 0,
    }


def families(model: str, m: int) -> tuple[dict[int, Fraction], dict[int, Fraction], tuple[int, ...]]:
    require(model in EXCITATIONS, model)
    if model == "single":
        old = {d: Fraction(1, (d + 1) ** 2) for d in range(1, m + 1)}
        changed = {1: Fraction(4)}
        f = (1,)
    elif model == "multi_above":
        require(5 <= m <= 32, m)
        old = {d: Fraction(d, d + 1) for d in range(1, m + 1)}
        changed = {1: Fraction(2), 3: Fraction(3, 2), 5: Fraction(4)}
        f = (1, 3, 5)
    else:
        require(3 <= m <= 32, m)
        old = {d: Fraction(2) ** d / (d + 1) for d in range(1, m + 1)}
        changed = {1: Fraction(3, 2), 2: Fraction(2), 3: Fraction(3)}
        f = (1, 2, 3)
    new = dict(old)
    new.update(changed)
    for d in old:
        require(new[d] == old[d] if d not in f else new[d] >= old[d], (model, m, d))
    return old, new, f


def excitation_case(model: str, m: int) -> dict | None:
    old, new, f = families(model, m)
    old_rank = scan_family(old, m)
    fixed = [scan_fixed(new[d], m, d) for d in f]
    candidate = max([old_rank] + fixed)
    direct = scan_family(new, m)
    require(candidate == direct, (model, m, candidate, direct))
    if model == "single":
        require(old_rank <= 2 * m and fixed == [5 * m - 1] and direct == 5 * m - 1,
                (m, old_rank, fixed, direct))
    keep = ((model == "single" and m in (1, 2, 4, 16, 32, 64)) or
            (model == "multi_above" and m in (5, 6, 8, 16, 32)) or
            (model == "multi_below" and m in (3, 4, 8, 16, 32)))
    if not keep:
        return None
    return {
        "model": model, "core_count": m, "base_rank": old_rank,
        "excited_types": list(f), "excited_fixed_ranks": fixed,
        "predicted_rank": candidate, "direct_excited_rank": direct,
        "exact_max_formula_verified": True,
    }


def audit_excitations() -> dict:
    rows = []
    counts = {}
    for model in EXCITATIONS:
        ms = (tuple(range(1, 33)) + (64,) if model == "single" else
              tuple(range(5, 33)) if model == "multi_above" else tuple(range(3, 33)))
        counts[model] = 0
        for m in ms:
            row = excitation_case(model, m)
            counts[model] += 1
            if row is not None:
                rows.append(row)
    require(counts == {"single": 33, "multi_above": 28, "multi_below": 30}, counts)
    require(len(rows) == 16, len(rows))
    return {
        "exact_excitation_rank_checks": sum(counts.values()),
        "per_model_excitation_rank_checks": counts,
        "excitation_rank_replays": rows,
        "single_point_closed_form_checks": counts["single"],
        "finite_excitation_max_formula_checked": True,
        "violations": 0,
    }


def audit() -> dict:
    prefixes = audit_prefixes()
    excitations = audit_excitations()
    return {
        "exact_rank_checks": prefixes["exact_prefix_rank_checks"] +
                             excitations["exact_excitation_rank_checks"],
        "finite_nonattained_prefix_audit": prefixes,
        "finite_excitation_audit": excitations,
        "finite_audits_are_not_the_general_proof": True,
        "finite_results_are_not_used_to_fit_formulas": True,
        "violations": 0,
    }


def verify_witness(path: Path, replay: dict) -> None:
    saved = json.loads(path.read_bytes())
    metadata = saved["metadata"]
    require((metadata["branch"], metadata["round"]) == ("01", 24), "round")
    require(metadata["previous_round_commit"] is None and
            metadata["previous_round_commit_available"] is False, "unavailable parent")
    require(metadata["previous_round_witness_sha256"] ==
            "a4c5e701a5623cac95da1b40ba38cd98c97aa91b1f37c2e8d93477a9d87c8ac0",
            "previous witness")
    require([row["id"] for row in saved["arbitrary_order_theorems"]] ==
            ["B01-T091", "B01-T092"], "theorem ids")
    require(saved["finite_prefix_excitation_audit"] == replay, "mathematical audit")
    require(metadata["general_finite_prefix_correction_classified"] is True and
            metadata["finite_nonattained_prefix_exact_correction_proved"] is True and
            metadata["finite_excitation_exact_correction_proved"] is True, "new claims")
    require(metadata["general_earliest_attainer_all_m_reduction"] is False and
            metadata["arbitrary_finite_coefficient_decrease_classified"] is False and
            metadata["next_round_started"] is False, "scope")
    print(f"verified {path}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    replay = audit()
    if args.verify:
        path = (Path(__file__).resolve().parents[1] / "见证" / "运输"
                / "branch01-finite-prefix-excitation.json")
        verify_witness(path, replay)
        return
    print("independent audit passed: 279 exact ranks, 1640 suffix recursion checks, "
          "52 prefix replays, 16 excitation replays, 0 violations")


if __name__ == "__main__":
    main()
