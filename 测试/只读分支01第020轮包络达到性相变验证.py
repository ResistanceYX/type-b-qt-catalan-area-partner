#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 020."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys


def require(condition, message) -> None:
    if not condition:
        raise RuntimeError(message)


def offset(beta: Fraction, d: int) -> Fraction:
    require(beta > 0 and type(d) is int and d >= 1, (beta, d))
    return Fraction(-(d + 1) - (d - 1) * beta, 2)


def integer_ceiling(value: Fraction) -> int:
    quotient, remainder = divmod(value.numerator, value.denominator)
    return quotient + (remainder != 0)


def rank_one_threshold(beta: Fraction, m: int) -> int:
    require(beta > 0 and type(m) is int and m >= 1, (beta, m))
    real_threshold = (1 + beta) * m - 1
    return max(m, integer_ceiling(real_threshold))


def rank_one_dominance(beta: Fraction, m: int, r: int) -> bool:
    require(m >= 1 and r >= m and beta > 0, (beta, m, r))
    return (beta.numerator * math.comb(r, m - 1) <=
            beta.denominator * math.comb(r, m))


def q_value(model: str, d: int) -> Fraction:
    require(d >= 1, d)
    if model == "shifted_square":
        return 1 / Fraction((d + 1) ** 2)
    if model == "boundary":
        return 1 / Fraction(d ** 2)
    require(model == "single_point_excitation", model)
    return Fraction(1) if d == 1 else 1 / Fraction(4 ** d * (d + 1) ** 2)


def dominates(model: str, m: int, d: int, r: int) -> bool:
    require(m >= 1 and 1 <= d <= m and r >= m, (model, m, d, r))
    left = math.comb(r, m - d)
    right = math.comb(r, m)
    if model == "boundary":
        return left <= d ** 2 * right
    require(model == "single_point_excitation", model)
    return 4 * left <= right if d == 1 else left <= (d + 1) ** 2 * right


def uniform(model: str, m: int, r: int) -> bool:
    return all(dominates(model, m, d, r) for d in range(1, m + 1))


def direct_first_rank(model: str, m: int) -> int:
    """Increasing scan, independent of the main formula-side replay."""
    upper = 2 * m if model == "boundary" else 5 * m - 1
    require(uniform(model, m, upper), (model, m, upper, "search upper bound"))
    for r in range(m, upper + 1):
        if uniform(model, m, r):
            return r
    raise AssertionError((model, m, "no first rank"))


def audit() -> dict:
    differences = 0
    for beta in (Fraction(1, 3), Fraction(1), Fraction(2), Fraction(4)):
        previous = offset(beta, 1)
        for d in range(1, 13):
            current = offset(beta, d + 1)
            require(current - previous == Fraction(-(1 + beta), 2),
                    (beta, d, "difference"))
            previous = current
            differences += 1

    attainment_checks = 0
    for beta in (Fraction(1, 2), Fraction(1), Fraction(4)):
        for attainers in ((1,), (1, 2, 5), (9, 4, 2), (7, 3)):
            earliest = min(attainers)
            largest = max(offset(beta, d) for d in attainers)
            require(largest == offset(beta, earliest), (beta, attainers))
            attainment_checks += 1

    rank_one_checks = 0
    for beta in (Fraction(1, 16), Fraction(1, 3), Fraction(1),
                 Fraction(2), Fraction(4), Fraction(17, 4)):
        for m in range(1, 33):
            rank = rank_one_threshold(beta, m)
            require(rank >= m, (beta, m, rank, "domain"))
            require(rank_one_dominance(beta, m, rank), (beta, m, rank))
            require(rank == m or not rank_one_dominance(beta, m, rank - 1),
                    (beta, m, rank, "scan minimality"))
            for r in (rank, rank - 1):
                if r >= m:
                    require(rank_one_dominance(beta, m, r) ==
                            (beta.numerator * m <=
                             beta.denominator * (r - m + 1)),
                            (beta, m, r, "cross multiplication"))
            rank_one_checks += 1

    attainers = {"shifted_square": [], "boundary": [1],
                 "single_point_excitation": [1]}
    normalizations = 0
    for model in ("shifted_square", "boundary", "single_point_excitation"):
        for d in range(1, 65):
            value = q_value(model, d)
            require(0 < value <= 1, (model, d, value))
            require((value == 1) == (d in attainers[model]),
                    (model, d, value))
            normalizations += 1
    for d in range(2, 65):
        require(q_value("single_point_excitation", d).denominator ==
                4 ** d * (d + 1) ** 2, (d, "excited denominator"))

    geometric_checks = 0
    gamma, arbitrary_base = Fraction(3, 2), Fraction(2)
    for d in range(1, 17):
        old_base_ratio = (gamma / arbitrary_base) ** d
        require(old_base_ratio == Fraction(3, 4) ** d < 1,
                (d, "old base"))
        require(gamma ** d / gamma ** d == 1, (d, "optimal base"))
        geometric_checks += 1

    rows = []
    counts = {"boundary": 0, "single_point_excitation": 0}
    for model in counts:
        for m in range(1, 65):
            found = direct_first_rank(model, m)
            expected = 2 * m - 1 if model == "boundary" else 5 * m - 1
            require(found == expected, (model, m, found, expected))
            require(found == m or not uniform(model, m, found - 1),
                    (model, m, found, "minimal"))
            if m in (1, 2, 3, 16, 64):
                rows.append({"model": model, "core_count": m,
                             "first_uniform_rank": found})
            counts[model] += 1

    return {
        "offset_difference_checks": differences,
        "attainment_set_checks": attainment_checks,
        "rank_one_threshold_checks": rank_one_checks,
        "normalized_prefactor_checks": normalizations,
        "pure_geometric_normalization_counterexample_checks": geometric_checks,
        "model_attainers": attainers,
        "attainment_constants": {"boundary": "-1", "single_point_excitation": "-1"},
        "boundary_exact_rank_checks": counts["boundary"],
        "single_point_excitation_exact_rank_checks": counts["single_point_excitation"],
        "exact_rank_replays": rows,
        "finite_audits_are_not_the_general_phase_proof": True,
        "violations": 0,
    }


def verify_witness(path: Path, replay: dict) -> None:
    saved = json.loads(path.read_bytes())
    require(saved["metadata"]["round"] == 20, "round")
    require(saved["metadata"]["previous_round_commit"] ==
            "e783a41310f1468ff18b94efc773df8f7ac98a57", "parent")
    require([row["id"] for row in saved["arbitrary_order_theorems"]] ==
            ["B01-T083", "B01-T084", "B01-T085"], "theorem ids")
    require(saved["envelope_attainment_audit"] == replay, "mathematical audit")
    require(saved["metadata"]["geometric_root_variational_law_proved"] is True,
            "variational law")
    require(saved["metadata"]["envelope_attainment_phase_transition_proved"] is True,
            "phase law")
    require(saved["metadata"]["limsup_one_attainment_phase_classified"] is False,
            "limsup-one boundary")
    require(saved["metadata"]["unattained_uniform_recoil_rate_classified"] is False,
            "uniform-rate boundary")
    print(f"verified {path}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    replay = audit()
    if args.verify:
        path = (Path(__file__).resolve().parents[1] / "见证" / "运输"
                / "branch01-envelope-attainment-phase.json")
        verify_witness(path, replay)
        return
    print("independent audit passed: 48 offset differences, "
          "12 attainment sets, 192 rank-one thresholds, 192 normalizations, "
          "16 geometric counterexamples, 128 exact ranks, 0 violations")


if __name__ == "__main__":
    main()
