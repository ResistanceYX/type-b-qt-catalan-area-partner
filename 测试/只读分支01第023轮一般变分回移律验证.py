#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 023."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

MODELS = ("critical", "constant", "algebraic")
DIRECT_M = tuple(range(1, 33)) + (64, 128, 256)
REPLAY_M = (1, 2, 4, 16, 32, 64, 128, 256)
BETAS = (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4))
POWERS = (Fraction(1), Fraction(2), Fraction(5))


def require(condition, message) -> None:
    if not condition:
        raise RuntimeError(message)


def beta_of(model: str) -> Fraction:
    require(model in MODELS, model)
    return Fraction(1, 1) if model == "critical" else Fraction(2, 1)


def q_of(model: str, d: int) -> Fraction:
    require(model in MODELS and type(d) is int and d > 0, (model, d))
    if model == "critical":
        return Fraction(d, d + 1)
    if model == "constant":
        return Fraction(1, 4)
    return Fraction(1, d + 1)


def dominates(model: str, m: int, d: int, r: int) -> bool:
    """Independent exact implementation of beta^d Q_d C(r,m-d)<=C(r,m)."""
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (model, m, d, r))
    a = beta_of(model) ** d * q_of(model, d)
    left = a.numerator * math.comb(r, m - d)
    right = a.denominator * math.comb(r, m)
    return left <= right


def uniform(model: str, m: int, r: int) -> bool:
    return all(dominates(model, m, d, r) for d in range(1, m + 1))


def ceiling(value: Fraction) -> int:
    return -((-value.numerator) // value.denominator)


def direct_rank(model: str, m: int) -> int:
    """Direct scan independent of the proved variational candidate."""
    require(model in MODELS and type(m) is int and m >= 1, (model, m))
    endpoint = ceiling((1 + beta_of(model)) * m)
    require(uniform(model, m, endpoint), (model, m, "upper"))
    for rank in range(m, endpoint + 1):
        if uniform(model, m, rank):
            return rank
    raise AssertionError((model, m, "no rank"))


def replay_rank(model: str, m: int, keep: bool) -> dict | None:
    rank = direct_rank(model, m)
    recoil = (1 + beta_of(model)) * m - rank
    require(recoil >= 0 and rank >= m, (model, m, rank, recoil))
    require(uniform(model, m, rank), (model, m, rank, "upper certificate"))
    failures = []
    if rank > m:
        require(not uniform(model, m, rank - 1), (model, m, rank, "minimal"))
        failures = [d for d in range(1, m + 1) if not dominates(model, m, d, rank - 1)]
        require(failures, (model, m, rank, "failure list"))
    if not keep:
        return None
    row = {
        "model": model,
        "core_count": m,
        "first_uniform_rank": rank,
        "real_recoil": str(recoil),
        "recoil_square_over_m": str(Fraction(recoil ** 2, m)),
        "obstruction_types": failures,
        "obstruction_squares_over_m": [str(Fraction(d ** 2, m)) for d in failures],
        "finite_row_is_not_a_rate_fit": True,
    }
    if model == "critical":
        row["recoil_cube_over_m"] = str(Fraction(recoil ** 3, m))
        row["obstruction_cubes_over_m"] = [str(Fraction(d ** 3, m)) for d in failures]
    return row


def audit() -> dict:
    total = 0
    counts = {}
    rows = []
    for model in MODELS:
        counts[model] = 0
        for m in DIRECT_M:
            row = replay_rank(model, m, m in REPLAY_M)
            if row is not None:
                rows.append(row)
            total += 1
            counts[model] += 1

    identities = []
    for beta in BETAS:
        kappa = (beta + 1) / 2
        require(2 * beta * kappa == beta * (beta + 1), beta)
        for p in POWERS:
            value = p * beta * (beta + 1)
            require(value == 2 * beta * kappa * p, (beta, p))
            identities.append({"beta": str(beta), "p": str(p),
                               "algebraic_recoil_square_limit": str(value)})
    require(Fraction(3, 2) ** 3 * 2 == Fraction(27, 4), "cubic identity")
    require(total == 105 and len(rows) == 24 and len(identities) == 12,
            (total, len(rows), len(identities)))
    return {
        "exact_rank_checks": total,
        "per_model_exact_rank_checks": counts,
        "rank_replays": rows,
        "algebraic_leading_square_identities": identities,
        "critical_recoil_cube_limit": "27/4",
        "critical_obstruction_cube_limit": "2",
        "constant_recoil_square_limit": "2*beta*(beta+1)*log(1/h)",
        "algebraic_recoil_square_limit": "p*beta*(beta+1)",
        "finite_audits_are_not_the_general_proof": True,
        "finite_ratios_are_not_used_to_fit_constants": True,
        "all_first_rank_obstructions_retained": True,
        "violations": 0,
    }


def verify_witness(path: Path, replay: dict) -> None:
    saved = json.loads(path.read_bytes())
    require(saved["metadata"]["branch"] == "01", "branch")
    require(saved["metadata"]["round"] == 23, "round")
    require(saved["metadata"]["previous_round_commit"] is None, "unavailable parent")
    require(saved["metadata"]["previous_round_commit_available"] is False, "parent status")
    require(saved["metadata"]["previous_round_witness_sha256"] ==
            "9caa281c0520055875fec1cb45aa0cee08a2dc0d61a6297d0db0504ef77f3c82",
            "previous witness")
    require([row["id"] for row in saved["arbitrary_order_theorems"]] ==
            ["B01-T090"], "theorem ids")
    require(saved["general_recoil_variational_audit"] == replay, "mathematical audit")
    require(saved["metadata"]["general_tail_loss_variational_law_proved"] is True,
            "general variational law")
    require(saved["metadata"]["unattained_uniform_recoil_rate_classified"] is True,
            "uniform variational rate")
    require(saved["metadata"]["general_first_rank_obstruction_variational_reduction_proved"] is True,
            "obstruction reduction")
    require(saved["metadata"]["single_universal_unattained_recoil_scale_exists"] is False,
            "single-scale boundary")
    require(saved["metadata"]["critical_unattained_pointwise_first_rank_classified"] is False,
            "pointwise-rank boundary")
    print(f"verified {path}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    replay = audit()
    if args.verify:
        path = (Path(__file__).resolve().parents[1] / "见证" / "运输"
                / "branch01-general-recoil-variational-law.json")
        verify_witness(path, replay)
        return
    print("independent audit passed: 105 exact ranks, 24 replay rows, "
          "12 algebraic identities, 0 violations")


if __name__ == "__main__":
    main()
