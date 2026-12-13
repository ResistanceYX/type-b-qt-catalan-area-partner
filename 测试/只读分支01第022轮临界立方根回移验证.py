#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 022."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

DIRECT_M = tuple(range(1, 65)) + (128, 256, 512, 1024, 2048)
REPLAY_M = (1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048)
SCALE_M = (27, 32, 64, 128, 256, 512, 1024, 2048)


def require(condition, message) -> None:
    if not condition:
        raise RuntimeError(message)


def dominates(m: int, d: int, r: int) -> bool:
    """Independent exact implementation of d/(d+1)*C(r,m-d)<=C(r,m)."""
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (m, d, r))
    return d * math.comb(r, m - d) <= (d + 1) * math.comb(r, m)


def uniform(m: int, r: int) -> bool:
    return all(dominates(m, d, r) for d in range(1, m + 1))


def direct_rank(m: int) -> int:
    """Increasing scan independent of the theorem's asymptotic candidate."""
    require(type(m) is int and m >= 1, m)
    require(uniform(m, 2 * m), (m, "upper"))
    for r in range(m, 2 * m + 1):
        if uniform(m, r):
            return r
    raise AssertionError((m, "no rank"))


def cube_root_floor(n: int) -> int:
    require(type(n) is int and n >= 0, n)
    low, high = 0, 1
    while high ** 3 <= n:
        high *= 2
    while low + 1 < high:
        middle = (low + high) // 2
        if middle ** 3 <= n:
            low = middle
        else:
            high = middle
    require(low ** 3 <= n < (low + 1) ** 3, (n, low))
    return low


def rank_replay(m: int, keep_row: bool) -> dict | None:
    rank = direct_rank(m)
    recoil = 2 * m - rank
    require(0 <= recoil <= m and m <= rank <= 2 * m, (m, rank, recoil))
    require(uniform(m, rank), (m, rank, "upper certificate"))
    failures = []
    if rank > m:
        require(not uniform(m, rank - 1), (m, rank, "minimal certificate"))
        failures = [d for d in range(1, m + 1) if not dominates(m, d, rank - 1)]
        require(failures, (m, rank, "failure list"))
    if not keep_row:
        return None
    return {
        "core_count": m,
        "first_uniform_rank": rank,
        "integer_recoil": recoil,
        "recoil_cube_over_m": str(Fraction(recoil ** 3, m)),
        "obstruction_types": failures,
        "obstruction_cubes_over_m": [str(Fraction(d ** 3, m)) for d in failures],
        "integer_recoil_is_not_an_exact_closed_form_claim": True,
    }


def scale_replay(m: int) -> dict:
    """Two proof-side rational scale tests, not numerical constant fitting."""
    require(type(m) is int and m >= 27, m)
    h = cube_root_floor(m)
    slow = 3 * h // 2
    fast = 3 * h
    obstruction = 5 * h // 4
    require(1 <= obstruction <= m and 0 <= fast <= m,
            (m, h, fast, obstruction))
    slow_rank = 2 * m - slow
    fast_rank = 2 * m - fast
    require(uniform(m, slow_rank), (m, h, slow_rank, "slow upper"))
    require(not dominates(m, obstruction, fast_rank),
            (m, h, obstruction, fast_rank, "fast obstruction"))
    return {
        "core_count": m,
        "integer_cube_root": h,
        "slow_recoil_numerator_over_h": "3/2",
        "slow_recoil": slow,
        "all_types_dominate_at_slow_recoil": True,
        "fast_recoil_multiple_of_h": 3,
        "fast_recoil": fast,
        "explicit_obstruction_multiple_of_h": "5/4",
        "explicit_obstruction": obstruction,
        "obstruction_fails_at_fast_recoil": True,
    }


def audit() -> dict:
    exact_rank_checks = 0
    rows = []
    for m in DIRECT_M:
        row = rank_replay(m, m in REPLAY_M)
        if row is not None:
            rows.append(row)
        exact_rank_checks += 1

    scale_checks = 0
    scale_rows = []
    for m in SCALE_M:
        scale_rows.append(scale_replay(m))
        scale_checks += 2

    require(exact_rank_checks == 69 and len(rows) == 13,
            (exact_rank_checks, len(rows)))
    require(scale_checks == 16 and len(scale_rows) == 8,
            (scale_checks, len(scale_rows)))
    return {
        "critical_exact_rank_checks": exact_rank_checks,
        "critical_rational_scale_certificate_checks": scale_checks,
        "critical_rank_replays": rows,
        "critical_rational_scale_replays": scale_rows,
        "predicted_recoil_cube_limit": "27/4",
        "predicted_obstruction_cube_limit": "2",
        "finite_audits_are_not_the_general_proof": True,
        "finite_ratios_are_not_used_to_fit_constants": True,
        "all_first_rank_obstructions_retained": True,
        "violations": 0,
    }


def verify_witness(path: Path, replay: dict) -> None:
    saved = json.loads(path.read_bytes())
    require(saved["metadata"]["branch"] == "01", "branch")
    require(saved["metadata"]["round"] == 22, "round")
    require(saved["metadata"]["previous_round_commit"] ==
            "f0dd50782b516993291388d76cbfb912a70565c2", "parent")
    require([row["id"] for row in saved["arbitrary_order_theorems"]] ==
            ["B01-T089"], "theorem ids")
    require(saved["critical_cubic_recoil_audit"] == replay, "mathematical audit")
    require(saved["metadata"]["critical_unattained_recoil_rate_classified"] is True,
            "critical recoil rate")
    require(saved["metadata"]["critical_unattained_obstruction_type_classified"] is True,
            "all obstruction scales")
    require(saved["metadata"]["critical_variational_threshold_proved"] is True,
            "variational threshold")
    require(saved["metadata"]["general_tail_loss_variational_law_proved"] is False,
            "general variational boundary")
    require(saved["metadata"]["unattained_uniform_recoil_rate_classified"] is False,
            "uniform-rate boundary")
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
                / "branch01-critical-cubic-recoil.json")
        verify_witness(path, replay)
        return
    print("independent audit passed: 69 exact ranks, 16 rational scale certificates, "
          "13 replay rows, 0 violations")


if __name__ == "__main__":
    main()
