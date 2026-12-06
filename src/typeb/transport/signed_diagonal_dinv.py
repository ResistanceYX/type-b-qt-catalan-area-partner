#!/usr/bin/env python3
"""Round 167: signed two-diagonal ranks and a direct dinv obstruction.

For a north step, use +(y-x) on the lower boundary and -(2*n-x-y)
on the upper boundary.  Apply the literature four-condition type B pairing
formula directly to this signed rank vector, without central closure, zeta,
or a balanced-word transport.  The construction does not read saved targets.

An isolated endpoint audit proves d(Z_n)=n^2, d(F_1)=1 and
 d(F_n)=4*n-2 for n>=2.  In particular the origin self term already makes
 d(F_n)>0 for every n>=1, whereas a symmetric area partner requires zero.
The companion values are d(H_1)=1, d(H_2)=4 and d(H_n)=4*n-5 for n>=3.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.core.zeta_maps import dinv_b

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "signed-diagonal-dinv.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50
PAIR_TYPES = ("equal", "predecessor", "opposite", "opposite_predecessor")
BOUNDARY_PAIRS = ("LL", "LU", "UU")


class VerificationError(ValueError):
    """A rank, pairing, endpoint formula, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_word(word: str) -> int:
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    require(set(word) <= {"N", "E"}, word)
    n = len(word) // 2
    x = y = 0
    for step in word:
        if step == "N":
            y += 1
        else:
            x += 1
        require(y >= x, (word, step, x, y))
    require((y - x) % 2 == 0, word)
    return n


def empty_profile() -> dict:
    row = {"self_zero": 0, "self_one": 0}
    for kind in BOUNDARY_PAIRS:
        row[kind] = {name: 0 for name in PAIR_TYPES}
    return row


def profile_total(profile: dict) -> int:
    return (profile["self_zero"] + profile["self_one"] +
            sum(profile[kind][name]
                for kind in BOUNDARY_PAIRS for name in PAIR_TYPES))


def rank_data(word: str) -> dict:
    """Read signed boundary ranks directly from the original N/E path."""
    n = validate_word(word)
    x = y = 0
    ranks = []
    boundaries = []
    coordinates = []
    for step in word:
        if step == "N":
            lower = y - x
            upper = 2 * n - x - y
            require(lower >= 0 and upper >= 0, (word, x, y))
            if len(ranks) < n:
                rank = lower
                boundary = "L"
            else:
                rank = -upper
                boundary = "U"
            require(abs(rank) == min(lower, upper), (word, x, y, rank))
            ranks.append(rank)
            boundaries.append(boundary)
            coordinates.append([x, y])
            y += 1
        else:
            x += 1
    require(boundaries == ["L"] * min(n, len(ranks)) +
            ["U"] * max(0, len(ranks) - n), (word, boundaries))
    require(tuple(map(abs, ranks)) == research.area_word(word), word)
    return {
        "word": word,
        "order": n,
        "k": len(ranks) - n,
        "area": sum(map(abs, ranks)),
        "signed_ranks": ranks,
        "boundary_labels": "".join(boundaries),
        "north_coordinates": coordinates,
    }


def pair_profile(ranks: list[int], boundary_labels: str) -> dict:
    """Count the four published pairing conditions by boundary type."""
    require(len(ranks) == len(boundary_labels), (ranks, boundary_labels))
    profile = empty_profile()
    for i, left in enumerate(ranks):
        profile["self_zero"] += left == 0
        profile["self_one"] += left == 1
        for j in range(i + 1, len(ranks)):
            right = ranks[j]
            kind = boundary_labels[i] + boundary_labels[j]
            require(kind in BOUNDARY_PAIRS, (boundary_labels, i, j))
            values = (left == right, left == right - 1,
                      -left == right, -left == right - 1)
            for name, value in zip(PAIR_TYPES, values):
                profile[kind][name] += value
    return profile


def signed_diagonal_dinv(word: str) -> int:
    row = rank_data(word)
    return profile_total(pair_profile(row["signed_ranks"],
                                      row["boundary_labels"]))


def path_record(word: str) -> dict:
    row = rank_data(word)
    profile = pair_profile(row["signed_ranks"], row["boundary_labels"])
    row["pair_profile"] = profile
    row["statistic"] = profile_total(profile)
    row["literature_formula_check"] = dinv_b(row["signed_ranks"])
    require(row["statistic"] == row["literature_formula_check"], row)
    require(row["area"] == research.area(word), row)
    return row


def endpoint_words(n: int) -> dict[str, str]:
    require(type(n) is int and n >= 1, n)
    return {
        "zero": "NE" * n,
        "full": "N" * (2 * n),
        "high": "N" * (2 * n - 1) + "E",
    }


def endpoint_values(n: int) -> dict[str, int]:
    require(type(n) is int and n >= 1, n)
    return {
        "zero": n * n,
        "full": 1 if n == 1 else 4 * n - 2,
        "high": 1 if n == 1 else 4 if n == 2 else 4 * n - 5,
    }


def necessary_endpoint_values(n: int) -> dict[str, int]:
    """Necessary values from unique area endpoints and q,t-symmetry."""
    require(type(n) is int and n >= 1, n)
    return {"zero": n * n, "full": 0, "high": 1}


def expected_endpoint_profile(name: str, n: int) -> dict:
    """Closed pair census proved by the explicit rank sequences."""
    require(name in ("zero", "full", "high") and type(n) is int and n >= 1,
            (name, n))
    row = empty_profile()
    if name == "zero":
        row["self_zero"] = n
        row["LL"]["equal"] = math.comb(n, 2)
        row["LL"]["opposite"] = math.comb(n, 2)
        return row
    row["self_zero"] = 1
    row["self_one"] = int(n >= 2)
    row["LL"]["predecessor"] = n - 1
    row["LL"]["opposite_predecessor"] = int(n >= 2)
    if name == "full":
        row["UU"]["predecessor"] = n - 1
        row["LU"]["opposite"] = n - 1
        row["LU"]["opposite_predecessor"] = max(n - 2, 0)
    else:
        row["UU"]["predecessor"] = max(n - 2, 0)
        row["LU"]["opposite"] = max(n - 2, 0)
        row["LU"]["opposite_predecessor"] = max(n - 3, 0)
    return row


def endpoint_certificate(n: int) -> dict:
    words = endpoint_words(n)
    expected = endpoint_values(n)
    necessary = necessary_endpoint_values(n)
    result = {"order": n, "endpoints": {}}
    for name, word in words.items():
        record = path_record(word)
        profile = expected_endpoint_profile(name, n)
        require(record["pair_profile"] == profile,
                (n, name, record["pair_profile"], profile))
        require(record["statistic"] == expected[name], (n, name, record))
        result["endpoints"][name] = {
            "word": word,
            "area": record["area"],
            "signed_ranks": record["signed_ranks"],
            "pair_profile": profile,
            "statistic": record["statistic"],
            "necessary_partner_value": necessary[name],
            "passes_necessary_value": record["statistic"] == necessary[name],
        }
    full = result["endpoints"]["full"]
    require(full["pair_profile"]["self_zero"] == 1, (n, full))
    require(full["statistic"] > 0, (n, full))
    result["full_origin_self_forces_positive"] = True
    result["full_endpoint_fails"] = not full["passes_necessary_value"]
    result["high_endpoint_fails"] = not result["endpoints"]["high"]["passes_necessary_value"]
    require(result["full_endpoint_fails"], n)
    require(result["high_endpoint_fails"] == (n >= 2), n)
    return result


def verify_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    joint = Counter()
    pair_checks = 0
    for word in research.enumerate_paths(n):
        record = path_record(word)
        pair_checks += 1
        joint[(record["area"], record["statistic"])] += 1
    certificate = endpoint_certificate(n)
    histogram = [[area, value, joint[(area, value)]]
                 for area, value in sorted(joint)]
    require(sum(row[2] for row in histogram) == len(research.enumerate_paths(n)), n)
    return {
        "order": n,
        "paths_checked": pair_checks,
        "literature_formula_checks": pair_checks,
        "joint_cells": len(histogram),
        "area_signed_dinv_histogram": histogram,
        "zero_endpoint_value": certificate["endpoints"]["zero"]["statistic"],
        "full_endpoint_value": certificate["endpoints"]["full"]["statistic"],
        "high_endpoint_value": certificate["endpoints"]["high"]["statistic"],
        "full_endpoint_fails": certificate["full_endpoint_fails"],
        "high_endpoint_fails": certificate["high_endpoint_fails"],
    }


def build_analysis() -> dict:
    # The construction and exhaustive joint census are completed first.
    orders = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formulas = [endpoint_certificate(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    examples = [path_record(word) for word in
                ("NENENE", "NNEENN", "NENNEN", "NNNNEN")]
    # Necessary partner conditions enter only in this separated audit.
    audit = {
        "necessary_values_source": (
            "unique zero/full/high-area words and q,t-symmetry; no saved target file"
        ),
        "zero_endpoint_passes_through_order": FORMULA_MAX_ORDER,
        "full_endpoint_failure_orders": [n for n in range(1, FORMULA_MAX_ORDER + 1)
                                          if formulas[n - 1]["full_endpoint_fails"]],
        "high_endpoint_failure_orders": [n for n in range(1, FORMULA_MAX_ORDER + 1)
                                          if formulas[n - 1]["high_endpoint_fails"]],
        "origin_self_obstruction_every_order": all(
            row["full_origin_self_forces_positive"] for row in formulas),
        "candidate_surviving_exhaustive_orders": [
            row["order"] for row in orders if not row["full_endpoint_fails"]],
        "partner_candidates_constructed": 0,
    }
    return {
        "metadata": {
            "round": 167,
            "section": 173,
            "title": "signed two-diagonal dinv and full-path obstruction",
            "target_file_read": False,
            "solver_used": False,
            "central_closure_or_zeta_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "The four pair conditions and self term reproduce the published "
                "type B dinv candidate formula.  The input here is instead the "
                "signed nearer-diagonal rank vector of an original variable-length "
                "N/E path.  Public searches did not locate this exact input and "
                "endpoint census as one formulation; this is not a priority claim."
            ),
        },
        "definitions": {
            "path_set": "ballot N/E words of length 2n",
            "lower_rank": "+(y-x) for the first n north steps",
            "upper_rank": "-(2*n-x-y) for the remaining north steps",
            "area_relation": "absolute signed ranks equal the original area vector",
            "pair_conditions": ["x=y", "x=y-1", "-x=y", "-x=y-1"],
            "self_condition": "x in {0,1}",
            "statistic": "sum of all pair indicators and self indicators",
            "endpoint_words": {"zero": "(NE)^n", "full": "N^(2n)",
                               "high": "N^(2n-1)E"},
        },
        "exhaustive_orders": orders,
        "closed_form_orders": formulas,
        "examples": examples,
        "isolated_audit": audit,
        "summary": {
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "paths_checked": sum(row["paths_checked"] for row in orders),
            "literature_formula_checks": sum(row["literature_formula_checks"]
                                               for row in orders),
            "joint_cells_checked": sum(row["joint_cells"] for row in orders),
            "closed_form_orders_checked": len(formulas),
            "zero_endpoint_passes": FORMULA_MAX_ORDER,
            "full_endpoint_failures": sum(row["full_endpoint_fails"] for row in formulas),
            "high_endpoint_failures": sum(row["high_endpoint_fails"] for row in formulas),
            "origin_self_forced_failures": sum(
                row["full_origin_self_forces_positive"] for row in formulas),
            "partner_candidates_constructed": 0,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "explicit signed rank sequences on Z_n,F_n,H_n",
                "complete boundary-typed pair census on those words",
                "d(Z_n)=n^2 for every n>=1",
                "d(F_1)=1 and d(F_n)=4n-2 for every n>=2",
                "d(H_1)=1, d(H_2)=4, and d(H_n)=4n-5 for every n>=3",
                "the origin self term excludes the full endpoint for every n>=1",
            ],
            "finite_computation": (
                "Orders 1 through 8 are exhaustive; explicit endpoint formulas are "
                "replayed through order 50.  Neither range limits the proofs."
            ),
            "does_not_exclude": [
                "other sign or reversal conventions not proved here",
                "modified pair conditions or self terms",
                "nonlinear or nonlocal statistics",
                "central-closure, balanced-word, or other direct-path constructions",
            ],
            "eight_convention_experiment_promoted_to_theorem": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }


def write_new(result: dict, output: Path) -> None:
    require(not output.exists(), f"refuse to overwrite {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = build_analysis()
    require(saved == rebuilt, "field mismatch between saved and rebuilt witness")
    require(raw == canonical_bytes(rebuilt), "byte mismatch after rebuild")
    return saved


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        print("optimized mode is refused by the main witness entry point", file=sys.stderr)
        raise SystemExit(2)
    if args.output is not None:
        require(not args.verify, "--output and --verify are mutually exclusive")
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({
            "status": "written", "bytes": args.output.stat().st_size,
            "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
            "summary": result["summary"],
        }, ensure_ascii=False, sort_keys=True, indent=2))
        return
    require(args.verify, "use --verify or an explicit new --output path")
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "ok", "round": 167, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
