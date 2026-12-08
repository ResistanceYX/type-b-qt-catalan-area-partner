#!/usr/bin/env python3
"""Round 172: Stump's type-B reverse major and its marginal obstruction.

The fixed statistic is half of Stump's doubled path major:
    m(D)=neg(D)+sum_{i: D_i D_(i+1)=EN}(2n-i).
It is the ordinary EN-major of the reversed word.  Stump's Proposition 2.33
transports the doubled statistic to the Gaussian binomial in q^2; hence the
marginal of m is the Gaussian binomial in q, not the type-B area polynomial.

The arbitrary-order obstruction is more elementary: m(D)=1 only for
D=N^(2n-1)E, whereas the area-one fiber has n paths.  Thus q,t-symmetry
excludes m as an area partner for every n>=2.  No saved target is read and no
variant of the fixed statistic is scanned.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

from typeb.core import research


ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "stump-reverse-major.json"
EXHAUSTIVE_MAX_ORDER = 7
FORMULA_MAX_ORDER = 50


class VerificationError(ValueError):
    """A path, major, closed formula, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_word(word: str) -> int:
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    require(set(word) <= {"N", "E"}, word)
    x = y = 0
    for step in word:
        if step == "N":
            y += 1
        else:
            x += 1
        require(y >= x, (word, step, x, y))
    return len(word) // 2


def en_descent_positions(word: str) -> list[int]:
    """One-based EN positions in Stump's N<E descent convention."""
    validate_word(word)
    return [i for i, pair in enumerate(zip(word, word[1:]), 1)
            if pair == ("E", "N")]


def weighted_transition_major(word: str, transition: str) -> int:
    n = validate_word(word)
    require(transition in ("NE", "EN"), transition)
    return sum(2 * n - i for i, pair in enumerate(zip(word, word[1:]), 1)
               if "".join(pair) == transition)


def direct_statistic(word: str) -> int:
    n = validate_word(word)
    return word.count("E") + sum(2 * n - i for i in en_descent_positions(word))


def reverse_major(word: str) -> int:
    """Ordinary one-based EN-major of the reversed path word."""
    validate_word(word)
    rev = word[::-1]
    return sum(i for i, pair in enumerate(zip(rev, rev[1:]), 1)
               if pair == ("E", "N"))


def path_record(word: str) -> dict:
    n = validate_word(word)
    ne = weighted_transition_major(word, "NE")
    en = weighted_transition_major(word, "EN")
    direct = direct_statistic(word)
    reverse = reverse_major(word)
    # Abel summation for a_i=1_(D_i=N): the transition difference is
    # 2n*a_1-#N=neg(D), since every ballot word starts with N.
    require(ne - en == word.count("E"), (word, ne, en))
    require(direct == reverse, (word, direct, reverse))
    return {
        "word": word,
        "order": n,
        "area": research.area(word),
        "east_count": word.count("E"),
        "en_descent_positions": en_descent_positions(word),
        "weighted_ne_major": ne,
        "weighted_en_major": en,
        "statistic": direct,
        "reverse_major": reverse,
    }


def statistic(word: str) -> int:
    return direct_statistic(word)


def endpoint_words(n: int) -> dict[str, str]:
    require(type(n) is int and n >= 1, n)
    return {"zero": "NE" * n, "full": "N" * (2 * n),
            "high": "N" * (2 * n - 1) + "E"}


def endpoint_certificate(n: int) -> dict:
    words = endpoint_words(n)
    expected = {"zero": n * n, "full": 0, "high": 1}
    rows = {}
    for name, word in words.items():
        row = path_record(word)
        require(row["statistic"] == expected[name], (n, name, row))
        rows[name] = row
    require(rows["zero"]["area"] == 0, n)
    require(rows["full"]["area"] == n * n, n)
    require(rows["high"]["area"] == n * n - 1, n)
    return {"order": n, "endpoints": rows}


def area_one_word(n: int, j: int) -> str:
    require(type(n) is int and n >= 2 and type(j) is int and 0 <= j < n, (n, j))
    if j < n - 1:
        return "NE" * j + "NNEE" + "NE" * (n - j - 2)
    return "NE" * (n - 1) + "NN"


def area_one_descent_positions(n: int, j: int) -> list[int]:
    require(type(n) is int and n >= 2 and type(j) is int and 0 <= j < n, (n, j))
    if j == n - 1:
        return list(range(2, 2 * n, 2))
    r = n - j - 2
    return (list(range(2, 2 * j + 1, 2))
            + [2 * j + 4 + 2 * ell for ell in range(r)])


def area_one_formula(n: int, j: int) -> int:
    require(type(n) is int and n >= 2 and type(j) is int and 0 <= j < n, (n, j))
    if j == n - 1:
        return n * n - 1
    return (n - 1) * (n - 1) + 1 + 2 * j


def area_one_certificate(n: int) -> dict:
    rows = []
    for j in range(n):
        word = area_one_word(n, j)
        row = path_record(word)
        expected_positions = area_one_descent_positions(n, j)
        expected = area_one_formula(n, j)
        require(row["area"] == 1, (n, j, row))
        require(row["en_descent_positions"] == expected_positions,
                (n, j, row["en_descent_positions"], expected_positions))
        require(row["statistic"] == expected, (n, j, row["statistic"], expected))
        rows.append({
            "index": j,
            "family": "A" if j < n - 1 else "B",
            "word": word,
            "area": row["area"],
            "east_count": row["east_count"],
            "en_descent_positions": row["en_descent_positions"],
            "statistic": row["statistic"],
            "reverse_major": row["reverse_major"],
            "closed_formula": expected,
        })
    values = [row["statistic"] for row in rows]
    require(values == [area_one_formula(n, j) for j in range(n)], values)
    return {
        "order": n,
        "classified_path_count": n,
        "rows": rows,
        "statistic_values": values,
        "B_n_realizes_near_full_transpose": values[-1] == n * n - 1,
    }


@lru_cache(maxsize=None)
def gaussian_binomial(n: int, k: int) -> tuple[int, ...]:
    """Coefficients of the q-binomial [n choose k]_q by q-Pascal."""
    require(type(n) is int and type(k) is int and n >= 0, (n, k))
    if k < 0 or k > n:
        return ()
    if k == 0:
        return (1,)
    left = gaussian_binomial(n - 1, k)
    right = gaussian_binomial(n - 1, k - 1)
    shift = n - k
    out = [0] * max(len(left), len(right) + shift)
    for i, coefficient in enumerate(left):
        out[i] += coefficient
    for i, coefficient in enumerate(right):
        out[i + shift] += coefficient
    return tuple(out)


def verify_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    words = research.enumerate_paths(n)
    joint: Counter = Counter()
    level_one = []
    area_one = []
    for word in words:
        row = path_record(word)
        joint[(row["area"], row["statistic"])] += 1
        if row["statistic"] == 1:
            level_one.append(word)
        if row["area"] == 1:
            area_one.append(word)
    expected_level_one = [endpoint_words(n)["high"]]
    require(level_one == expected_level_one, (n, level_one, expected_level_one))
    if n >= 2:
        require(sorted(area_one) == sorted(area_one_word(n, j) for j in range(n)),
                (n, area_one))
        require(len(area_one) == n, (n, area_one))
    else:
        require(area_one == ["NN"], area_one)

    area_marginal = Counter()
    statistic_marginal = Counter()
    for (area, value), count in joint.items():
        area_marginal[area] += count
        statistic_marginal[value] += count
    gaussian = gaussian_binomial(2 * n, n)
    require(len(gaussian) == n * n + 1, (n, len(gaussian)))
    require([statistic_marginal[i] for i in range(n * n + 1)] == list(gaussian),
            (n, statistic_marginal, gaussian))
    require(statistic_marginal[1] == 1 and area_marginal[1] == n, n)

    transposed = Counter({(value, area): count
                          for (area, value), count in joint.items()})
    cells = sorted(set(joint) | set(transposed))
    asymmetric = [[area, value, joint[(area, value)], transposed[(area, value)]]
                  for area, value in cells
                  if joint[(area, value)] != transposed[(area, value)]]
    histogram = [[area, value, count]
                 for (area, value), count in sorted(joint.items())]
    return {
        "order": n,
        "paths_checked": len(words),
        "transition_identity_checks": len(words),
        "reverse_major_checks": len(words),
        "joint_cells": len(histogram),
        "joint_histogram": histogram,
        "area_marginal": [[i, area_marginal[i]] for i in range(n * n + 1)],
        "statistic_marginal": [[i, statistic_marginal[i]] for i in range(n * n + 1)],
        "gaussian_binomial_coefficients": list(gaussian),
        "gaussian_marginal_matches": True,
        "area_marginal_matches": area_marginal == statistic_marginal,
        "joint_symmetric": not asymmetric,
        "asymmetric_cell_count": len(asymmetric),
        "asymmetry_l1": sum(abs(row[2] - row[3]) for row in asymmetric),
        "first_asymmetric_cells": asymmetric[:8],
        "level_one_words": level_one,
        "area_one_words": sorted(area_one),
    }


def build_analysis() -> dict:
    orders = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    endpoints = [endpoint_certificate(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    area_one = [area_one_certificate(n) for n in range(2, FORMULA_MAX_ORDER + 1)]
    examples = [path_record(word) for word in research.enumerate_paths(2)]

    audit = {
        "necessary_condition": (
            "If sum q^area t^m is q,t-symmetric, then its t-marginal must equal "
            "the area marginal. Compare the coefficients of t^1 only."
        ),
        "necessary_endpoint_values": {"zero": "n^2", "full": 0, "high": 1},
        "all_three_endpoint_values_pass_through_order": FORMULA_MAX_ORDER,
        "level_one_candidate_fiber_size": 1,
        "area_one_fiber_size": "n",
        "marginal_obstruction_orders": list(range(2, FORMULA_MAX_ORDER + 1)),
        "candidate_surviving_all_n_at_least_2": False,
        "partner_candidates_constructed": 0,
        "saved_target_coefficients_used": False,
    }
    for row in area_one:
        n = row["order"]
        require(row["classified_path_count"] == n, row)
        require(row["statistic_values"][-1] == n * n - 1, row)
        require(endpoints[n - 1]["endpoints"]["high"]["statistic"] == 1, n)
    require(audit["marginal_obstruction_orders"] ==
            list(range(2, FORMULA_MAX_ORDER + 1)), audit)

    return {
        "metadata": {
            "round": 172,
            "section": 178,
            "title": "Stump reverse major and the Gaussian-marginal obstruction",
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "central_closure_zeta_or_balanced_rotation_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            # Keep the historical witness bytes unchanged. Citation erratum:
            # the definition is the paragraph before Example 2.31, not Definition 2.31.
            "literature_boundary": (
                "Stump's Definition 2.31 and Proposition 2.33 are explicit literature "
                "reproduction: the doubled type-B path major has Gaussian marginal in "
                "q^2. The direct level-one fiber proof, area-one closed formulas, and "
                "their use as an area-partner obstruction are project-internal analyses; "
                "public non-detection is not an external priority claim."
            ),
        },
        "definitions": {
            "path_set": "ballot N/E words of length 2n",
            "neg": "number of E steps",
            "descents": "one-based positions i with D_i D_(i+1)=EN (N<E)",
            "statistic": "m(D)=neg(D)+sum_EN(2n-i), half of Stump's doubled major",
            "reverse_major": "ordinary one-based EN-major of reverse(D)",
            "transition_identity": (
                "sum_NE(2n-i)-sum_EN(2n-i)=neg(D), by Abel summation and D_1=N"
            ),
            "literature_marginal": "sum_D x^m(D)=[2n choose n]_x",
            "area_one_words": (
                "A_(n,j)=(NE)^j NNEE (NE)^(n-j-2), 0<=j<=n-2; "
                "B_n=(NE)^(n-1)NN"
            ),
            "endpoint_words": {"zero": "(NE)^n", "full": "N^(2n)",
                               "high": "N^(2n-1)E"},
        },
        "exhaustive_orders": orders,
        "closed_form_endpoints": endpoints,
        "closed_form_area_one": area_one,
        "order_two_explicit_records": examples,
        "isolated_audit": audit,
        "summary": {
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "paths_checked": sum(row["paths_checked"] for row in orders),
            "transition_identity_checks": sum(row["transition_identity_checks"] for row in orders),
            "reverse_major_checks": sum(row["reverse_major_checks"] for row in orders),
            "gaussian_marginal_checks": len(orders),
            "joint_cells_checked": sum(row["joint_cells"] for row in orders),
            "joint_symmetric_orders": [row["order"] for row in orders if row["joint_symmetric"]],
            "area_marginal_match_orders": [row["order"] for row in orders
                                           if row["area_marginal_matches"]],
            "closed_form_endpoint_orders": len(endpoints),
            "closed_form_area_one_orders": len(area_one),
            "area_one_paths_checked": sum(row["classified_path_count"] for row in area_one),
            "marginal_obstructions": len(audit["marginal_obstruction_orders"]),
            "partner_candidates_constructed": 0,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "m(D) equals the ordinary EN-major of reverse(D) for every ballot word",
                "m(Z_n)=n^2, m(F_n)=0, and m(H_n)=1 for every n>=1",
                "m(D)=1 if and only if D=H_n=N^(2n-1)E",
                "for every n>=2, the area-one fiber has exactly n paths",
                "m(A_(n,j))=(n-1)^2+1+2j for 0<=j<=n-2, and m(B_n)=n^2-1",
                "the coefficient of t^1 forces one versus n paths, so m fails for every n>=2",
            ],
            "literature_reproduction": (
                "Stump Proposition 2.33 gives the doubled-major Gaussian marginal in q^2; "
                "after halving exponents this is [2n choose n]_q. This is not the area "
                "marginal and is not a new partner theorem."
            ),
            "finite_computation": (
                "Orders 1 through 7 are exhaustive. Endpoint and area-one formulas are "
                "replayed through order 50. These checks do not replace the general proofs."
            ),
            "saved_target_audit": (
                "No saved target polynomial is read or compared. The obstruction uses only "
                "q,t-symmetry, the fixed path statistic, and arbitrary-order path fibers."
            ),
            "does_not_exclude": [
                "statistics outside this fixed Stump reverse-major construction",
                "nonlinear or nonlocal statistics not equal to this fixed formula",
                "the existence of a natural area partner",
            ],
            "stop_rule": (
                "Do not scan reversal, complement, descent-weight, endpoint-repair, or "
                "other major variants to manufacture another candidate."
            ),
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
        "status": "ok", "round": 172, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
