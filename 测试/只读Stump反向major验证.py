#!/usr/bin/env python3
"""第172轮标准库独立重放：Stump 反向双倍 major 的一半。

不导入 typeb，不读取保存目标，不调用求解器，不写文件。路径由全二进制字
枚举和 ballot 过滤得到；Gaussian 边际由所有平衡二进制字的普通 EN-major
独立枚举，不复制主端 q-Pascal。普通与 -O 均使用显式检查，并逐字段、逐规范
字节比较候选或唯一正式见证。可选首参数只指定只读见证路径。
"""
from __future__ import annotations

import hashlib
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "stump-reverse-major.json"
EXHAUSTIVE_MAX_ORDER = 7
FORMULA_MAX_ORDER = 50


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ValueError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def legal(word: str) -> bool:
    height = 0
    for char in word:
        height += 1 if char == "N" else -1
        if height < 0:
            return False
    return True


def paths(n: int) -> list[str]:
    result = []
    for chars in itertools.product("NE", repeat=2 * n):
        word = "".join(chars)
        if legal(word):
            result.append(word)
    return result


def validate(word: str) -> int:
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    require(set(word) <= {"N", "E"}, word)
    height = 0
    for char in word:
        height += 1 if char == "N" else -1
        require(height >= 0, (word, char, height))
    return len(word) // 2


def area(word: str) -> int:
    n = validate(word)
    east = north = 0
    result = 0
    for char in word:
        if char == "N":
            result += min(north, 2 * n - north) - east
            north += 1
        else:
            east += 1
    require(result >= 0, (word, result))
    return result


def en_descent_positions(word: str) -> list[int]:
    validate(word)
    return [i for i in range(1, len(word)) if word[i - 1:i + 1] == "EN"]


def weighted_transition_major(word: str, transition: str) -> int:
    n = validate(word)
    require(transition in ("NE", "EN"), transition)
    return sum(2 * n - i for i in range(1, 2 * n)
               if word[i - 1:i + 1] == transition)


def direct_statistic(word: str) -> int:
    n = validate(word)
    return word.count("E") + sum(2 * n - i for i in en_descent_positions(word))


def reverse_major(word: str) -> int:
    validate(word)
    rev = word[::-1]
    return sum(i for i in range(1, len(rev)) if rev[i - 1:i + 1] == "EN")


def path_record(word: str) -> dict:
    n = validate(word)
    ne = weighted_transition_major(word, "NE")
    en = weighted_transition_major(word, "EN")
    direct = direct_statistic(word)
    reverse = reverse_major(word)
    require(ne - en == word.count("E"), (word, ne, en))
    require(direct == reverse, (word, direct, reverse))
    return {
        "word": word,
        "order": n,
        "area": area(word),
        "east_count": word.count("E"),
        "en_descent_positions": en_descent_positions(word),
        "weighted_ne_major": ne,
        "weighted_en_major": en,
        "statistic": direct,
        "reverse_major": reverse,
    }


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
        return [2 * k for k in range(1, n)]
    r = n - j - 2
    return ([2 * k for k in range(1, j + 1)]
            + [2 * j + 4 + 2 * ell for ell in range(r)])


def area_one_formula(n: int, j: int) -> int:
    require(type(n) is int and n >= 2 and type(j) is int and 0 <= j < n, (n, j))
    if j == n - 1:
        return n * n - 1
    return n * n - 2 * n + 2 + 2 * j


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


def balanced_gaussian_coefficients(n: int) -> list[int]:
    """Distribution of ordinary EN-major over all words with n N's and n E's."""
    require(type(n) is int and n >= 1, n)
    counts = Counter()
    for north_positions in itertools.combinations(range(2 * n), n):
        chars = ["E"] * (2 * n)
        for position in north_positions:
            chars[position] = "N"
        word = "".join(chars)
        major = sum(i for i in range(1, 2 * n) if word[i - 1:i + 1] == "EN")
        counts[major] += 1
    require(sum(counts.values()) == math_comb(2 * n, n), n)
    return [counts[i] for i in range(n * n + 1)]


def math_comb(n: int, k: int) -> int:
    """Small standard-library-only binomial, independently of the main module."""
    require(type(n) is int and type(k) is int and 0 <= k <= n, (n, k))
    k = min(k, n - k)
    numerator = denominator = 1
    for i in range(1, k + 1):
        numerator *= n - k + i
        denominator *= i
    require(numerator % denominator == 0, (n, k))
    return numerator // denominator


def verify_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    words = paths(n)
    require(len(words) == math_comb(2 * n, n), n)
    joint = Counter()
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
    for (path_area, value), count in joint.items():
        area_marginal[path_area] += count
        statistic_marginal[value] += count
    gaussian = balanced_gaussian_coefficients(n)
    require(len(gaussian) == n * n + 1, (n, len(gaussian)))
    require([statistic_marginal[i] for i in range(n * n + 1)] == gaussian,
            (n, statistic_marginal, gaussian))
    require(statistic_marginal[1] == 1 and area_marginal[1] == n, n)

    transposed = Counter({(value, path_area): count
                          for (path_area, value), count in joint.items()})
    cells = sorted(set(joint) | set(transposed))
    asymmetric = [[path_area, value, joint[(path_area, value)],
                   transposed[(path_area, value)]]
                  for path_area, value in cells
                  if joint[(path_area, value)] != transposed[(path_area, value)]]
    histogram = [[path_area, value, count]
                 for (path_area, value), count in sorted(joint.items())]
    return {
        "order": n,
        "paths_checked": len(words),
        "transition_identity_checks": len(words),
        "reverse_major_checks": len(words),
        "joint_cells": len(histogram),
        "joint_histogram": histogram,
        "area_marginal": [[i, area_marginal[i]] for i in range(n * n + 1)],
        "statistic_marginal": [[i, statistic_marginal[i]] for i in range(n * n + 1)],
        "gaussian_binomial_coefficients": gaussian,
        "gaussian_marginal_matches": True,
        "area_marginal_matches": area_marginal == statistic_marginal,
        "joint_symmetric": not asymmetric,
        "asymmetric_cell_count": len(asymmetric),
        "asymmetry_l1": sum(abs(row[2] - row[3]) for row in asymmetric),
        "first_asymmetric_cells": asymmetric[:8],
        "level_one_words": level_one,
        "area_one_words": sorted(area_one),
    }


def rebuild() -> dict:
    orders = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    endpoints = [endpoint_certificate(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    area_one = [area_one_certificate(n) for n in range(2, FORMULA_MAX_ORDER + 1)]
    examples = [path_record(word) for word in paths(2)]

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


def main() -> None:
    require(len(sys.argv) <= 2, "usage: independent replay [witness.json]")
    witness = Path(sys.argv[1]) if len(sys.argv) == 2 else DEFAULT_WITNESS
    raw = witness.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = rebuild()
    require(saved == rebuilt, "independent field mismatch")
    require(raw == canonical_bytes(rebuilt), "independent byte mismatch")
    print(json.dumps({
        "status": "ok", "round": 172, "mode": "independent-stdlib",
        "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": rebuilt["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
