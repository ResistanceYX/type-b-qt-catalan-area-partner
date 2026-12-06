#!/usr/bin/env python3
"""第167轮标准库独立重放：原路径带号双对角秩与四条件配对。

不导入 typeb，不读取保存目标，不调用求解器，不写文件。路径由全二进制字
枚举和 ballot 过滤得到；四条件公式另用直接循环实现。普通与 -O 模式均使用
显式 require，逐字段及逐规范字节比较唯一正式见证。
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "signed-diagonal-dinv.json"
PAIR_TYPES = ("equal", "predecessor", "opposite", "opposite_predecessor")
BOUNDARY_PAIRS = ("LL", "LU", "UU")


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
    return height >= 0 and height % 2 == 0


def paths(n: int) -> list[str]:
    return ["".join(chars) for chars in itertools.product("NE", repeat=2 * n)
            if legal("".join(chars))]


def area_vector(word: str) -> list[int]:
    n = len(word) // 2
    x = y = 0
    result = []
    for char in word:
        if char == "N":
            result.append(min(y - x, 2 * n - x - y))
            y += 1
        else:
            x += 1
    return result


def empty_profile() -> dict:
    row = {"self_zero": 0, "self_one": 0}
    for kind in BOUNDARY_PAIRS:
        row[kind] = {name: 0 for name in PAIR_TYPES}
    return row


def profile_total(profile: dict) -> int:
    return (profile["self_zero"] + profile["self_one"] +
            sum(profile[kind][name]
                for kind in BOUNDARY_PAIRS for name in PAIR_TYPES))


def raw_ranks(word: str) -> tuple[list[int], str, list[list[int]]]:
    require(legal(word) and len(word) >= 2 and len(word) % 2 == 0, word)
    n = len(word) // 2
    x = y = 0
    ranks = []
    labels = []
    coordinates = []
    for char in word:
        if char == "N":
            if len(ranks) < n:
                ranks.append(y - x)
                labels.append("L")
            else:
                ranks.append(-(2 * n - x - y))
                labels.append("U")
            coordinates.append([x, y])
            y += 1
        else:
            x += 1
    require([abs(v) for v in ranks] == area_vector(word), word)
    return ranks, "".join(labels), coordinates


def direct_pairing(ranks: list[int]) -> int:
    value = 0
    for i, left in enumerate(ranks):
        for right in ranks[i + 1:]:
            value += left == right
            value += left == right - 1
            value += -left == right
            value += -left == right - 1
        value += left in (0, 1)
    return value


def typed_profile(ranks: list[int], labels: str) -> dict:
    profile = empty_profile()
    for i, left in enumerate(ranks):
        profile["self_zero"] += left == 0
        profile["self_one"] += left == 1
        for j in range(i + 1, len(ranks)):
            right = ranks[j]
            kind = labels[i] + labels[j]
            conditions = (left == right, left == right - 1,
                          -left == right, -left == right - 1)
            for name, condition in zip(PAIR_TYPES, conditions):
                profile[kind][name] += condition
    return profile


def record(word: str) -> dict:
    ranks, labels, coordinates = raw_ranks(word)
    profile = typed_profile(ranks, labels)
    statistic = profile_total(profile)
    require(statistic == direct_pairing(ranks), word)
    return {
        "word": word,
        "order": len(word) // 2,
        "k": len(ranks) - len(word) // 2,
        "area": sum(area_vector(word)),
        "signed_ranks": ranks,
        "boundary_labels": labels,
        "north_coordinates": coordinates,
        "pair_profile": profile,
        "statistic": statistic,
        "literature_formula_check": direct_pairing(ranks),
    }


def words(n: int) -> dict[str, str]:
    return {"zero": "NE" * n, "full": "N" * (2 * n),
            "high": "N" * (2 * n - 1) + "E"}


def values(n: int) -> dict[str, int]:
    return {"zero": n * n, "full": 1 if n == 1 else 4 * n - 2,
            "high": 1 if n == 1 else 4 if n == 2 else 4 * n - 5}


def necessary(n: int) -> dict[str, int]:
    return {"zero": n * n, "full": 0, "high": 1}


def expected_profile(name: str, n: int) -> dict:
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
    expected = values(n)
    required = necessary(n)
    result = {"order": n, "endpoints": {}}
    for name, word in words(n).items():
        item = record(word)
        profile = expected_profile(name, n)
        require(item["pair_profile"] == profile, (n, name))
        require(item["statistic"] == expected[name], (n, name))
        result["endpoints"][name] = {
            "word": word,
            "area": item["area"],
            "signed_ranks": item["signed_ranks"],
            "pair_profile": profile,
            "statistic": item["statistic"],
            "necessary_partner_value": required[name],
            "passes_necessary_value": item["statistic"] == required[name],
        }
    require(result["endpoints"]["full"]["pair_profile"]["self_zero"] == 1, n)
    result["full_origin_self_forces_positive"] = True
    result["full_endpoint_fails"] = not result["endpoints"]["full"]["passes_necessary_value"]
    result["high_endpoint_fails"] = not result["endpoints"]["high"]["passes_necessary_value"]
    require(result["full_endpoint_fails"], n)
    require(result["high_endpoint_fails"] == (n >= 2), n)
    return result


def order_census(n: int) -> dict:
    words_n = paths(n)
    joint = Counter()
    for word in words_n:
        item = record(word)
        joint[(item["area"], item["statistic"])] += 1
    certificate = endpoint_certificate(n)
    histogram = [[a, s, joint[(a, s)]] for a, s in sorted(joint)]
    require(sum(item[2] for item in histogram) == len(words_n), n)
    return {
        "order": n,
        "paths_checked": len(words_n),
        "literature_formula_checks": len(words_n),
        "joint_cells": len(histogram),
        "area_signed_dinv_histogram": histogram,
        "zero_endpoint_value": certificate["endpoints"]["zero"]["statistic"],
        "full_endpoint_value": certificate["endpoints"]["full"]["statistic"],
        "high_endpoint_value": certificate["endpoints"]["high"]["statistic"],
        "full_endpoint_fails": certificate["full_endpoint_fails"],
        "high_endpoint_fails": certificate["high_endpoint_fails"],
    }


def rebuild() -> dict:
    orders = [order_census(n) for n in range(1, 9)]
    formulas = [endpoint_certificate(n) for n in range(1, 51)]
    examples = [record(word) for word in
                ("NENENE", "NNEENN", "NENNEN", "NNNNEN")]
    audit = {
        "necessary_values_source": (
            "unique zero/full/high-area words and q,t-symmetry; no saved target file"
        ),
        "zero_endpoint_passes_through_order": 50,
        "full_endpoint_failure_orders": [n for n in range(1, 51)
                                          if formulas[n - 1]["full_endpoint_fails"]],
        "high_endpoint_failure_orders": [n for n in range(1, 51)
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
            "exhaustive_order_range": [1, 8],
            "paths_checked": sum(row["paths_checked"] for row in orders),
            "literature_formula_checks": sum(row["literature_formula_checks"]
                                               for row in orders),
            "joint_cells_checked": sum(row["joint_cells"] for row in orders),
            "closed_form_orders_checked": len(formulas),
            "zero_endpoint_passes": 50,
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


def main() -> None:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_WITNESS
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "见证不是规范字节")
    rebuilt = rebuild()
    require(saved == rebuilt, "独立端逐字段重建不一致")
    require(raw == canonical_bytes(rebuilt), "独立端规范字节不一致")
    print(json.dumps({
        "status": "ok", "mode": "independent-stdlib",
        "optimized": not __debug__, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": rebuilt["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
