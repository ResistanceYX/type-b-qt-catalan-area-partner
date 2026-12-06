#!/usr/bin/env python3
"""第168轮标准库独立重放：根理想—补滤子混合覆盖链。

不导入 typeb，不读取保存目标，不调用求解器，不写文件。路径由全二进制字
枚举和 ballot 过滤得到；混合链由显式三元组枚举得到。普通与 -O 模式均使用
显式 require，逐字段及逐规范字节比较唯一正式见证。
"""
from __future__ import annotations

import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "mixed-filter-chain.json"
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
    return height >= 0 and height % 2 == 0


def paths(n: int) -> list[str]:
    return ["".join(chars) for chars in itertools.product("NE", repeat=2 * n)
            if legal("".join(chars))]


def validate(word: str) -> int:
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    require(set(word) <= {"N", "E"}, word)
    x = y = 0
    for char in word:
        if char == "N":
            y += 1
        else:
            x += 1
        require(y >= x, (word, char, x, y))
    require(x + y == len(word), word)
    return len(word) // 2


def roots(n: int) -> frozenset[tuple[int, int]]:
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def area_cells(word: str) -> frozenset[tuple[int, int]]:
    n = len(word) // 2
    x = y = 0
    result = set()
    for char in word:
        if char == "N":
            capacity = min(y, 2 * n - y)
            for i in range(x, capacity):
                result.add((i, y))
            y += 1
        else:
            x += 1
    return frozenset(result)


def upper(cell: tuple[int, int], universe: frozenset[tuple[int, int]]) -> list:
    i, j = cell
    return [root for root in ((i - 1, j), (i, j + 1)) if root in universe]


def lower(cell: tuple[int, int], universe: frozenset[tuple[int, int]]) -> list:
    i, j = cell
    return [root for root in ((i + 1, j), (i, j - 1)) if root in universe]


def analyze(word: str) -> dict:
    n = validate(word)
    universe = roots(n)
    ideal = area_cells(word)
    require(ideal <= universe, word)
    for root in ideal:
        require(all(parent in ideal for parent in lower(root, universe)),
                (word, root, "not an ideal"))
    complement = universe - ideal
    for root in complement:
        require(all(child in complement for child in upper(root, universe)),
                (word, root, "not a filter"))
    edges = []
    triples = []
    for p in sorted(ideal):
        for q in upper(p, universe):
            if q in complement:
                edges.append([list(p), list(q)])
                for r in upper(q, universe):
                    if r in complement:
                        triples.append([list(p), list(q), list(r)])
    regrouped = 0
    for q in complement:
        entries = sum(p in ideal for p in lower(q, universe))
        exits = sum(r in complement for r in upper(q, universe))
        regrouped += entries * exits
    require(regrouped == len(triples), (word, regrouped, len(triples)))
    return {
        "word": word,
        "order": n,
        "area": len(ideal),
        "ideal": [list(root) for root in sorted(ideal)],
        "complement_filter": [list(root) for root in sorted(complement)],
        "coarea": len(complement),
        "crossing_edges": edges,
        "crossing_edge_count": len(edges),
        "mixed_chains": triples,
        "mixed_chain_count": len(triples),
        "boundary_activity_regrouping": regrouped,
        "statistic": len(complement) + len(triples),
    }


def record(word: str) -> dict:
    row = analyze(word)
    return {key: row[key] for key in (
        "word", "order", "area", "coarea", "crossing_edge_count",
        "mixed_chain_count", "statistic")}


def endpoint_words(n: int) -> dict[str, str]:
    require(type(n) is int and n >= 1, n)
    return {"zero": "NE" * n, "full": "N" * (2 * n),
            "high": "N" * (2 * n - 1) + "E"}


def endpoint_certificate(n: int) -> dict:
    words = endpoint_words(n)
    expected = {"zero": n * n, "full": 0, "high": 1}
    result = {"order": n, "endpoints": {}}
    for name, word in words.items():
        row = record(word)
        require(row["statistic"] == expected[name], (n, name, row))
        require(row["mixed_chain_count"] == 0, (n, name, row))
        result["endpoints"][name] = row
    return result


def area_one_word(n: int, i: int) -> str:
    require(type(n) is int and n >= 2 and type(i) is int and 0 <= i < n, (n, i))
    if i < n - 1:
        return "NE" * i + "NNEE" + "NE" * (n - i - 2)
    return "NE" * (n - 1) + "NN"


def area_one_formula(n: int, i: int) -> int:
    require(type(n) is int and n >= 2 and type(i) is int and 0 <= i < n, (n, i))
    if n == 2 or i == 0:
        return 1
    if i == 1:
        return 3
    if i == n - 1:
        return 2
    return 4


def area_one_certificate(n: int) -> dict:
    require(type(n) is int and n >= 2, n)
    counts = []
    values = []
    for i in range(n):
        word = area_one_word(n, i)
        row = analyze(word)
        expected = area_one_formula(n, i)
        require(row["area"] == 1 and row["ideal"] == [[i, i + 1]], (n, i, row))
        require(row["mixed_chain_count"] == expected, (n, i, row))
        require(row["statistic"] == n * n - 1 + expected, (n, i, row))
        counts.append(expected)
        values.append(row["statistic"])
    size = n * n
    if n == 2:
        require(Counter(counts) == Counter({1: 2}), counts)
    else:
        require(Counter(counts) == Counter({1: 1, 3: 1, 4: n - 3, 2: 1}), counts)
    require(min(values) == size and all(value > size - 1 for value in values), values)
    return {
        "order": n,
        "classified_path_count": n,
        "singleton_root_checks": n,
        "chain_counts": counts,
        "statistic_values": values,
        "minimum_statistic": size,
        "W_n_word": area_one_word(n, 0),
        "W_n_joint_cell": [1, size],
    }


def order_census(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    words = paths(n)
    expected_zero = set(endpoint_words(n).values())
    joint = Counter()
    zero_words = []
    for word in words:
        row = analyze(word)
        joint[(row["area"], row["statistic"])] += 1
        if row["mixed_chain_count"] == 0:
            zero_words.append(word)
        require((row["mixed_chain_count"] == 0) == (word in expected_zero),
                (n, word, row["mixed_chain_count"]))
    histogram = [[a, s, joint[(a, s)]] for a, s in sorted(joint)]
    require(sum(row[2] for row in histogram) == len(words), n)
    return {
        "order": n,
        "paths_checked": len(words),
        "mixed_chain_regrouping_checks": len(words),
        "joint_cells": len(histogram),
        "area_mixed_chain_histogram": histogram,
        "zero_mixed_words": sorted(zero_words),
    }


def rebuild() -> dict:
    orders = [order_census(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    endpoints = [endpoint_certificate(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    area_one = [area_one_certificate(n) for n in range(2, FORMULA_MAX_ORDER + 1)]
    examples = [analyze(word) for word in sorted(paths(2))]
    audit = {
        "necessary_conditions_source": (
            "unique full and near-full paths, the candidate endpoint formulas, "
            "and q,t-symmetry; no saved target coefficients"
        ),
        "necessary_endpoint_values": {"zero": "n^2", "full": 0, "high": 1},
        "all_three_endpoint_values_pass_through_order": FORMULA_MAX_ORDER,
        "full_transpose_obstruction_orders": [],
        "near_full_transpose_obstruction_orders": [],
        "candidate_surviving_all_n_at_least_2": False,
        "partner_candidates_constructed": 0,
    }
    for row in area_one:
        n = row["order"]
        size = n * n
        require(row["W_n_joint_cell"] == [1, size], row)
        require(endpoints[n - 1]["endpoints"]["full"]["statistic"] == 0, n)
        audit["full_transpose_obstruction_orders"].append(n)
        require(endpoints[n - 1]["endpoints"]["high"]["statistic"] == 1, n)
        require(row["minimum_statistic"] > size - 1, row)
        audit["near_full_transpose_obstruction_orders"].append(n)
    require(audit["full_transpose_obstruction_orders"] ==
            list(range(2, FORMULA_MAX_ORDER + 1)), audit)
    return {
        "metadata": {
            "round": 168,
            "section": 174,
            "title": "mixed ideal/filter cover chains and area-one obstruction",
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "central_closure_or_zeta_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Root ideals, complementary filters, and cover relations are classical. "
                "Public searches did not locate this exact mixed three-root chain "
                "statistic, its area-one census, and the two symmetry obstructions as "
                "one formulation; this is not a priority claim."
            ),
        },
        "definitions": {
            "path_set": "ballot N/E words of length 2n",
            "root_poset": "(i,j) with 0<=i<j and i+j<=2n-1",
            "root_order": "(i,j)<= (i',j') iff i'<=i and j'>=j",
            "upper_covers": "(i-1,j) and (i,j+1), when present",
            "ideal": "original path area cells I(D)",
            "filter": "F(D)=T_n minus I(D)",
            "mixed_chains": "triples p<dot q<dot r with p in I and q,r in F",
            "statistic": "|F| + number of mixed chains",
            "endpoint_words": {"zero": "(NE)^n", "full": "N^(2n)",
                               "high": "N^(2n-1)E"},
            "area_one_words": (
                "(NE)^i NNEE (NE)^(n-i-2) for 0<=i<=n-2; "
                "(NE)^(n-1) NN for i=n-1"
            ),
        },
        "exhaustive_orders": orders,
        "closed_form_endpoints": endpoints,
        "closed_form_area_one": area_one,
        "order_two_explicit_records": examples,
        "isolated_audit": audit,
        "summary": {
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "paths_checked": sum(row["paths_checked"] for row in orders),
            "mixed_chain_regrouping_checks": sum(
                row["mixed_chain_regrouping_checks"] for row in orders),
            "joint_cells_checked": sum(row["joint_cells"] for row in orders),
            "zero_mixed_paths_checked": sum(len(row["zero_mixed_words"]) for row in orders),
            "closed_form_endpoint_orders": len(endpoints),
            "closed_form_area_one_orders": len(area_one),
            "area_one_paths_checked": sum(row["classified_path_count"] for row in area_one),
            "full_transpose_obstructions": len(audit["full_transpose_obstruction_orders"]),
            "near_full_transpose_obstructions": len(
                audit["near_full_transpose_obstruction_orders"]),
            "partner_candidates_constructed": 0,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "M(D) is nonnegative and vanishes exactly on Z_n,F_n,H_n",
                "s_mc(Z_n)=n^2, s_mc(F_n)=0, and s_mc(H_n)=1 for every n>=1",
                "the n area-one ideals are exactly the singletons {(i,i+1)}",
                "for n=2 the area-one chain counts are 1,1",
                "for n>=3 they are 1,3,4,...,4,2, with n-3 entries equal to 4",
                "W_n=NNEE(NE)^(n-2) has joint cell (1,n^2) for every n>=2",
                "unique full-area F_n excludes its transpose (n^2,1)",
                "unique near-full H_n forces (1,n^2-1), but every area-one value is >=n^2",
                "the candidate is excluded for every n>=2",
            ],
            "finite_computation": (
                "Orders 1 through 7 are exhaustive; endpoint and area-one formulas are "
                "replayed through order 50.  These computations verify implementations "
                "and are not substitutes for the arbitrary-order proofs."
            ),
            "saved_target_audit": (
                "Exploratory comparison after fixing the construction found agreement "
                "at n=1 and failure at n=2,3,4.  It is not an input to this witness."
            ),
            "does_not_exclude": [
                "other chain lengths, weights, or endpoint repairs not defined here",
                "nonlinear or nonlocal statistics",
                "central-closure, balanced-word, or other direct-path constructions",
                "the existence of a natural area partner",
            ],
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }


def main() -> None:
    path = DEFAULT_WITNESS
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = rebuild()
    require(saved == rebuilt, "independent field mismatch")
    require(raw == canonical_bytes(rebuilt), "independent byte mismatch")
    print(json.dumps({
        "status": "ok", "round": 168, "independent": True,
        "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": rebuilt["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
