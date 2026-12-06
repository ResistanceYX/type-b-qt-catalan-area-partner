#!/usr/bin/env python3
"""第170轮标准库独立重放：NC、Kreweras 对偶面积与端点障碍。

不导入 typeb，不读取保存目标，不调用求解器，不写文件。带号排列由逐位置
无重复递归生成；群运算用完整带号点字典；反射长度用 Mov(w) 的有理矩阵秩，
而主端使用循环计数。路径由全二进制字及 ballot 过滤独立生成。普通与 -O
模式均使用显式 require，并逐字段、逐规范字节比较唯一正式见证。
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "kreweras-dual-area.json"
EXHAUSTIVE_MAX_ORDER = 6
GROUP_CERTIFICATE_MAX_ORDER = 4
FORMULA_MAX_ORDER = 50


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ValueError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def valid(w: tuple[int, ...]) -> int:
    require(type(w) is tuple and len(w) >= 1, w)
    require(all(type(x) is int and x for x in w), w)
    require({abs(x) for x in w} == set(range(1, len(w) + 1)), w)
    return len(w)


def signed_words(n: int):
    require(type(n) is int and n >= 1, n)
    def visit(prefix: tuple[int, ...], used: set[int]):
        if len(prefix) == n:
            yield prefix
            return
        for absolute in range(1, n + 1):
            if absolute in used:
                continue
            for sign in (1, -1):
                yield from visit(prefix + (sign * absolute,), used | {absolute})
    yield from visit((), set())


def table(w: tuple[int, ...]) -> dict[int, int]:
    n = valid(w)
    result = {i: w[i - 1] for i in range(1, n + 1)}
    result.update({-i: -w[i - 1] for i in range(1, n + 1)})
    return result


def evaluate(w: tuple[int, ...], point: int) -> int:
    n = valid(w)
    require(type(point) is int and 1 <= abs(point) <= n, (w, point))
    return table(w)[point]


def product(w: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
    n = valid(w)
    require(valid(v) == n, (w, v))
    ww, vv = table(w), table(v)
    return tuple(ww[vv[i]] for i in range(1, n + 1))


@lru_cache(maxsize=None)
def invert(w: tuple[int, ...]) -> tuple[int, ...]:
    n = valid(w)
    action = table(w)
    answer = []
    for i in range(1, n + 1):
        source = next(j for j in range(1, n + 1) if abs(action[j]) == i)
        answer.append(source if action[source] == i else -source)
    return tuple(answer)


def unit(n: int) -> tuple[int, ...]:
    return tuple(range(1, n + 1))


def long_cycle(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 1, n)
    return tuple(range(2, n + 1)) + (-1,)


def longest(n: int) -> tuple[int, ...]:
    return tuple(-i for i in range(1, n + 1))


@lru_cache(maxsize=None)
def reverse_negative_entries(w: tuple[int, ...]) -> tuple[int, ...]:
    valid(w)
    answer = list(w)
    positions = [i for i, x in enumerate(answer) if x < 0]
    values = [answer[i] for i in positions][::-1]
    for position, value in zip(positions, values):
        answer[position] = value
    return tuple(answer)


def length_s(w: tuple[int, ...]) -> int:
    valid(w)
    inversions = sum(1 for i, x in enumerate(w) for y in w[i + 1:] if x > y)
    return inversions + sum(-x for x in w if x < 0)


@lru_cache(maxsize=None)
def length_t(w: tuple[int, ...]) -> int:
    """Independent Brady--Watt formula l_T(w)=rank(w-id)=dim Mov(w)."""
    n = valid(w)
    action = table(w)
    matrix = []
    for row in range(1, n + 1):
        entries = []
        for column in range(1, n + 1):
            image = action[column]
            coefficient = 1 if image == row else -1 if image == -row else 0
            entries.append(Fraction(coefficient - int(row == column)))
        matrix.append(entries)
    rank = 0
    pivot_row = 0
    for column in range(n):
        pivot = next((r for r in range(pivot_row, n) if matrix[r][column]), None)
        if pivot is None:
            continue
        matrix[pivot_row], matrix[pivot] = matrix[pivot], matrix[pivot_row]
        divisor = matrix[pivot_row][column]
        matrix[pivot_row] = [x / divisor for x in matrix[pivot_row]]
        for r in range(n):
            if r != pivot_row and matrix[r][column]:
                factor = matrix[r][column]
                matrix[r] = [x - factor * y
                             for x, y in zip(matrix[r], matrix[pivot_row])]
        rank += 1
        pivot_row += 1
        if pivot_row == n:
            break
    return rank


@lru_cache(maxsize=None)
def complement(w: tuple[int, ...]) -> tuple[int, ...]:
    return product(long_cycle(len(w)), invert(w))


def noncrossing(w: tuple[int, ...]) -> bool:
    return length_t(w) + length_t(complement(w)) == len(w)


def ballot(word: str) -> bool:
    height = 0
    for char in word:
        height += 1 if char == "N" else -1
        if height < 0:
            return False
    return True


def paths(n: int) -> list[str]:
    return ["".join(chars) for chars in itertools.product("NE", repeat=2 * n)
            if ballot("".join(chars))]


def path_area(word: str) -> int:
    n = len(word) // 2
    require(len(word) == 2 * n and ballot(word), word)
    x = y = result = 0
    for char in word:
        if char == "N":
            result += min(y, 2 * n - y) - x
            y += 1
        else:
            x += 1
    require(result >= 0, (word, result))
    return result


def record(w: tuple[int, ...]) -> dict:
    n = valid(w)
    require(noncrossing(w), w)
    dual = complement(w)
    require(noncrossing(dual), (w, dual))
    area = length_s(reverse_negative_entries(w))
    statistic = length_s(reverse_negative_entries(dual))
    require(0 <= area <= n * n and 0 <= statistic <= n * n, (w, area, statistic))
    return {
        "order": n,
        "w": list(w),
        "rev_w": list(reverse_negative_entries(w)),
        "original_area": area,
        "kreweras_w": list(dual),
        "rev_kreweras_w": list(reverse_negative_entries(dual)),
        "statistic": statistic,
        "reflection_length": length_t(w),
        "dual_reflection_length": length_t(dual),
    }


def group_check(n: int) -> dict:
    require(type(n) is int and 1 <= n <= GROUP_CERTIFICATE_MAX_ORDER, n)
    e, c, w0 = unit(n), long_cycle(n), longest(n)
    count = 0
    for w in signed_words(n):
        wi = invert(w)
        require(product(w, wi) == e and product(wi, w) == e, (n, w, wi))
        require(invert(wi) == w, (n, w, wi))
        require(product(w, e) == w and product(e, w) == w, (n, w))
        require(reverse_negative_entries(reverse_negative_entries(w)) == w, (n, w))
        require(length_s(wi) == length_s(w), (n, w))
        require(length_t(wi) == length_t(w), (n, w))
        count += 1
    require(evaluate(c, n) == -1, (n, c))
    require(evaluate(c, -1) == (1 if n == 1 else -2), (n, c))
    require(length_s(c) == n and length_t(c) == n, (n, c))
    require(length_s(w0) == n * n and length_t(w0) == n, (n, w0))
    require(noncrossing(e) and noncrossing(c), n)
    return {"order": n, "signed_permutations_checked": count,
            "inverse_composition_checks": 2 * count,
            "rev_involution_checks": count}


def endpoint_representatives(n: int) -> dict[str, tuple[int, ...]]:
    require(type(n) is int and n >= 1, n)
    return {"zero": unit(n), "full": reverse_negative_entries(longest(n))}


def endpoint_check(n: int) -> dict:
    require(type(n) is int and n >= 1, n)
    result = {"order": n, "endpoints": {}}
    expected = {
        "zero": {"original_area": 0, "statistic": n,
                 "w": list(unit(n)), "kreweras_w": list(long_cycle(n))},
        "full": {"original_area": n * n, "statistic": n * n - 1,
                 "w": list(range(-n, 0)),
                 "kreweras_w": [1] + list(range(-n, -1))},
    }
    for name, w in endpoint_representatives(n).items():
        row = record(w)
        for key, value in expected[name].items():
            require(row[key] == value, (n, name, key, row[key], value))
        row["necessary_partner_value"] = n * n if name == "zero" else 0
        row["necessary_endpoint_passes"] = row["statistic"] == row["necessary_partner_value"]
        result["endpoints"][name] = row
    full_dual_rev = result["endpoints"]["full"]["rev_kreweras_w"]
    require(full_dual_rev == [1] + list(range(-2, -n - 1, -1)), (n, full_dual_rev))
    return result


def order_census(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    scanned = 0
    nc = []
    for w in signed_words(n):
        scanned += 1
        if noncrossing(w):
            nc.append(w)
    require(len(nc) == math.comb(2 * n, n), (n, len(nc)))
    nc_set = set(nc)
    original_marginal: Counter = Counter()
    dual_marginal: Counter = Counter()
    joint: Counter = Counter()
    for w in nc:
        dual = complement(w)
        require(dual in nc_set, (n, w, dual))
        area = length_s(reverse_negative_entries(w))
        statistic = length_s(reverse_negative_entries(dual))
        original_marginal[area] += 1
        dual_marginal[statistic] += 1
        joint[area, statistic] += 1
    path_marginal = Counter(path_area(word) for word in paths(n))
    require(original_marginal == path_marginal, (n, original_marginal, path_marginal))
    require(min(original_marginal) == 0 and max(original_marginal) == n * n, n)
    return {
        "order": n,
        "signed_permutations_scanned": scanned,
        "nc_count": len(nc),
        "expected_nc_count": math.comb(2 * n, n),
        "kreweras_closure_checks": len(nc),
        "area_range": [min(original_marginal), max(original_marginal)],
        "original_area_marginal_matches_paths": True,
        "dual_area_marginal_matches_original": dual_marginal == original_marginal,
        "original_area_histogram": [[a, original_marginal[a]] for a in sorted(original_marginal)],
        "dual_area_histogram": [[s, dual_marginal[s]] for s in sorted(dual_marginal)],
        "area_dual_histogram": [[a, s, joint[a, s]] for a, s in sorted(joint)],
        "joint_cells": len(joint),
    }


def rebuild() -> dict:
    groups = [group_check(n) for n in range(1, GROUP_CERTIFICATE_MAX_ORDER + 1)]
    orders = [order_census(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    endpoints = [endpoint_check(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    examples = [record(w) for w in signed_words(2) if noncrossing(w)]
    audit = {
        "necessary_conditions_source": (
            "Stump area transport, unique Coxeter-length extrema, and the necessary "
            "zero/full partner endpoint values; no saved target coefficients"
        ),
        "necessary_endpoint_values": {"zero": "n^2", "full": 0},
        "zero_endpoint_obstruction_orders": [],
        "full_endpoint_obstruction_orders": [],
        "candidate_surviving_all_n_at_least_2": False,
        "partner_candidates_constructed": 0,
        "ordinary_rowmotion_area_distinction": (
            "Rowmotion sends the full root ideal to the empty ideal, whose area is 0; "
            "the fixed Kreweras--Stump composite has value n^2-1 there instead."
        ),
    }
    for row in endpoints:
        n = row["order"]
        if n >= 2:
            require(not row["endpoints"]["zero"]["necessary_endpoint_passes"], n)
            require(not row["endpoints"]["full"]["necessary_endpoint_passes"], n)
            audit["zero_endpoint_obstruction_orders"].append(n)
            audit["full_endpoint_obstruction_orders"].append(n)
    require(audit["zero_endpoint_obstruction_orders"] ==
            list(range(2, FORMULA_MAX_ORDER + 1)), audit)
    require(audit["full_endpoint_obstruction_orders"] ==
            list(range(2, FORMULA_MAX_ORDER + 1)), audit)
    return {
        "metadata": {
            "round": 170,
            "section": 176,
            "title": "Kreweras dual area and the two Coxeter-length endpoint obstructions",
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "central_closure_or_zeta_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Stump theorem 2.48 and proposition 2.58 supply the area transport; "
                "Armstrong--Stump--Thomas supply K(w)=c w^(-1) and its relation to "
                "rowmotion. These are explicit literature reproductions. The two "
                "endpoint evaluations are direct consequences, not a priority claim."
            ),
        },
        "definitions": {
            "signed_permutation": "w(-i)=-w(i), represented by [w(1),...,w(n)]",
            "coxeter_element": "c=(1,2,...,n,-1)=[2,...,n,-1]",
            "rev": "reverse the negative subsequence of one-line notation",
            "coxeter_length": "inv([w_1,...,w_n])-sum_{w_i<0}w_i",
            "reflection_length": "n minus the number of positive paired cycles",
            "NC": "{w:l_T(w)+l_T(c w^(-1))=n}",
            "kreweras": "K(w)=c w^(-1)",
            "stump_transport": (
                "Phi(I(D)) lies in rev(NC); w(D)=rev(Phi(I(D))); "
                "area(D)=l_S(Phi(I(D)))=l_S(rev(w(D)))"
            ),
            "statistic": "s_kd(D)=l_S(rev(K(w(D))))",
            "zero_full_nc_representatives": {
                "zero": "e=[1,...,n]", "full": "rev(w0)=[-n,...,-1]"
            },
        },
        "group_certificates": groups,
        "exhaustive_orders": orders,
        "closed_form_endpoints": endpoints,
        "order_two_explicit_records": examples,
        "isolated_audit": audit,
        "summary": {
            "group_certificate_order_range": [1, GROUP_CERTIFICATE_MAX_ORDER],
            "group_signed_permutations_checked": sum(
                row["signed_permutations_checked"] for row in groups),
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "signed_permutations_scanned": sum(row["signed_permutations_scanned"] for row in orders),
            "nc_elements_checked": sum(row["nc_count"] for row in orders),
            "kreweras_closure_checks": sum(row["kreweras_closure_checks"] for row in orders),
            "joint_cells_checked": sum(row["joint_cells"] for row in orders),
            "closed_form_endpoint_orders": len(endpoints),
            "zero_endpoint_obstructions": len(audit["zero_endpoint_obstruction_orders"]),
            "full_endpoint_obstructions": len(audit["full_endpoint_obstruction_orders"]),
            "partner_candidates_constructed": 0,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "Stump transport makes e and rev(w0) the NC representatives of the zero and full ideals",
                "K(e)=c and l_S(rev(c))=l_S(c)=n",
                "for u=rev(w0)=[-n,...,-1], u^(-1)=u and K(u)=[1,-n,...,-2]",
                "rev(K(u))=[1,-2,...,-n] has Coxeter length n^2-1",
                "s_kd(Z_n)=n and s_kd(F_n)=n^2-1 for every n>=1",
                "the candidate fails both necessary endpoint conditions for every n>=2",
                "at the full ideal the candidate differs from area after ordinary root-poset rowmotion",
            ],
            "finite_computation": (
                "Group axioms and the two lengths are replayed through order 4; NC and "
                "joint distributions are enumerated through order 6; endpoint formulas "
                "are replayed through order 50. These checks do not replace the proofs."
            ),
            "finite_dual_marginal_observation": (
                "The dual and original one-variable area marginals agree through order 6. "
                "No arbitrary-order equality or area-partner conclusion is inferred."
            ),
            "saved_target_audit": (
                "An isolated comparison after fixing the construction is restricted to "
                "orders 1 through 4 in the round test. It is not an input to this witness."
            ),
            "does_not_exclude": [
                "other noncrossing models, bijections, or statistics not defined here",
                "constructions obtained by changing the fixed Coxeter/Kreweras convention",
                "nonlocal or nonlinear statistics outside this fixed composite",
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
    raw = DEFAULT_WITNESS.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = rebuild()
    require(saved == rebuilt, "independent field mismatch")
    require(raw == canonical_bytes(rebuilt), "independent byte mismatch")
    print(json.dumps({
        "status": "ok", "round": 170, "mode": "independent-stdlib",
        "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": rebuilt["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
