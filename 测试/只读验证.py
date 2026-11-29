#!/usr/bin/env python3
"""只读复核旧 extra-multiplicity 与新 M4 见证，不导入项目模块。

仅用 Python 标准库独立实现路径合法性、Type B area 和两类覆盖边。
无 witness_kind 的旧见证仍按第 25 轮规则复核；M4_companion 按第 26 轮规则。
任意检查失败都抛出 VerificationError；python -O 不会跳过检查。
本程序不读取目标多项式，不调用构造器或求解器，也不写入任何文件。
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
from pathlib import Path


class VerificationError(ValueError):
    """保存见证未通过明确检查。"""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def path_area(word: object, expected_n: int | None = None) -> tuple[int, int]:
    """独立检查 Type B 路径并返回 (n, area)。"""
    require(isinstance(word, str), f"路径不是字符串：{word!r}")
    require(len(word) % 2 == 0 and word, f"路径长度不是正偶数：{word!r}")
    n = len(word) // 2
    if expected_n is not None:
        require(n == expected_n, f"路径阶数错误：期望 {expected_n}，得到 {n}")
    x = y = area = 0
    for index, step in enumerate(word):
        require(step in ("N", "E"), f"非法字母：{word!r} 的位置 {index}")
        if step == "N":
            capacity = y if y < n else 2 * n - y
            area += capacity - x
            y += 1
        else:
            x += 1
            require(y >= x, f"E 步越界：{word!r} 的位置 {index}")
    require(x + y == 2 * n, f"终点不在 x+y=2n：{word!r}")
    require(y >= x, f"终点不合法：{word!r}")
    return n, area


def cover_kind(lower: str, upper: str) -> str | None:
    """独立识别 EN→NE 或末步 E→N，不调用项目覆盖函数。"""
    if len(lower) != len(upper):
        return None
    if lower.endswith("E") and upper == lower[:-1] + "N":
        return "terminal_E_to_N"
    for i in range(len(lower) - 1):
        if lower[i:i + 2] != "EN":
            continue
        candidate = lower[:i] + "NE" + lower[i + 2:]
        if candidate == upper:
            return "EN_to_NE"
    return None


def expected_parameters(
    n: int, witness_kind: str = "extra_multiplicity"
) -> list[tuple[str, int, int, int]]:
    """独立转写成果.md 第29或30节的参数，而非导入构造器。"""
    require(witness_kind in ("extra_multiplicity", "M4_companion"),
            f"未知见证类型：{witness_kind!r}")
    require(isinstance(n, int) and n >= 6, f"当前见证只登记 n≥6，得到 {n!r}")
    square = (n - 1) ** 2
    result = [
        ("principal", 0, n * n + 1, 0),
        ("hybrid_boundary", 1, square, n - 1),
        ("modified_stable_missing", 2, square, n - 2),
        ("A", 3, square - 4, n - 1),
        ("modified_B", 2, square - 4, n),
        ("C", 3, square - 10, n + 2),
        ("D", 3, square - 6, n),
        ("E", 5, square - 10, n),
        ("F", 1, square + 8, n - 5),
        ("G", 1, square + 4, n - 3),
        ("H2", 1, square + 6, n - 4),
        ("J", 1, square + 2, n - 2),
        ("K2", 2, square + 2, n - 3),
        ("K3_reallocated", 2, square + 4, n - 4),
    ]
    if n >= 8:
        result.append(("K4_reallocated", 2, square + 6, n - 5))
    if n >= 9:
        result.append(("K5_reallocated", 2, square + 8, n - 6))
        for q in range(6, n - 2):
            result.append((f"K{q}", 2, square + 2 * q - 2, n - q - 1))
    result.append(("U2", 2, square, n - 2))
    if witness_kind == "M4_companion":
        result.append(("M4_q1", 4, square - 4, n - 2))
    return result


def expected_coverage(n: int, witness_kind: str = "extra_multiplicity") -> int:
    if witness_kind == "M4_companion":
        if n <= 7:
            return 16 * n * n - 30 * n + 4
        if n == 8:
            return 17 * n * n - 32 * n + 11
        return n ** 3 + 9 * n * n - 24 * n + 4
    if n <= 7:
        return 15 * n * n - 28 * n + 7
    if n == 8:
        return 16 * n * n - 30 * n + 14
    return n ** 3 + 8 * n * n - 22 * n + 7


def expected_chain_count(n: int, witness_kind: str = "extra_multiplicity") -> int:
    if witness_kind == "M4_companion":
        if n <= 7:
            return 16
        if n == 8:
            return 17
        return n + 10
    if n <= 7:
        return 15
    if n == 8:
        return 16
    return n + 9


def verify_case(case: object, witness_kind: str = "extra_multiplicity") -> dict:
    require(isinstance(case, dict), "case 不是对象")
    n = case.get("n")
    require(type(n) is int and 6 <= n <= 9, f"保存见证应只含六至九阶，得到 {n!r}")
    chains = case.get("chains")
    require(isinstance(chains, list), f"n={n}：chains 不是列表")
    expected = expected_parameters(n, witness_kind)
    section = 30 if witness_kind == "M4_companion" else 29
    require(len(chains) == len(expected) == expected_chain_count(n, witness_kind),
            f"n={n}：链数不符合第{section}节")
    actual_names = [item.get("name") if isinstance(item, dict) else None for item in chains]
    require(actual_names == [row[0] for row in expected],
            f"n={n}：链名称或顺序不符合声明：{actual_names!r}")

    occupied: set[str] = set()
    pair_count = 0
    vertices_checked = 0
    edges_checked = 0
    chain_sets: list[set[str]] = []
    for report, (name, m, length, r) in zip(chains, expected):
        require(isinstance(report, dict), f"n={n}：链记录不是对象")
        require(type(m) is int and type(length) is int and type(r) is int,
                f"n={n} {name}：内部参数类型错误")
        require((report.get("m"), report.get("L"), report.get("r")) == (m, length, r),
                f"n={n} {name}：(m,L,r) 与独立声明公式不符")
        require(report.get("saturated") is True, f"n={n} {name}：未声明饱和")
        words = report.get("paths")
        require(isinstance(words, list), f"n={n} {name}：paths 不是列表")
        require(len(words) == length, f"n={n} {name}：路径数不等于 L")
        require(len(set(words)) == length, f"n={n} {name}：链内有重复路径")
        require(length == n * n + 1 - 2 * r - 2 * m,
                f"n={n} {name}：长度与中心缺陷关系失败")

        areas = []
        for word in words:
            _, value = path_area(word, n)
            areas.append(value)
        require(areas == list(range(m, m + length)),
                f"n={n} {name}：area 不是从 m 开始的连续整数")
        require(words[0] == report.get("bottom") and words[-1] == report.get("top"),
                f"n={n} {name}：首尾字段与路径不符")
        for lower, upper, low_area, high_area in zip(words, words[1:], areas, areas[1:]):
            kind = cover_kind(lower, upper)
            require(kind is not None, f"n={n} {name}：非法覆盖边 {lower} → {upper}")
            require(high_area == low_area + 1,
                    f"n={n} {name}：覆盖边未使 area 增加 1")
            edges_checked += 1

        current = set(words)
        chain_sets.append(current)
        require(not (occupied & current), f"n={n} {name}：与前面链有交点")
        occupied.update(current)
        vertices_checked += length

    expected_pair_keys = []
    names = [row[0] for row in expected]
    for (left_index, left), (right_index, right) in itertools.combinations(enumerate(chain_sets), 2):
        require(not (left & right), f"n={n}：两两交集复核失败")
        expected_pair_keys.append(f"{names[left_index]}__{names[right_index]}")
        pair_count += 1
    covered = sum(map(len, chain_sets))
    require(covered == len(occupied) == expected_coverage(n, witness_kind),
            f"n={n}：覆盖顶点数公式失败")
    require(case.get("combined_vertices") == covered, f"n={n}：combined_vertices 不符")
    intersection_records = case.get("pairwise_intersections")
    require(isinstance(intersection_records, dict),
            f"n={n}：pairwise_intersections 不是逐对记录")
    require(set(intersection_records) == set(expected_pair_keys),
            f"n={n}：pairwise_intersections 的链对不完整")
    require(all(value == 0 for value in intersection_records.values()),
            f"n={n}：保存的非零交集与独立复核矛盾")
    require(case.get("pairwise_disjoint") is True, f"n={n}：pairwise_disjoint 字段错误")
    require(case.get("total_paths") == math.comb(2 * n, n),
            f"n={n}：总路径数字段错误")
    require(covered < math.comb(2 * n, n), f"n={n}：当前见证不应是完整分解")
    require(case.get("complete_decomposition") is False,
            f"n={n}：不得声明完整路径分解")
    require(case.get("complete_stable_zone") is False,
            f"n={n}：不得声明完整稳定区")
    complete_companion = n == 6 or n >= 9
    require(case.get("complete_principal_companion_sequence") is complete_companion,
            f"n={n}：完整主伴随序列声明应为 {complete_companion}；七、八阶存在错峰引入")
    require(case.get("additional_U2_partition_realized") is True,
            f"n={n}：U2 声明缺失")
    if witness_kind == "M4_companion":
        require(case.get("additional_M4_partition_realized") is True,
                f"n={n}：M4 声明缺失")
    return {
        "n": n,
        "chains": len(chains),
        "vertices": vertices_checked,
        "edges": edges_checked,
        "intersections": pair_count,
        "covered": covered,
        "total_paths": math.comb(2 * n, n),
    }


def verify_witness(path: Path, expected_sha256: str | None = None) -> dict:
    """读取并复核保存见证；任何失败均通过显式异常报告。"""
    raw_bytes = path.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    if expected_sha256 is not None:
        require(digest == expected_sha256.lower(),
                f"SHA-256 不符：{digest} != {expected_sha256.lower()}")
    raw = json.loads(raw_bytes)
    require(isinstance(raw, dict), "见证顶层不是对象")
    metadata = raw.get("metadata")
    require(isinstance(metadata, dict), "缺 metadata")
    require(metadata.get("general_recurrence_reads_target_coefficients") is False,
            "一般递推不得读取目标系数")
    require(metadata.get("solver_used") is False,
            "当前任意阶构造不得调用求解器")
    witness_kind = metadata.get("witness_kind", "extra_multiplicity")
    require(witness_kind in ("extra_multiplicity", "M4_companion"),
            f"不支持的见证类型：{witness_kind!r}")
    is_m4 = witness_kind == "M4_companion"

    cases = raw.get("cases")
    require(isinstance(cases, list), "cases 不是列表")
    require([case.get("n") for case in cases if isinstance(case, dict)] == [6, 7, 8, 9],
            "cases 应依次恰为六、七、八、九阶")
    reports = [verify_case(case, witness_kind) for case in cases]

    stable = raw.get("order_six_stable_status")
    require(isinstance(stable, dict), "缺六阶稳定区状态")
    realized_stable = 10 if is_m4 else 9
    require(stable.get("stable_strings_realized") == realized_stable,
            f"六阶应实现 {realized_stable} 个稳定 string")
    require(stable.get("expected_stable_strings") == 12,
            "六阶猜想稳定 string 总数应为 12")
    require(stable.get("complete_stable_zone") is False,
            "六阶不得声明完整稳定区")
    remaining = [{"m": 3, "L": 23, "multiplicity": 1},
                 {"m": 3, "L": 25, "multiplicity": 1}]
    if not is_m4:
        remaining.append({"m": 4, "L": 21, "multiplicity": 1})
    require(stable.get("remaining_multiset") == remaining,
            "六阶剩余稳定 string 多重集不符合相应轮次")

    u2_rows = raw.get("U2_parameter_regression")
    require(isinstance(u2_rows, list) and u2_rows, "缺 U2 参数回归")
    for row in u2_rows:
        require(isinstance(row, dict) and type(row.get("n")) is int,
                "U2 参数行格式错误")
        n = row["n"]
        require(n >= 6, "U2 只允许 n≥6")
        require(row.get("partition") == [2, 2] + [1] * (n - 6),
                f"n={n}：U2 分拆不是 (2,2,1^(r-4))")
        require(row.get("specified_second_partition_realized") is True,
                f"n={n}：缺第二指定分拆实现标记")
        require(row.get("all_largest_part_two_multiplicities_completed") is False,
                f"n={n}：不得声明完成所有最大部分为 2 的重数")

    if is_m4:
        m4_rows = raw.get("M4_parameter_regression")
        require(isinstance(m4_rows, list) and m4_rows, "缺 M4 参数回归")
        for row in m4_rows:
            require(isinstance(row, dict) and type(row.get("n")) is int,
                    "M4 参数行格式错误")
            n = row["n"]
            require(n >= 6, "M4 只允许 n≥6")
            require(row.get("partition") == [4] + [1] * (n - 6),
                    f"n={n}：M4 分拆不是 (4,1^(n-6))")
            require(row.get("specified_partition_realized") is True,
                    f"n={n}：缺 M4 指定分拆实现标记")
            require(row.get("complete_stable_zone") is False,
                    f"n={n}：M4 不得声明完整稳定区")

    return {
        "witness": str(path),
        "witness_kind": witness_kind,
        "sha256": digest,
        "cases": reports,
        "cases_checked": len(reports),
        "chains_checked": sum(row["chains"] for row in reports),
        "vertices_checked": sum(row["vertices"] for row in reports),
        "edges_checked": sum(row["edges"] for row in reports),
        "pairwise_intersections_checked": sum(row["intersections"] for row in reports),
        "order_six_stable_strings_realized": realized_stable,
        "target_polynomial_read": False,
        "project_modules_imported": False,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--expect-sha256", help="可选：同时核对见证的 SHA-256")
    args = parser.parse_args()
    try:
        result = verify_witness(args.witness, args.expect_sha256)
    except (VerificationError, OSError, json.JSONDecodeError) as exc:
        print(f"验证失败：{exc}", file=sys.stderr)
        raise SystemExit(1) from exc
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
