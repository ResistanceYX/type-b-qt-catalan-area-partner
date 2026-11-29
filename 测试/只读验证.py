#!/usr/bin/env python3
"""只读复核 extra-multiplicity、M4 与 M3 联合见证，不导入项目模块。

仅用 Python 标准库独立实现路径合法性、Type B area 和两类覆盖边。
无 witness_kind 的旧见证仍按第 25 轮规则复核；M4_companion 按第 26 轮规则；
M3_joint 按第 27 轮规则。任意检查失败都抛出 VerificationError；python -O
不会跳过检查。本程序不读取目标多项式，不调用构造器或求解器，也不写入文件。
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
    """独立转写成果.md 第29—31节的参数，而非导入构造器。"""
    require(witness_kind in ("extra_multiplicity", "M4_companion", "M3_joint"),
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
    if witness_kind in ("M4_companion", "M3_joint"):
        result.append(("M4_q1", 4, square - 4, n - 2))
    if witness_kind == "M3_joint":
        result.append(("M3_q1", 3, square - 2, n - 2))
        result.append(("M3_q2", 3, square, n - 3))
    return result


def expected_coverage(n: int, witness_kind: str = "extra_multiplicity") -> int:
    if witness_kind == "M3_joint":
        if n <= 7:
            return 18 * n * n - 34 * n + 4
        if n == 8:
            return 19 * n * n - 36 * n + 11
        return n ** 3 + 11 * n * n - 28 * n + 4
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
    if witness_kind == "M3_joint":
        if n <= 7:
            return 18
        if n == 8:
            return 19
        return n + 12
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
    section = {"M3_joint": 31, "M4_companion": 30}.get(witness_kind, 29)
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
    if witness_kind in ("M4_companion", "M3_joint"):
        require(case.get("additional_M4_partition_realized") is True,
                f"n={n}：M4 声明缺失")
    if witness_kind == "M3_joint":
        require(case.get("additional_M3_q1_partition_realized") is True,
                f"n={n}：M3_q1 声明缺失")
        require(case.get("additional_M3_q2_partition_realized") is True,
                f"n={n}：M3_q2 声明缺失")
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
    require(witness_kind in ("extra_multiplicity", "M4_companion", "M3_joint"),
            f"不支持的见证类型：{witness_kind!r}")
    is_m4 = witness_kind == "M4_companion"
    is_m3 = witness_kind == "M3_joint"
    if is_m3:
        require(metadata.get("finite_discovery_solver_used") is True,
                "第27轮必须保留有限 MILP 发现来源")

    cases = raw.get("cases")
    require(isinstance(cases, list), "cases 不是列表")
    require([case.get("n") for case in cases if isinstance(case, dict)] == [6, 7, 8, 9],
            "cases 应依次恰为六、七、八、九阶")
    reports = [verify_case(case, witness_kind) for case in cases]

    stable = raw.get("order_six_stable_status")
    require(isinstance(stable, dict), "缺六阶稳定区状态")
    realized_stable = 12 if is_m3 else 10 if is_m4 else 9
    require(stable.get("stable_strings_realized") == realized_stable,
            f"六阶应实现 {realized_stable} 个稳定 string")
    require(stable.get("expected_stable_strings") == 12,
            "六阶猜想稳定 string 总数应为 12")
    require(stable.get("complete_stable_zone") is False,
            "六阶不得声明完整稳定区")
    if is_m3:
        remaining = []
        require(stable.get("parameter_multiset_only") is True,
                "第27轮六阶结论仅为参数多重集实现")
        require(stable.get("stable_partition_formula_proved") is False,
                "稳定分拆公式仍不得登记为已证明")
    else:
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

    if is_m4 or is_m3:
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

    affine_records_checked = 0
    if is_m3:
        m3_rows = raw.get("M3_parameter_regression")
        require(isinstance(m3_rows, list) and m3_rows, "缺 M3 参数回归")
        expected_row_keys = [
            (n, family)
            for n in range(6, m3_rows[-1].get("n", 5) + 1)
            for family in ("M3_q1", "M3_q2")
        ]
        require([(row.get("n"), row.get("family")) for row in m3_rows]
                == expected_row_keys, "M3 参数回归的阶数或族顺序错误")
        for row in m3_rows:
            n, family = row["n"], row["family"]
            offset = 5 if family == "M3_q1" else 6
            require(row.get("partition") == [3] + [1] * (n - offset),
                    f"n={n} {family}：指定 hook 分拆错误")
            require(row.get("specified_partition_realized") is True,
                    f"n={n} {family}：缺指定分拆实现标记")
            require(row.get("stable_partition_formula_proved") is False
                    and row.get("complete_stable_zone") is False,
                    f"n={n} {family}：稳定区结论越界")

        certificate = raw.get("affine_disjointness_certificate")
        require(isinstance(certificate, dict), "缺任意阶仿射不相交证书")
        require(certificate.get("minimum_n") == 10
                and certificate.get("new_segments") == 24
                and certificate.get("unchanged_segments") == 63
                and certificate.get("same_E_segment_pairs") == 1008
                and certificate.get("new_new_same_E_pairs") == 157
                and certificate.get("new_unchanged_same_E_pairs") == 851
                and certificate.get("all_real_infeasible") is True
                and certificate.get("finite_regression_not_used_as_proof") is True,
                "仿射证书的范围、计数或证据标签错误")
        pair_rows = certificate.get("pair_certificates")
        require(isinstance(pair_rows, list) and len(pair_rows) == 1008,
                "仿射证书应含1008项逐对记录")
        require(sum(row.get("E") == 3 for row in pair_rows) == 833
                and sum(row.get("E") == 2 for row in pair_rows) == 175,
                "仿射证书的两 E／三 E 分类计数错误")
        for row in pair_rows:
            require(row.get("real_infeasible") is True
                    and row.get("minimum_n") == 10
                    and row.get("method") == "exact rational Fourier-Motzkin projection",
                    "仿射逐对记录的方法或结论被篡改")
        affine_records_checked = len(pair_rows)

        extensions = raw.get("extension_regression")
        require(isinstance(extensions, list) and extensions, "缺特殊区间回归")
        extension_keys = [
            (n, family)
            for n in range(7, extensions[-1].get("n", 6) + 1)
            for family in ("M3_q1", "M3_q2", "modified_stable_missing", "M4_q1")
        ]
        require([(row.get("n"), row.get("family")) for row in extensions]
                == extension_keys, "特殊区间回归的阶数或族顺序错误")
        for row in extensions:
            require(row.get("coordinate_and_root_algorithms_match") is True
                    and row.get("closed_form_matches") is True
                    and row.get("saturated") is True
                    and row.get("NN_after_lower_endpoint") is True,
                    "特殊区间的坐标、闭式或前缀标记错误")

        transcription = raw.get("segment_transcription_regression")
        require(isinstance(transcription, list)
                and [row.get("n") for row in transcription] == list(range(10, 16)),
                "段表转写回归应恰覆盖十至十五阶")
        for row in transcription:
            require(row.get("segments_expanded") == 87
                    and row.get("exact_ordered_match_except_102_multiset") is True
                    and row.get("finite_transcription_check_not_general_proof") is True,
                    "段表转写记录或证据边界错误")

        bases = raw.get("base_reconstruction")
        require(isinstance(bases, dict), "缺 K4／K5 最终补图重建")
        for key, counts in (
            ("K4_reallocated_at_order_8", (18, 11986, 109, 55)),
            ("K5_reallocated_at_order_9", (20, 47320, 150, 72)),
        ):
            row = bases.get(key, {})
            require((row.get("previous_chain_count"), row.get("available_paths"),
                     row.get("memoized_states"), row.get("vertices")) == counts
                    and row.get("matches_hard_coded_base") is True
                    and row.get("target_file_read") is False,
                    f"{key}：重建计数或来源标记错误")

        diagnostics = raw.get("fixed_family_diagnostics")
        require(isinstance(diagnostics, dict)
                and diagnostics.get("discovery_only_not_general_proof") is True
                and diagnostics.get("final_order_six_joint_allocation", {}).get("status")
                == "feasible", "有限发现诊断的范围或最终状态错误")

        introductions = raw.get("introduction_scheme_regression")
        require(isinstance(introductions, list) and introductions,
                "缺 canonical 引入界回归")
        for row in introductions:
            n = row.get("n")
            require(type(n) is int and n >= 10
                    and row.get("changed_new_low_E_first_block_at_most") == n
                    and row.get("previous_two_or_three_E_first_block_at_most") == 2 * n - 5
                    and row.get("new_low_E_first_block") == 2 * n - 4
                    and row.get("pairwise_disjoint_from_previous") is True
                    and row.get("finite_regression_not_general_proof") is True,
                    "canonical 引入界记录错误")

        closed = raw.get("closed_disjointness_regression")
        require(isinstance(closed, list) and closed, "缺十阶起闭式回归")
        for row in closed:
            n = row.get("n")
            count = expected_chain_count(n, witness_kind)
            require(row.get("chains") == count
                    and row.get("pairwise_intersections") == math.comb(count, 2)
                    and row.get("combined_vertices") == expected_coverage(n, witness_kind)
                    and row.get("pairwise_disjoint") is True
                    and row.get("finite_regression_not_general_proof") is True,
                    f"n={n}：闭式回归计数或证据边界错误")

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
        "affine_segment_pair_records_checked": affine_records_checked,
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
