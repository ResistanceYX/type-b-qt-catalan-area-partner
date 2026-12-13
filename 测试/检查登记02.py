#!/usr/bin/env python3
"""检查第二卷登记，并合并第一卷编号验证跨卷依赖。"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
REQUIRED = {
    "id", "title", "type", "status", "orders", "assumptions",
    "reads_target_coefficients", "conditional_target", "proof", "code",
    "witnesses", "depends_on", "boundary",
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def main() -> None:
    base = yaml.safe_load((ROOT / "主张登记.yaml").read_text(encoding="utf-8"))
    raw = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
    require(base["snapshot"]["through_round"] == 186, "第一卷必须固定在186轮")
    require(base["snapshot"].get("segment") is None, "第一卷不得设置分段标记")
    require(len(base["claims"]) == 300, "第一卷必须保留300条主张")
    require(raw["schema_version"] == 1, "登记 schema 错误")
    require(raw["snapshot"]["through_round"] == 250, "第二卷快照应覆盖至250轮")
    require(raw["snapshot"]["segment"] == 2, "第二卷分段标记错误")
    require(raw["snapshot"]["base_volume"] == "主张登记.yaml", "基卷路径错误")
    require(raw["snapshot"]["base_through_round"] == 186, "基卷轮数错误")
    require(raw["snapshot"]["original_problem_solved"] is False, "不得登记原问题已解决")
    claims = raw["claims"]
    require(len(claims) == 229, "第二卷应有229条主张")
    require([claim["id"] for claim in claims] ==
            [f"T{number}" for number in range(287, 516)],
            "第二卷只应登记T287—T515")
    base_ids = [claim["id"] for claim in base["claims"]]
    new_ids = [claim["id"] for claim in claims]
    require(len(base_ids) == len(set(base_ids)), "第一卷编号重复")
    require(not (set(base_ids) & set(new_ids)), "两卷编号冲突")
    known = set(base_ids) | set(new_ids)
    witness_records = 0
    for claim in claims:
        identifier = claim["id"]
        require(not (REQUIRED - set(claim)), f"{identifier}：字段不全")
        for field in ("assumptions", "code", "witnesses", "depends_on"):
            require(isinstance(claim[field], list), f"{identifier}：{field}应为列表")
        for field in ("reads_target_coefficients", "conditional_target"):
            require(type(claim[field]) is bool, f"{identifier}：{field}应为布尔值")
        for dependency in claim["depends_on"]:
            require(dependency in known, f"{identifier}：未知依赖{dependency}")
        for entry in claim["code"]:
            require((ROOT / entry.split("::", 1)[0]).is_file(),
                    f"{identifier}：代码文件不存在{entry}")
        for witness in claim["witnesses"]:
            path = ROOT / witness["path"]
            require(path.is_file(), f"{identifier}：见证不存在")
            require(hashlib.sha256(path.read_bytes()).hexdigest() == witness["sha256"],
                    f"{identifier}：见证哈希不符")
            witness_records += 1
    require(witness_records == 221, "第二卷应有221条见证哈希记录")
    print(json.dumps({
        "base_claims_checked": len(base_ids),
        "segment_claims_checked": len(claims),
        "combined_claims": len(base_ids) + len(claims),
        "segment_witness_hash_records_checked": witness_records,
        "through_round": 250,
        "segment": 2,
        "original_problem_solved": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
