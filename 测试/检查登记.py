#!/usr/bin/env python3
"""检查主张登记表结构、依赖引用和见证哈希。需要 PyYAML。"""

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
    raw = yaml.safe_load((ROOT / "主张登记.yaml").read_text())
    require(isinstance(raw, dict) and raw.get("schema_version") == 1, "登记 schema 错误")
    require(raw["snapshot"]["through_round"] == 186, "登记快照应覆盖至第186轮")
    require(raw["snapshot"].get("segment") is None, "登记快照不得设置分段标记")
    require(raw["snapshot"]["original_problem_solved"] is False, "不得登记原问题已解决")
    claims = raw.get("claims")
    require(isinstance(claims, list) and claims, "claims 不能为空")
    identifiers = [claim.get("id") for claim in claims]
    require(len(identifiers) == len(set(identifiers)), "主张编号重复")
    known = set(identifiers)
    witness_records = 0
    for claim in claims:
        identifier = claim["id"]
        missing = REQUIRED - set(claim)
        require(not missing, f"{identifier}：缺字段 {sorted(missing)}")
        require(isinstance(claim["assumptions"], list), f"{identifier}：assumptions 应为列表")
        require(isinstance(claim["code"], list), f"{identifier}：code 应为列表")
        require(isinstance(claim["witnesses"], list), f"{identifier}：witnesses 应为列表")
        require(isinstance(claim["depends_on"], list), f"{identifier}：depends_on 应为列表")
        require(type(claim["reads_target_coefficients"]) is bool,
                f"{identifier}：目标读取标记必须为布尔值")
        require(type(claim["conditional_target"]) is bool,
                f"{identifier}：条件目标标记必须为布尔值")
        for dependency in claim["depends_on"]:
            require(dependency in known, f"{identifier}：未知依赖 {dependency}")
        for entry in claim["code"]:
            filename = entry.split("::", 1)[0]
            require((ROOT / filename).is_file(), f"{identifier}：代码文件不存在 {filename}")
        for witness in claim["witnesses"]:
            path = ROOT / witness["path"]
            require(path.is_file(), f"{identifier}：见证不存在 {witness['path']}")
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            require(digest == witness["sha256"],
                    f"{identifier}：见证哈希不符 {witness['path']}")
            witness_records += 1
    print(json.dumps({
        "claims_checked": len(claims),
        "witness_hash_records_checked": witness_records,
        "through_round": raw["snapshot"]["through_round"],
        "original_problem_solved": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
