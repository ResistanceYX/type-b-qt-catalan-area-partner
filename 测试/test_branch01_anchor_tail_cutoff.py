from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from typeb.transport import branch01_anchor_tail_cutoff as main

SPEC = importlib.util.spec_from_file_location(
    "readonly_r043", ROOT / "测试/只读分支01第043轮锚定封尾最优截断验证.py")
readonly = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-anchor-tail-cutoff.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
THEOREM = ROOT / "文档/分支01/定理/终端纯化超图的最优封尾截断与旧界反例.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-trace-bottleneck.json"
ROUND042_MODULE = ROOT / "src/typeb/transport/branch01_trace_bottleneck.py"
ROUND042_READONLY = ROOT / "测试/只读分支01第042轮迹对偶与瓶颈验证.py"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round043AnchorTailCutoffTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primary = main.build_audit()
        cls.independent = readonly.build_audit()

    def test_01_general_proof_and_scope(self) -> None:
        theorem = THEOREM.read_text(encoding="utf-8")
        for text in ("B01-T127", "B01-T128", "任意有限非空宇宙", "有效起点",
                     "b+1", "精确必要充分条件", "任意上升生成集", "T_\\sharp=b+\\delta",
                     "任意实 \\(q>1\\)", "M_2^\\sharp", "M_1^\\sharp",
                     "差距无界", "唯一全局极小族", "旧定理的分类正确性和充分性不受影响"):
            self.assertIn(text, theorem)
        self.assertIn("不能对任意实 \\(q>1\\) 预设 \\(b=2\\)", theorem)
        self.assertIn("不声称一般 \\(T<b\\) 的分类已经完成", theorem)
        self.assertIn("没有给出任意无限系数列的统一输入编码或可判定算法", theorem)
        self.assertIn("没有解决原 ballot 字问题", theorem)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = (ROOT / "src/typeb/transport/branch01_anchor_tail_cutoff.py"
                  ).read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("anchor_is_forced", "optimal_pure_horizon",
                     "old_terminal_onset_horizon", "two_type_certificate"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("direct_gaussian_rank", dumped)
            self.assertNotIn("minimal_admissible_audit", dumped)
            self.assertNotIn("solver", dumped)
        self.assertIn('path.open("xb")', source)
        self.assertNotIn("--force", source)
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertNotIn("open(", ast.dump(build))

    def test_03_abstract_exact_horizon_exhaustion(self) -> None:
        result = self.primary["abstract_anchor_horizon"]
        self.assertEqual(result["system_count"], 198)
        self.assertEqual(result["horizon_at_purity_count"], 64)
        self.assertEqual(result["horizon_after_purity_count"], 134)
        self.assertEqual(result["old_bound_strictly_excessive_count"], 107)
        self.assertEqual(result["old_bound_tight_count"], 91)
        self.assertEqual(result["candidate_minimality_checks"], 570)
        self.assertEqual(result["global_minimality_checks"], 236)
        self.assertEqual(result["direct_exact_horizon_checks"], 396)
        self.assertEqual(result["old_bound_sufficiency_checks"], 198)
        forced = result["examples"]["anchor_forced_at_purity"]
        self.assertEqual(forced["early_generators"], [[1]])
        self.assertEqual(forced["anchor"], [1])
        self.assertEqual((forced["old_tail_start"], forced["optimal_horizon"]), (4, 2))
        tight = result["examples"]["old_bound_tight_after_purity"]
        self.assertEqual(tight["early_generators"], [[1], [2]])
        self.assertEqual((tight["old_tail_start"], tight["optimal_horizon"]), (3, 3))
        self.assertFalse(result["pre_purity_horizons_classified"])
        self.assertEqual(result["violation_count"], 0)

    def test_04_generator_criterion_and_degenerate_guards(self) -> None:
        self.assertTrue(main.anchor_is_forced(((1,), (2, 3)), (1, 3)))
        self.assertFalse(main.anchor_is_forced(((1,), (2, 3)), (1,)))
        self.assertEqual(main.optimal_pure_horizon(2, ((1,),), (1,)), 2)
        self.assertEqual(main.optimal_pure_horizon(2, ((1,),), (2,)), 3)
        with self.assertRaises(main.VerificationError):
            main.anchor_is_forced((), (1,))
        with self.assertRaises(main.VerificationError):
            main.anchor_is_forced(((1,),), ())
        self.assertTrue(self.primary["scope"]["round038_tail_start_sufficiency_preserved"])
        self.assertFalse(self.primary["scope"]["pre_purity_horizons_classified_in_general"])

    def test_05_gaussian_arbitrary_parameter_counterexamples(self) -> None:
        result = self.primary["gaussian_counterexamples"]
        self.assertEqual(result["model_count"], 6)
        self.assertEqual(result["strict_old_bound_counterexample_count"], 5)
        self.assertEqual(result["direct_rank_order_checks"], 37)
        self.assertEqual(result["direct_rank_value_checks"], 253)
        self.assertEqual(result["direct_attainer_checks"], 37)
        self.assertTrue(result["arbitrary_real_q_family_proved"])
        self.assertTrue(result["optimal_certified_horizon_equals_purity_plus_one"])
        self.assertTrue(result["old_minus_new_gap_unbounded_as_epsilon_tends_to_zero"])
        rows = {(row["q"], row["epsilon"]): row for row in result["model_rows"]}
        tight = rows[(2, "1/4")]
        self.assertEqual(tight["A1"], "9/4")
        self.assertEqual((tight["old_tail_start"], tight["optimal_certified_horizon"]), (3, 3))
        self.assertFalse(tight["old_bound_strictly_excessive"])
        strict = rows[(2, "1/8")]
        self.assertEqual(strict["A1"], "17/8")
        self.assertEqual(strict["exact_onsets"], {"1": 4, "2": 2})
        self.assertEqual((strict["old_tail_start"], strict["optimal_certified_horizon"]), (4, 3))
        self.assertEqual(strict["minimal_admissible_at_T2"], [[1]])
        self.assertEqual(strict["minimal_admissible_at_T3"], [[1, 2]])
        self.assertEqual(strict["global_minimal_basis"], [[1, 2]])
        large = rows[(2, "1/64")]
        self.assertEqual((large["old_tail_start"], large["optimal_certified_horizon"],
                          large["old_minus_optimal_gap"]), (7, 3, 4))
        self.assertEqual(rows[(3, "1/1000")]["old_tail_start"], 7)
        self.assertFalse(result["finite_windows_replace_all_order_proof"])

    def test_06_independent_stdlib_and_readonly_boundaries(self) -> None:
        self.assertEqual(self.primary, self.independent)
        self.assertEqual(main.canonical_sha256(self.primary),
                         readonly.canonical_sha256(self.independent))
        path = ROOT / "测试/只读分支01第043轮锚定封尾最优截断验证.py"
        source = path.read_text(encoding="utf-8")
        tree = ast.parse(source)
        imports = set()
        for node in tree.body:
            if isinstance(node, ast.Import):
                imports.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imports.add(node.module)
        self.assertFalse(any(name.startswith("typeb") for name in imports))
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertNotIn("open(", ast.dump(build))
        self.assertNotIn("if False", source)
        self.assertIn("one-element deletion", source)
        self.assertIn("size-ordered combinations", source)
        self.assertIn("q-Pascal", source)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_anchor_tail_cutoff",
                          "--audit-json"],
                prefix + [str(ROOT / "测试/只读分支01第043轮锚定封尾最优截断验证.py"),
                          "--audit-json"],
            ]
            for command in commands:
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True, text=True)
                outputs.append(json.loads(completed.stdout)["result"])
        self.assertTrue(all(result == self.primary for result in outputs))
        if WITNESS.exists():
            self.assertEqual(main.verify_witness()["status"], "verified")
            self.assertEqual(readonly.verify_witness()["status"], "verified")

    def test_08_unique_witness_registry_and_frozen_predecessor(self) -> None:
        self.assertTrue(WITNESS.is_file())
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 43)
        self.assertEqual(payload["claim_ids"], ["B01-T127", "B01-T128"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T127", "B01-T128"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND042_MODULE),
                         "e73ceca5bd12cdb8314e1037f18302f8f1f134d8535516b736580bca68a07f0c")
        self.assertEqual(sha256(ROUND042_READONLY),
                         "da323d60d1f67cd643f09ae3170014e94a8a9eda3b1fdf3fa0e1e3f28a60dc61")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第043轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第044轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第043轮", branch_readme)
        self.assertIn("第043轮", outcomes)
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        for path in (THEOREM, record_path, ROOT / "分支01/README.md",
                     ROOT / "分支01/成果.md", ROOT / "分支01/复现.md"):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("\x00", text)
            for target in re.findall(r"\[[^]]+\]\(([^)]+)\)", text):
                candidate = target.split("#")[0]
                is_local_document = (candidate.endswith((".md", ".yaml", ".json", ".py"))
                                     or "/" in candidate)
                if "://" not in target and candidate and not target.startswith("#") and is_local_document:
                    self.assertTrue((path.parent / candidate).resolve().exists(),
                                    (path, target))


if __name__ == "__main__":
    unittest.main()
