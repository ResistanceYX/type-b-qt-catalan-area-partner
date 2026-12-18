from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from typeb.transport import branch01_trace_bottleneck as main

SPEC = importlib.util.spec_from_file_location(
    "readonly_r042", ROOT / "测试/只读分支01第042轮迹对偶与瓶颈验证.py")
readonly = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-trace-bottleneck.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
THEOREM = ROOT / "文档/分支01/定理/有限生成上升集的迹对偶与瓶颈最优初始段.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-finite-dual-certificate.json"
ROUND041_MODULE = ROOT / "src/typeb/transport/branch01_finite_dual_certificate.py"
ROUND041_READONLY = ROOT / "测试/只读分支01第041轮有限对偶证书验证.py"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round042TraceBottleneckTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primary = main.build_audit()
        cls.independent = readonly.build_audit()

    def test_01_arbitrary_ground_set_proof_and_scope(self) -> None:
        theorem = THEOREM.read_text(encoding="utf-8")
        for text in ("B01-T125", "B01-T126", "任意基集", "任意层级函数",
                     "任意迹的规范基与阻挡基选择", "瓶颈 min–max",
                     "唯一 inclusion-最小上升生成基", "B01-T119", "B01-T123",
                     "B01-T124", "K_{\\mathrm{rep}}", "K_{\\mathrm{all}}",
                     "旧统一宇宙界在自身目标下也可严格过界",
                     "代表前缀与完整分类宇宙可以本质不同"):
            self.assertIn(text, theorem)
        self.assertIn("一般没有 \\(\\operatorname{supp}\\mathfrak A_X", theorem)
        self.assertIn("第038轮 \\(T_*\\) 的数值最优性不在本轮解决范围内", theorem)
        self.assertIn("没有给出任意无限系数列的统一可判定算法", theorem)
        self.assertIn("没有解决原 ballot 字问题", theorem)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = (ROOT / "src/typeb/transport/branch01_trace_bottleneck.py"
                  ).read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("trace_basis", "bottleneck_from_upward_basis",
                     "bottleneck_from_blockers", "complete_basis_cutoff"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            self.assertNotIn("read_text", ast.dump(function))
            self.assertNotIn("open(", ast.dump(function))
            called = {node.func.id for node in ast.walk(function)
                      if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)}
            self.assertFalse(any(item.startswith("direct_") for item in called))
            self.assertNotIn("solver", " ".join(called))
        self.assertIn('path.open("xb")', source)
        self.assertNotIn("--force", source)
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertNotIn("open(", ast.dump(build))

    def test_03_exhaustive_traces_and_dual_selection(self) -> None:
        result = self.primary["small_universes"]
        self.assertEqual(result["canonical_basis_count"], 199)
        self.assertEqual(result["trace_restriction_checks"], 2880)
        self.assertEqual(result["trace_candidate_membership_checks"], 14213)
        self.assertEqual(result["trace_blocker_selection_checks"], 2880)
        self.assertEqual(result["trace_maximal_nonmember_checks"], 2880)
        self.assertEqual(result["trace_support_checks"], 2880)
        self.assertEqual(result["violation_count"], 0)
        self.assertEqual([row["canonical_basis_count"] for row in result["universe_rows"]],
                         [2, 3, 6, 20, 168])
        example = self.primary["abstract_examples"]["trace_restriction"]
        self.assertEqual(example["trace_basis"], [[2]])
        self.assertEqual(example["trace_blockers"], [[2]])
        self.assertEqual(example["trace_common_support"], [2])
        self.assertEqual(example["naive_original_support_intersection"], [1, 2])
        self.assertFalse(example["support_intersection_rule_valid"])
        self.assertEqual(example["trace_representing_count"], 2)

    def test_04_bottleneck_levels_raw_invariance_and_endpoints(self) -> None:
        result = self.primary["small_universes"]
        self.assertEqual(result["level_function_checks"], 14213)
        self.assertEqual(result["threshold_identity_checks"], 14213)
        self.assertEqual(result["prefix_membership_checks"], 56852)
        self.assertEqual(result["complete_basis_prefix_checks"], 56852)
        example = self.primary["abstract_examples"]["support_prefix_separation"]
        self.assertEqual(example["canonical_basis"], [[2], [1, 100]])
        self.assertEqual(example["minimal_blockers"], [[1, 2], [2, 100]])
        self.assertEqual(example["common_support"], [1, 2, 100])
        self.assertEqual(example["optimal_representing_level"], 2)
        self.assertEqual(example["dual_max_min_level"], 2)
        self.assertEqual(example["optimal_complete_basis_level"], 100)
        self.assertEqual(example["earliest_basis_edges"], [[2]])
        self.assertEqual(example["latest_blockers"], [[2, 100]])
        self.assertTrue(example["raw_presentation_threshold_invariant"])
        endpoints = self.primary["abstract_examples"]["degenerate_endpoints"]
        self.assertIsNone(endpoints["empty_upset"]["representing_threshold"])
        self.assertEqual(endpoints["empty_upset"]["blockers"], [[]])
        self.assertEqual(endpoints["full_power_set"]["representing_threshold"], 0)
        self.assertEqual(endpoints["full_power_set"]["blockers"], [])

    def test_05_gaussian_optimal_cutoffs_and_sharpness(self) -> None:
        result = self.primary["gaussian_optimal_cutoffs"]
        self.assertEqual(result["model_count"], 3)
        self.assertEqual(result["direct_rank_order_checks"], 24)
        self.assertEqual(result["direct_rank_value_checks"], 96)
        self.assertEqual(result["singleton_prefix_representation_checks"], 40)
        positive = result["model_rows"][0]
        self.assertEqual((positive["q"], positive["model"]), (2, "positive"))
        self.assertEqual(positive["canonical_basis"], [[1]])
        self.assertEqual(positive["round038_unified_universe_cutoff"], 2)
        self.assertEqual(positive["optimal_complete_basis_prefix"], 1)
        self.assertTrue(positive["old_bound_strictly_exceeds_complete_basis_optimum"])
        for row in result["model_rows"][1:]:
            self.assertEqual(row["model"], "infinite_tied_terminal")
            self.assertEqual(row["canonical_basis"], [[1], [2]])
            self.assertEqual(row["minimal_blockers"], [[1, 2]])
            self.assertEqual(row["optimal_representing_prefix"], 1)
            self.assertEqual(row["optimal_complete_basis_prefix"], 2)
            self.assertTrue(row["representing_and_complete_basis_optima_differ"])
            self.assertEqual(row["empty_prefix_first_failure_order"], 2)
        self.assertFalse(result["round038_unified_universe_cutoff_is_always_optimal"])
        self.assertFalse(result["round038_unified_tail_start_optimality_claimed"])
        self.assertFalse(result["arbitrary_infinite_sequence_decidability_claimed"])

    def test_06_independent_stdlib_and_readonly_boundaries(self) -> None:
        self.assertEqual(self.primary, self.independent)
        self.assertEqual(main.canonical_sha256(self.primary),
                         readonly.canonical_sha256(self.independent))
        path = ROOT / "测试/只读分支01第042轮迹对偶与瓶颈验证.py"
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
        self.assertIn("one-element deletion minimality", source)
        self.assertIn("Independent size-ordered combinations", source)
        self.assertIn("q-Pascal", source)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_trace_bottleneck",
                          "--audit-json"],
                prefix + [str(ROOT / "测试/只读分支01第042轮迹对偶与瓶颈验证.py"),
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
        self.assertEqual(payload["round"], 42)
        self.assertEqual(payload["claim_ids"], ["B01-T125", "B01-T126"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T125", "B01-T126"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND041_MODULE),
                         "3bddb5ee4244f1d08efd7b8f0567bfe6bb49bcac59f066e48be79d140679c555")
        self.assertEqual(sha256(ROUND041_READONLY),
                         "3f1f9b12898100d53ebad7168158e55b96d0e6d4cef0fc7abfa28a137b70fec3")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第042轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第043轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第042轮", branch_readme)
        self.assertIn("第042轮", outcomes)
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        for path in (THEOREM, record_path, ROOT / "分支01/README.md",
                     ROOT / "分支01/成果.md", ROOT / "分支01/复现.md"):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("\x00", text)
            for target in __import__("re").findall(r"\[[^]]+\]\(([^)]+)\)", text):
                candidate = target.split("#")[0]
                is_local_document = (candidate.endswith((".md", ".yaml", ".json", ".py"))
                                     or "/" in candidate)
                if "://" not in target and candidate and not target.startswith("#") and is_local_document:
                    self.assertTrue((path.parent / candidate).resolve().exists(),
                                    (path, target))


if __name__ == "__main__":
    unittest.main()
