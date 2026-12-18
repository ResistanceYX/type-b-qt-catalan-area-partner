"""Round 048 focused tests; no repository-wide test discovery."""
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
from fractions import Fraction

from typeb.transport import branch01_transversal_value_convergence as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_transversal_value_convergence.py"
READONLY = ROOT / "测试/只读分支01第048轮横超最优值收敛验证.py"
THEOREM = ROOT / "文档/分支01/定理/有限边计时横超的最优值收敛与聚点.md"
WITNESS = ROOT / "见证/运输/branch01-transversal-value-convergence.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
ROUND047_MODULE = ROOT / "src/typeb/transport/branch01_compact_optimal_transversal.py"
ROUND047_READONLY = ROOT / "测试/只读分支01第047轮紧致最优横超验证.py"
ROUND047_THEOREM = ROOT / "文档/分支01/定理/有限边横超的紧致达到性与零权扩张.md"
ROUND047_RECORD = ROOT / "思维过程/分支01/第047轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-compact-optimal-transversal.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_048", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round048TransversalValueConvergenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_convergence"]
        cls.boundaries = cls.primary["symbolic_boundaries"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "任意层族", "任意非负实权重", "Tychonoff",
            "下半连续", "每个聚点", "收敛子网", "不冒充收敛子列",
            "0<a<1", "每个**早期最优解选择", "全局最优值已经达到",
            "有限边闭约束在逼近阶段仍不可删除", "存在性和收敛性结果",
        ):
            self.assertIn(phrase, text)
        self.assertTrue(self.primary["finite_edge_compact_approximation"][
            "arbitrary_nonempty_ground_set"])
        self.assertFalse(self.primary["finite_edge_compact_approximation"][
            "convergent_subsequence_without_countability"])
        self.assertFalse(self.primary["scope"][
            "uniform_algorithm_for_arbitrary_infinite_inputs"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("geometric_convergence_certificate", "infinite_tail_certificate"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("WITNESS", dumped)
        self.assertNotIn("--force", source)
        self.assertNotIn("scipy", source)
        self.assertIn("Finite hypergraph, timing, subset, and weight", source)
        self.assertIn("never as a proof constructor", source)

    def test_03_all_finite_timed_prefixes(self) -> None:
        expected = {
            "hypergraph_count": 138,
            "weighted_instance_count": 3534,
            "horizon_check_count": 19275,
            "candidate_horizon_check_count": 153102,
            "monotonicity_check_count": 19275,
            "early_transversal_count": 74130,
            "early_minimizer_count": 31786,
            "early_non_global_minimizer_count": 11215,
            "early_global_optimal_minimizer_count": 20571,
            "global_optimal_early_feasible_check_count": 27152,
            "stable_horizon_count": 14415,
            "strict_before_final_count": 4860,
            "prefix_value_gain_count": 4044,
            "final_value_match_count": 7068,
            "final_minimizer_set_match_count": 7068,
            "constant_tail_cluster_check_count": 3534,
            "nontrivial_prefix_instance_count": 2790,
            "zero_global_optimum_instance_count": 744,
            "positive_global_optimum_instance_count": 2790,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["early_non_global_minimizer_count"]
                         + self.finite["early_global_optimal_minimizer_count"],
                         self.finite["early_minimizer_count"])
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])

    def test_04_empty_positive_zero_weight_examples_and_guards(self) -> None:
        empty = main.finite_timed_instance_audit(2, (), (0, 2))
        self.assertEqual(empty["horizon_check_count"], 2)
        self.assertEqual(empty["nontrivial_prefix_instance"], False)
        positive = main.finite_timed_instance_audit(2, ((0,),), (2, 3))
        self.assertEqual(positive["strict_before_final_count"], 1)
        self.assertEqual(positive["final_value_match_count"], 2)
        zero = main.finite_timed_instance_audit(2, ((0, 1),), (0, 0))
        self.assertEqual(zero["nontrivial_prefix_instance"], False)
        with self.assertRaises(main.VerificationError):
            main.geometric_convergence_certificate(Fraction(1), 1)
        with self.assertRaises(main.VerificationError):
            main.infinite_tail_certificate(Fraction(0), 1)
        with self.assertRaises(main.VerificationError):
            main.infinite_tail_certificate(Fraction(1), 1)
        with self.assertRaises(main.VerificationError):
            main.infinite_tail_certificate(Fraction(1, 2), 0)

    def test_05_arbitrary_geometric_and_infinite_tail_boundaries(self) -> None:
        self.assertEqual(self.boundaries["geometric_convergence_check_count"], 15)
        self.assertEqual(self.boundaries["infinite_tail_check_count"], 15)
        for q in (Fraction(6, 5), Fraction(2), Fraction(11)):
            for horizon in (1, 2, 7):
                item = main.geometric_convergence_certificate(q, horizon)
                self.assertEqual(Fraction(item["early_optimum"])
                                 + Fraction(item["tail"]),
                                 Fraction(item["global_optimum"]))
                self.assertGreater(Fraction(item["tail"]), 0)
        for a in (Fraction(1, 10), Fraction(1, 2), Fraction(99, 100)):
            item = main.infinite_tail_certificate(a, 5)
            self.assertEqual(item["selected_early_minimizer"], [4])
            self.assertEqual(item["first_future_edge"], 5)
            self.assertEqual(Fraction(item["value_gap"]), 1 - a)
            self.assertFalse(item["value_limit_is_global_optimum"])
            self.assertFalse(item["limit_is_global_transversal"])
        self.assertFalse(self.boundaries["infinite_sets_enumerated"])

    def test_06_independent_stdlib_and_readonly_boundaries(self) -> None:
        source = READONLY.read_text(encoding="utf-8")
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
        self.assertIn("Bit-product enumeration", source)
        self.assertIn("without a shared cost-table", source)
        self.assertIn("finite geometric closed form", source)
        self.assertEqual(readonly.build_audit(), self.primary)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_transversal_value_convergence",
                          "--audit-json"],
                prefix + [str(READONLY), "--audit-json"],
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
        self.assertEqual(payload["round"], 48)
        self.assertEqual(payload["claim_ids"], ["B01-T137", "B01-T138"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T137", "B01-T138"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND047_MODULE),
                         "20683793e727c5ced171861859e71d218349896aa67bd16ca78ba19ba3f74bb6")
        self.assertEqual(sha256(ROUND047_READONLY),
                         "ae3e73ea3ea5114e157f8a31f0f71dffb283e964464c4bceced0c13a5c5f22b4")
        self.assertEqual(sha256(ROUND047_THEOREM),
                         "f523e5089beeedcce392f6e2295e9709a832eedb8c7047404ffb8a466c03b4a0")
        self.assertEqual(sha256(ROUND047_RECORD),
                         "d74bb8ad40820cae3277cfbdf1940a38c1cecc3a4d1cbb127e2cbc6fb6bacfab")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第048轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第049轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第048轮", branch_readme)
        self.assertIn("第048轮", outcomes)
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
                if ("://" not in target and candidate and not target.startswith("#")
                        and is_local_document):
                    self.assertTrue((path.parent / candidate).resolve().exists(),
                                    (path, target))


if __name__ == "__main__":
    unittest.main()
