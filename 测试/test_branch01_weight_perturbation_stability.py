"""Round 049 focused tests; no repository-wide test discovery."""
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

from typeb.transport import branch01_weight_perturbation_stability as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_weight_perturbation_stability.py"
READONLY = ROOT / "测试/只读分支01第049轮权重扰动稳定性验证.py"
THEOREM = ROOT / "文档/分支01/定理/有限边横超最优值的权重扰动稳定性.md"
WITNESS = ROOT / "见证/运输/branch01-weight-perturbation-stability.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
ROUND048_MODULE = ROOT / "src/typeb/transport/branch01_transversal_value_convergence.py"
ROUND048_READONLY = ROOT / "测试/只读分支01第048轮横超最优值收敛验证.py"
ROUND048_THEOREM = ROOT / "文档/分支01/定理/有限边计时横超的最优值收敛与聚点.md"
ROUND048_RECORD = ROOT / "思维过程/分支01/第048轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-transversal-value-convergence.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_049", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round049WeightPerturbationStabilityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_perturbation_audit"]
        cls.boundaries = cls.primary["symbolic_boundaries"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "任意超图", "任意非负实权重", "单调且凹",
            "全局1-Lipschitz", "任意扰动最优解选择的每个聚点", "收敛到 \\(S\\) 的子网",
            "不冒充子列", "一致权重收敛不能替代", "min\\{1,N\\varepsilon\\}",
            "唯一基准最优解", "无限支撑", "不涉及无限边闭性失败",
        ):
            self.assertIn(phrase, text)
        stability = self.primary["ell_one_weight_stability"]
        self.assertTrue(stability["arbitrary_nonempty_ground_set"])
        self.assertTrue(stability["value_function_concave"])
        self.assertEqual(stability["global_lipschitz_constant"], 1)
        self.assertFalse(stability["optimal_solutions_necessarily_converge"])
        self.assertFalse(stability["uniform_weight_convergence_suffices"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("common_point_approximant_certificate", "infinite_sup_norm_certificate"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("WITNESS", dumped)
        self.assertNotIn("--force", source)
        self.assertNotIn("scipy", source)
        self.assertIn("All exhaustive finite enumerations are audit-only", source)
        self.assertIn("No saved target, solver, witness fitting", source)

    def test_03_all_ordered_weight_pairs_and_linear_paths(self) -> None:
        expected = {
            "hypergraph_count": 138,
            "ordered_weight_pair_count": 93978,
            "candidate_value_evaluation_count": 2996496,
            "lipschitz_check_count": 93978,
            "superadditivity_check_count": 93978,
            "monotonicity_check_count": 27948,
            "two_sided_optimal_cost_bound_count": 187956,
            "lipschitz_equality_count": 23488,
            "superadditivity_equality_count": 87564,
            "superadditivity_strict_count": 6414,
            "nontrivial_perturbation_pair_count": 90444,
            "optimal_set_change_count": 49988,
            "linear_path_check_count": 93978,
            "linear_path_eventual_minimizer_count": 106723,
            "linear_path_threshold_max": 7,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["superadditivity_equality_count"]
                         + self.finite["superadditivity_strict_count"],
                         self.finite["ordered_weight_pair_count"])
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])

    def test_04_common_point_finite_and_infinite_certificates(self) -> None:
        self.assertEqual(self.boundaries["finite_common_point_check_count"], 25)
        self.assertEqual(self.boundaries["infinite_common_point_check_count"], 5)
        below = main.common_point_approximant_certificate(Fraction(1, 4), 3)
        self.assertEqual(Fraction(below["perturbed_value"]), Fraction(3, 4))
        self.assertEqual(below["perturbed_minimizer_rule"], "the all-left set only")
        tied = main.common_point_approximant_certificate(Fraction(1, 4), 4)
        self.assertEqual(Fraction(tied["perturbed_value"]), 1)
        self.assertIn("both", tied["perturbed_minimizer_rule"])
        above = main.common_point_approximant_certificate(Fraction(1, 2), 4)
        self.assertEqual(above["perturbed_minimizer_rule"], "the singleton {p} only")
        infinite = main.infinite_sup_norm_certificate(Fraction(1, 8))
        self.assertEqual(infinite["base_value"], "0")
        self.assertEqual(infinite["perturbed_value"], "1")
        self.assertEqual(infinite["ell_one_difference"], "infinity")
        self.assertFalse(infinite["uniform_weight_convergence_value_convergence"])
        for bad in (Fraction(0), Fraction(1), Fraction(-1, 2)):
            with self.assertRaises(main.VerificationError):
                main.infinite_sup_norm_certificate(bad)
        with self.assertRaises(main.VerificationError):
            main.common_point_approximant_certificate(Fraction(1, 2), 0)

    def test_05_direct_monotonicity_concavity_and_lipschitz_examples(self) -> None:
        candidates = main.subsets((0, 1))
        edges = ((0,), (1,))
        value, minimizers = main.value_and_minimizers(candidates, edges, (2, 3))
        self.assertEqual(value, 5)
        self.assertEqual(minimizers, ((0, 1),))
        other, _ = main.value_and_minimizers(candidates, edges, (3, 3))
        summed, _ = main.value_and_minimizers(candidates, edges, (5, 6))
        self.assertLessEqual(other - value, 2)
        self.assertGreaterEqual(summed, value + other)
        self.assertLessEqual(value, other)
        # Zero-cost infinite-support minimizers are handled by the general proof,
        # while these finite checks deliberately exercise only explicit candidates.
        zero, zero_minimizers = main.value_and_minimizers(candidates, (), (0, 0))
        self.assertEqual(zero, 0)
        self.assertEqual(len(zero_minimizers), 4)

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
        self.assertIn("Independent bit-product", source)
        self.assertIn("Independent direct minimum", source)
        self.assertIn("no infinite enumeration", source)
        self.assertEqual(readonly.build_audit(), self.primary)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_weight_perturbation_stability",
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
        self.assertEqual(payload["round"], 49)
        self.assertEqual(payload["claim_ids"], ["B01-T139", "B01-T140"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T139", "B01-T140"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND048_MODULE),
                         "360b797fb16fe5e1fee62081fa9a9fe804c15076a4f739e337135b102f827f88")
        self.assertEqual(sha256(ROUND048_READONLY),
                         "e838e46a32899b9349a9df319506c563edff04b40795ce452284c5f278402379")
        self.assertEqual(sha256(ROUND048_THEOREM),
                         "f52811bef0ef92ac592bf5901b4d5bd56738728ef09a4f67bbbd928800dae82f")
        self.assertEqual(sha256(ROUND048_RECORD),
                         "39e364025149a6b6d502398e6fead480b901bb0113f4b0cafa6d65c11ef77f6f")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第049轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第050轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第049轮", branch_readme)
        self.assertIn("第049轮", outcomes)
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
