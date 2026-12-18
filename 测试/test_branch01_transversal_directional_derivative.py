"""Round 050 focused tests; no repository-wide test discovery."""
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

from typeb.transport import branch01_transversal_directional_derivative as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_transversal_directional_derivative.py"
READONLY = ROOT / "测试/只读分支01第050轮横超方向导数验证.py"
THEOREM = ROOT / "文档/分支01/定理/有限边横超最优值的方向导数.md"
WITNESS = ROOT / "见证/运输/branch01-transversal-directional-derivative.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
ROUND049_MODULE = ROOT / "src/typeb/transport/branch01_weight_perturbation_stability.py"
ROUND049_READONLY = ROOT / "测试/只读分支01第049轮权重扰动稳定性验证.py"
ROUND049_THEOREM = ROOT / "文档/分支01/定理/有限边横超最优值的权重扰动稳定性.md"
ROUND049_RECORD = ROOT / "思维过程/分支01/第049轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-weight-perturbation-stability.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_050", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round050DirectionalDerivativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_derivative_audit"]
        cls.boundaries = cls.primary["symbolic_boundaries"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "任意非负方向", "方向成本连续", "非空紧集",
            "右导数等于最小方向成本", "左导数等于最大方向成本",
            "普通双侧方向导数存在", "方向导数间隙", "基准最优解唯一",
            "不推出扰动最优解选择本身收敛", "无限右导数", "无限支撑",
            "而非无限边约束不闭", "不替代任意实权重",
        ):
            self.assertIn(phrase, text)
        stability = self.primary["directional_derivative_theorem"]
        self.assertTrue(stability["arbitrary_nonempty_ground_set"])
        self.assertTrue(stability["direction_cost_is_continuous_on_product_space"])
        self.assertTrue(stability[
            "two_sided_derivative_iff_direction_constant_on_base_minimizers"])
        self.assertTrue(stability["unique_base_minimizer_gives_two_sided_derivative"])
        self.assertFalse(stability["minimizer_selection_convergence_claimed"])
        self.assertFalse(self.primary["non_ell_one_boundary"][
            "bounded_sup_norm_direction_suffices"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("kink_certificate", "finite_common_point_direction_certificate",
                     "infinite_common_point_direction_certificate"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("WITNESS", dumped)
        self.assertNotIn("--force", source)
        self.assertNotIn("scipy", source)
        self.assertIn("All finite enumerations are audit-only", source)
        self.assertIn("No saved target, solver, witness fitting", source)

    def test_03_all_finite_directional_secants(self) -> None:
        expected = {
            "hypergraph_count": 138,
            "baseline_instance_count": 3534,
            "unique_base_minimizer_instance_count": 2288,
            "base_minimizer_total": 5140,
            "right_direction_count": 93978,
            "right_secant_check_count": 93978,
            "right_eventual_minimizer_check_count": 93978,
            "right_minimizer_set_change_count": 23582,
            "constant_on_base_optimal_count": 70396,
            "nonconstant_on_base_optimal_count": 23582,
            "final_right_minimizer_total": 106723,
            "two_sided_admissible_direction_count": 27948,
            "left_secant_check_count": 27948,
            "left_eventual_minimizer_check_count": 27948,
            "left_minimizer_set_change_count": 1820,
            "two_sided_smooth_direction_count": 26128,
            "two_sided_kink_direction_count": 1820,
            "final_left_minimizer_total": 33778,
            "direct_optimization_call_count": 125460,
            "right_step_denominator_max": 7,
            "left_step_denominator_max": 7,
            "directional_gap_max": 6,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["constant_on_base_optimal_count"]
                         + self.finite["nonconstant_on_base_optimal_count"],
                         self.finite["right_direction_count"])
        self.assertEqual(self.finite["two_sided_smooth_direction_count"]
                         + self.finite["two_sided_kink_direction_count"],
                         self.finite["two_sided_admissible_direction_count"])
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])

    def test_04_parameterized_kink_and_infinite_derivative_certificates(self) -> None:
        self.assertEqual(self.boundaries["kink_check_count"], 6)
        self.assertEqual(self.boundaries[
            "finite_common_point_derivative_check_count"], 25)
        self.assertEqual(self.boundaries[
            "infinite_common_point_derivative_check_count"], 5)
        kink = main.kink_certificate(Fraction(2), Fraction(1), Fraction(3))
        self.assertEqual(Fraction(kink["right_derivative"]), 1)
        self.assertEqual(Fraction(kink["left_derivative"]), 3)
        self.assertEqual(Fraction(kink["derivative_gap"]), 2)
        self.assertEqual(main.kink_value(Fraction(2), Fraction(1), Fraction(3),
                                         Fraction(1)), 3)
        self.assertEqual(main.kink_value(Fraction(2), Fraction(1), Fraction(3),
                                         Fraction(-2, 3)), 0)
        finite = main.finite_common_point_direction_certificate(
            Fraction(2), Fraction(1, 2), 4)
        self.assertEqual(Fraction(finite["right_derivative"]), 2)
        self.assertEqual(Fraction(finite["branch_switch_time"]), 1)
        infinite = main.infinite_common_point_direction_certificate(
            Fraction(2), Fraction(1, 2))
        self.assertEqual(infinite["right_derivative"], "infinity")
        self.assertEqual(infinite["right_secant"], "c/t")
        self.assertEqual(infinite["ell_one_direction"], "infinity")
        for base, step in ((Fraction(0), Fraction(1)),
                           (Fraction(1), Fraction(0)),
                           (Fraction(1), Fraction(-1, 2))):
            with self.assertRaises(main.VerificationError):
                main.infinite_common_point_direction_certificate(base, step)
        with self.assertRaises(main.VerificationError):
            main.finite_common_point_direction_certificate(
                Fraction(1), Fraction(1), 0)
        with self.assertRaises(main.VerificationError):
            main.kink_certificate(Fraction(1), Fraction(2), Fraction(1))


    def test_05_direct_two_sided_secant_example(self) -> None:
        candidates = main.subsets((0, 1))
        edges = ((0, 1),)
        base, minimizers = main.value_and_minimizers(candidates, edges, (2, 2))
        self.assertEqual(base, 2)
        self.assertEqual(minimizers, ((0,), (1,)))
        direction = (1, 3)
        right_value, right_minimizers = main.value_and_minimizers(
            candidates, edges,
            (Fraction(5, 2), Fraction(7, 2)))
        self.assertEqual((right_value - base) * 2, 1)
        self.assertEqual(right_minimizers, ((0,),))
        left_value, left_minimizers = main.value_and_minimizers(
            candidates, edges,
            (Fraction(9, 5), Fraction(7, 5)))
        self.assertEqual((left_value - base) * (-5), 3)
        self.assertEqual(left_minimizers, ((1,),))
        # A unique base minimizer gives equal one-sided derivatives whenever the
        # negative side is admissible; this finite example is only a sanity audit.
        unique_base, unique_minimizers = main.value_and_minimizers(
            candidates, ((0,),), (2, 1))
        self.assertEqual(unique_base, 2)
        self.assertEqual(unique_minimizers, ((0,),))
        zero_value, zero_minimizers = main.value_and_minimizers(
            candidates, (), (0, 0))
        self.assertEqual(zero_value, 0)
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
                prefix + ["-m", "typeb.transport.branch01_transversal_directional_derivative",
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
        self.assertEqual(payload["round"], 50)
        self.assertEqual(payload["claim_ids"], ["B01-T141", "B01-T142"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T141", "B01-T142"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND049_MODULE),
                         "ec7d23a51a6cc50683b339a028dac1392976188ce65c31631a36ffbfba02a0fa")
        self.assertEqual(sha256(ROUND049_READONLY),
                         "4f46acd7d3f26979b169bb96572e6dd2608dde4f4ae6110622d3d70a5bfda4ef")
        self.assertEqual(sha256(ROUND049_THEOREM),
                         "b934eea853a6903260e91cf9a266636b3f59b2819ed7607694ffb66a1708faf8")
        self.assertEqual(sha256(ROUND049_RECORD),
                         "592ef0a444cdc9182ddbca473ad8d3edf98bc59bf763e469e49d5bb3186bfd7a")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第050轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第051轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第050轮", branch_readme)
        self.assertIn("第050轮", outcomes)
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
