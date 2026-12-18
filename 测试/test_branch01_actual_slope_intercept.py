"""Round 057 focused tests; no repository-wide test discovery."""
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

from typeb.transport import branch01_actual_slope_intercept as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_actual_slope_intercept.py"
READONLY = ROOT / "测试/只读分支01第057轮实际斜率验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的实际斜率与二级截距公式.md"
WITNESS = ROOT / "见证/运输/branch01-actual-slope-intercept.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
RECORD = ROOT / "思维过程/分支01/第057轮-2026-12-13.md"
ROUND056_MODULE = ROOT / "src/typeb/transport/branch01_asymptotic_transversal_line.py"
ROUND056_READONLY = ROOT / "测试/只读分支01第056轮渐近线验证.py"
ROUND056_THEOREM = ROOT / "文档/分支01/定理/横超射线值的精确渐近线与无限截距边界.md"
ROUND056_RECORD = ROOT / "思维过程/分支01/第056轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-asymptotic-transversal-line.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_057", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round057ActualSlopeInterceptTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_extended_audit"]
        cls.infinite = cls.primary["infinite_strict_gap_audit"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "扩展实值成本", "存在 \\(R_0", "有限基准成本横超族",
            "L=\\lim_{t\\to\\infty}F(t)/t=\\eta", "H(t)\\uparrow\\gamma",
            "紧致收敛子网", "\\gamma=\\infty", "精确渐近仿射线",
            "\\eta=\\lambda\\Longrightarrow\\gamma=\\beta",
            "\\eta>\\lambda\\Longrightarrow\\beta=\\infty", "共享中心二元边模型",
            "w(R_K)=a+K+2^{-K}", "有限前缀只审计公式", "任意无限输入的统一编码",
            "原 ballot 字问题",
        ):
            self.assertIn(phrase, text)
        self.assertEqual(text.count(r"\["), text.count(r"\]"))
        self.assertEqual(text.count(r"\("), text.count(r"\)"))
        theorem = self.primary["actual_slope_and_secondary_intercept"]
        self.assertTrue(theorem["arbitrary_nonempty_ground_set"])
        self.assertTrue(theorem["extended_nonnegative_weights_allowed"])
        self.assertTrue(theorem["actual_slope_equals_finite_base_direction_infimum"])
        self.assertTrue(theorem["secondary_defect_limit_equals_finite_base_eta_optimal_base_infimum"])
        self.assertTrue(theorem["infinite_secondary_intercept_is_sublinear"])
        self.assertTrue(theorem["round056_formula_included_as_special_case"])
        self.assertFalse(theorem["finite_essential_basis_required"])
        self.assertFalse(theorem["finite_time_asymptote_activation_claimed_in_general"])
        boundary = self.primary["strict_slope_gap_boundaries"]
        self.assertTrue(boundary["strict_gap_with_arbitrary_finite_secondary_intercept"])
        self.assertTrue(boundary["strict_gap_with_infinite_secondary_intercept"])
        self.assertFalse(boundary["finite_affine_asymptote_at_global_direction_slope_exists"])
        self.assertFalse(self.primary["scope"]["uniform_algorithm_for_arbitrary_infinite_inputs"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in (
            "actual_parameters", "combined_value_band", "shared_center_certificate",
            "combined_saturation_certificate", "combined_cutoff_certificate",
        ):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("WITNESS", dumped)
        self.assertNotIn("--force", source)
        self.assertNotIn("scipy", source)
        self.assertIn("separately named audits", source)
        self.assertIn("No saved target, solver", source)

    def test_03_all_finite_extended_audits(self) -> None:
        expected = {
            "universe_size_total": 6,
            "hypergraph_count": 138,
            "empty_hypergraph_count": 3,
            "extended_weighted_instance_count": 93978,
            "finite_ray_feasible_instance_count": 28803,
            "infeasible_instance_count": 65175,
            "feasible_transversal_total": 105670,
            "global_direction_optimal_transversal_total": 45984,
            "actual_slope_optimal_transversal_total": 38863,
            "infinite_global_intercept_instance_count": 898,
            "strict_slope_gap_instance_count": 898,
            "positive_actual_slope_instance_count": 17152,
            "positive_secondary_intercept_instance_count": 17460,
            "finite_value_check_count": 115230,
            "secondary_defect_bound_check_count": 115230,
            "global_defect_identity_check_count": 115230,
            "secondary_defect_order_check_count": 86427,
            "ratio_lower_bound_check_count": 86427,
            "ratio_order_check_count": 57624,
            "late_actual_line_check_count": 57606,
            "late_active_set_check_count": 28803,
            "parameter_relation_check_count": 28803,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["universe_sizes"], [1, 2, 3])
        self.assertEqual(self.finite["weight_alphabet"], [0, 1, "infinity"])
        self.assertTrue(self.finite["finite_eta_attainment_not_exported_to_infinite_models"])
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])
        self.assertEqual(self.finite["late_actual_line_check_count"],
                         2 * self.finite["finite_ray_feasible_instance_count"])
        self.assertEqual(self.finite["extended_weighted_instance_count"],
                         self.finite["finite_ray_feasible_instance_count"]
                         + self.finite["infeasible_instance_count"])

    def test_04_explicit_extended_finite_examples_and_guards(self) -> None:
        transversals = ((0,), (1,), (0, 1))
        strict = main.cost_rows(transversals, (0, None), (1, 0))
        lam, beta, eta, gamma, horizon = main.actual_parameters(strict)
        self.assertEqual((lam, beta, eta, gamma, horizon),
                         (Fraction(0), None, Fraction(1), Fraction(0), Fraction(0)))
        self.assertEqual(main.ray_value(strict, Fraction(0)), 0)
        self.assertEqual(main.ray_value(strict, Fraction(5)), 5)
        self.assertEqual(main.active_cost_pairs(strict, Fraction(1)),
                         ((Fraction(0), Fraction(1)),))
        finite_beta = main.cost_rows(transversals, (0, 1), (None, 0))
        lam, beta, eta, gamma, horizon = main.actual_parameters(finite_beta)
        self.assertEqual((lam, beta, eta, gamma),
                         (Fraction(0), Fraction(1), Fraction(0), Fraction(1)))
        self.assertEqual(main.ray_value(finite_beta, Fraction(0)), 0)
        self.assertEqual(main.ray_value(finite_beta, Fraction(1)), 1)
        self.assertEqual(main.ray_value(finite_beta, Fraction(2)), 1)
        with self.assertRaises(main.VerificationError):
            main.extended_cost((0,), (-1,))
        with self.assertRaises(main.VerificationError):
            main.ray_value(strict, Fraction(-1))
        with self.assertRaises(main.VerificationError):
            main.actual_parameters(main.cost_rows(((0,),), (None,), (0,)))

    def test_05_infinite_strict_gap_symbolic_certificates(self) -> None:
        star = main.shared_center_certificate(2, 3)
        self.assertEqual(Fraction(star["actual_slope"]), 3)
        self.assertEqual(Fraction(star["secondary_intercept"]), 2)
        self.assertEqual(star["global_intercept"], "infinity")
        self.assertEqual(star["secondary_defect_rule"], "a")
        saturation = main.combined_saturation_certificate(0, 1, 6)
        self.assertEqual(Fraction(saturation["time"]), 63)
        self.assertEqual(Fraction(saturation["value_lower_bound"]), 69)
        self.assertEqual(Fraction(saturation["value_upper_bound"]), 70)
        self.assertEqual(Fraction(saturation["ratio_upper_bound"]), Fraction(10, 9))
        cutoff = main.combined_cutoff_certificate(0, 1, 5)
        self.assertEqual(Fraction(cutoff["base_cost"]), Fraction(161, 32))
        self.assertEqual(Fraction(cutoff["direction_cost"]), Fraction(33, 32))
        self.assertEqual(Fraction(cutoff["direction_excess_over_actual_slope"]),
                         Fraction(1, 32))
        self.assertFalse(cutoff["exact_actual_slope_with_finite_base_attained"])
        for horizon in range(6):
            for time in (Fraction(0), Fraction(1, 2), Fraction(3)):
                self.assertEqual(main.divergent_prefix_value(horizon, time),
                                 main.divergent_prefix_direct(horizon, time))
        lower, upper, width = main.combined_value_band(0, 1, 7, Fraction(15))
        self.assertEqual(upper - lower, width)
        self.assertEqual(width, Fraction(1, 8))
        self.assertEqual(self.infinite["shared_center_certificate_count"], 5)
        self.assertEqual(self.infinite["prefix_direct_check_count"], 30)
        self.assertEqual(self.infinite["combined_value_band_check_count"], 45)
        self.assertEqual(self.infinite["saturation_certificate_count"], 8)
        self.assertEqual(self.infinite["cutoff_certificate_count"], 15)
        self.assertEqual(self.infinite["combined_secondary_intercept"], "infinity")
        self.assertFalse(self.infinite["infinite_sets_enumerated"])
        self.assertFalse(self.infinite["finite_prefixes_replace_general_proof"])
        with self.assertRaises(main.VerificationError):
            main.shared_center_certificate(0, 0)
        with self.assertRaises(main.VerificationError):
            main.combined_saturation_certificate(0, 1, 0)
        with self.assertRaises(main.VerificationError):
            main.combined_cutoff_certificate(0, 1, -1)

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
        self.assertIn("combination-based enumeration", source)
        self.assertIn("left/right product", source)
        self.assertIn("Independent closed form", source)
        self.assertEqual(readonly.build_audit(), self.primary)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_actual_slope_intercept",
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
        self.assertEqual(sha256(ROUND056_MODULE),
                         "2cff36440f4aa2ebba347a68670cb5f06d6b9b072d564a2e658e1f6c486702de")
        self.assertEqual(sha256(ROUND056_READONLY),
                         "e29c06f4d4901ad99c0b93a0f2678aba2f951d56f4ac9ed5fac8f511bc7de4cb")
        self.assertEqual(sha256(ROUND056_THEOREM),
                         "1b950f9d68a10f57a7a04c42ae6487063d884ceae48bce2b8ac87eaa076a0b42")
        self.assertEqual(sha256(ROUND056_RECORD),
                         "1a98317a05f2927c56f1f32fc8cc73b4f85499bd1ed2b0e374fc81c85487473a")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        if not WITNESS.exists():
            self.skipTest("pre-witness run: frozen predecessor checks passed")
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 57)
        self.assertEqual(payload["claim_ids"], ["B01-T155", "B01-T156"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T155", "B01-T156"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record = RECORD.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第058轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        if WITNESS.exists():
            self.assertIn("第057轮", branch_readme)
            self.assertIn("第057轮", outcomes)
            self.assertIn("第057轮", reproduction)
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        for path in (THEOREM, RECORD, ROOT / "分支01/README.md",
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
