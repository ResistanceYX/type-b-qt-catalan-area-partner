"""Round 056 focused tests; no repository-wide test discovery."""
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

from typeb.transport import branch01_asymptotic_transversal_line as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_asymptotic_transversal_line.py"
READONLY = ROOT / "测试/只读分支01第056轮渐近线验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的精确渐近线与无限截距边界.md"
WITNESS = ROOT / "见证/运输/branch01-asymptotic-transversal-line.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
RECORD = ROOT / "思维过程/分支01/第056轮-2026-12-13.md"
ROUND055_MODULE = ROOT / "src/typeb/transport/branch01_countable_kink_realization.py"
ROUND055_READONLY = ROOT / "测试/只读分支01第055轮可数折点实现验证.py"
ROUND055_THEOREM = ROOT / "文档/分支01/定理/横超射线值的可数折点谱与任意实现.md"
ROUND055_RECORD = ROOT / "思维过程/分支01/第055轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-countable-kink-realization.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_056", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round056AsymptoticTransversalLineTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_transversal_audit"]
        cls.certificates = cls.primary["single_edge_and_pair_audit"]
        cls.divergent = cls.primary["symbolic_infinite_intercept_audit"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "扩展实值权重", "存在 \\(R_0", "紧致聚点",
            "G(t)\\uparrow\\beta", "\\beta=\\infty", "精确渐近仿射线",
            "D_+F(t)\\longrightarrow L", "不需有限本质基", "零斜率与无限截距",
            "F(t)\\le N+(1+t)2^{-N}", "有限前缀不替代", "任意无限输入的统一编码",
            "原 ballot 字问题",
        ):
            self.assertIn(phrase, text)
        self.assertEqual(text.count(r"\["), text.count(r"\]"))
        self.assertEqual(text.count(r"\("), text.count(r"\)"))
        theorem = self.primary["exact_asymptotic_defect"]
        self.assertTrue(theorem["arbitrary_nonempty_ground_set"])
        self.assertTrue(theorem["extended_nonnegative_weights_allowed"])
        self.assertTrue(theorem["defect_limit_equals_direction_optimal_base_infimum"])
        self.assertTrue(theorem["extended_infinite_intercept_covered"])
        self.assertTrue(theorem["infinite_intercept_forces_defect_to_diverge"])
        self.assertFalse(theorem["finite_essential_basis_required"])
        self.assertFalse(theorem["finite_time_asymptote_activation_claimed_in_general"])
        boundary = self.primary["infinite_intercept_boundary"]
        self.assertTrue(boundary["actual_slope_equals_global_direction_optimum_zero"])
        self.assertTrue(boundary["unique_direction_optimum_has_infinite_base_cost"])
        self.assertFalse(boundary["finite_affine_asymptote_at_global_direction_slope_exists"])
        self.assertFalse(self.primary["scope"]["uniform_algorithm_for_arbitrary_infinite_inputs"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in (
            "single_edge_asymptotic_certificate", "geometric_pair_asymptotic_certificate",
            "divergent_left_cost", "divergent_value_band",
            "divergent_saturation_certificate", "cutoff_transversal_certificate",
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

    def test_03_all_finite_transversal_audits(self) -> None:
        expected = {
            "universe_size_total": 6,
            "hypergraph_count": 138,
            "empty_hypergraph_count": 3,
            "weighted_instance_count": 8328,
            "transversal_total": 23900,
            "direction_optimal_transversal_total": 14498,
            "intercept_optimal_transversal_total": 11051,
            "multiple_direction_optimum_instance_count": 4214,
            "multiple_intercept_optimum_instance_count": 2249,
            "positive_direction_optimum_instance_count": 5302,
            "positive_intercept_instance_count": 5520,
            "finite_value_check_count": 49960,
            "defect_bound_check_count": 49960,
            "defect_order_check_count": 41632,
            "ratio_lower_bound_check_count": 41632,
            "ratio_order_check_count": 33304,
            "asymptotic_value_check_count": 16656,
            "asymptotic_active_set_check_count": 16656,
            "asymptotic_derivative_check_count": 16656,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["universe_sizes"], [1, 2, 3])
        self.assertEqual(self.finite["weight_alphabet"], [0, 1])
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])
        self.assertEqual(self.finite["asymptotic_value_check_count"],
                         2 * self.finite["weighted_instance_count"])

    def test_04_single_edge_and_previous_pair_applications(self) -> None:
        row = main.single_edge_asymptotic_certificate((3, 1, 4, 0), (0, 2, 2, 2))
        self.assertEqual(Fraction(row["direction_optimum"]), 0)
        self.assertEqual(Fraction(row["asymptotic_intercept"]), 3)
        self.assertEqual(Fraction(row["activation_horizon"]), Fraction(3, 2))
        self.assertEqual(main.line_envelope_value((3, 1, 4, 0), (0, 2, 2, 2),
                                                  Fraction(3, 2)), 3)
        tied = main.single_edge_asymptotic_certificate((2, 0, 5), (1, 1, 1))
        self.assertEqual(tied["witness_index"], 1)
        self.assertEqual(Fraction(tied["asymptotic_intercept"]), 0)
        geometric = main.geometric_pair_asymptotic_certificate(Fraction(2), 1)
        self.assertEqual(Fraction(geometric["phase_time"]), Fraction(1, 2))
        self.assertEqual(Fraction(geometric["asymptotic_intercept"]), Fraction(10, 3))
        self.assertEqual(Fraction(geometric["strict_gap_to_asymptote"]), Fraction(1, 2))
        self.assertEqual(geometric["phase_endpoint"], "left")
        self.assertTrue(geometric["eventual_asymptote_attained"])
        self.assertEqual(self.certificates["single_edge_certificate_count"], 5)
        self.assertEqual(self.certificates["geometric_pair_certificate_count"], 5)
        self.assertFalse(self.certificates["previous_round_claim_reproved_as_new"])
        with self.assertRaises(main.VerificationError):
            main.single_edge_asymptotic_certificate((0,), (-1,))
        with self.assertRaises(main.VerificationError):
            main.geometric_pair_asymptotic_certificate(Fraction(1), 1)

    def test_05_infinite_intercept_symbolic_certificates(self) -> None:
        saturation = main.divergent_saturation_certificate(6)
        self.assertEqual(Fraction(saturation["time"]), 63)
        self.assertEqual(Fraction(saturation["value_lower_bound"]), 6)
        self.assertEqual(Fraction(saturation["value_upper_bound"]), 7)
        self.assertEqual(Fraction(saturation["ratio_upper_bound"]), Fraction(1, 9))
        cutoff = main.cutoff_transversal_certificate(5)
        self.assertEqual(Fraction(cutoff["base_cost"]), Fraction(161, 32))
        self.assertEqual(Fraction(cutoff["direction_cost"]), Fraction(1, 32))
        self.assertTrue(cutoff["direction_cost_positive"])
        self.assertFalse(cutoff["infinite_set_enumerated"])
        for horizon in range(6):
            for time in (Fraction(0), Fraction(1, 2), Fraction(3)):
                self.assertEqual(main.divergent_prefix_value(horizon, time),
                                 main.divergent_prefix_direct(horizon, time))
        lower, upper, width = main.divergent_value_band(7, Fraction(15))
        self.assertEqual(upper - lower, width)
        self.assertEqual(width, Fraction(16, 128))
        self.assertEqual(self.divergent["prefix_direct_check_count"], 30)
        self.assertEqual(self.divergent["value_band_check_count"], 40)
        self.assertEqual(self.divergent["saturation_certificate_count"], 8)
        self.assertEqual(self.divergent["cutoff_certificate_count"], 5)
        self.assertTrue(self.divergent["direction_is_ell_one"])
        self.assertFalse(self.divergent["base_is_ell_one"])
        self.assertFalse(self.divergent["infinite_sets_enumerated"])
        self.assertFalse(self.divergent["finite_prefixes_replace_general_proof"])
        with self.assertRaises(main.VerificationError):
            main.divergent_left_cost(-1, Fraction(0))
        with self.assertRaises(main.VerificationError):
            main.divergent_prefix_value(1, Fraction(-1))
        with self.assertRaises(main.VerificationError):
            main.divergent_saturation_certificate(0)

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
                prefix + ["-m", "typeb.transport.branch01_asymptotic_transversal_line",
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
        self.assertEqual(sha256(ROUND055_MODULE),
                         "cda22a8e6730c01cb38e296d428cce890acbc2d7a8ff34bb3b203217eeac430e")
        self.assertEqual(sha256(ROUND055_READONLY),
                         "65318bd6e6f4fd877e2f020ab79608fd3aa60c7566d5ccc3b223025178ba48fb")
        self.assertEqual(sha256(ROUND055_THEOREM),
                         "b104d18ee8f357cefbf73da4bbc5c209101fba12622293c1a1de0a26ed23e0d7")
        self.assertEqual(sha256(ROUND055_RECORD),
                         "5e40864efead7161af2e5b403967784acec546140b1bdfd9ce43f71fbc2a38f3")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        if not WITNESS.exists():
            self.skipTest("pre-witness run: frozen predecessor checks passed")
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 56)
        self.assertEqual(payload["claim_ids"], ["B01-T153", "B01-T154"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T153", "B01-T154"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record = RECORD.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第057轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        if WITNESS.exists():
            self.assertIn("第056轮", branch_readme)
            self.assertIn("第056轮", outcomes)
            self.assertIn("第056轮", reproduction)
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
