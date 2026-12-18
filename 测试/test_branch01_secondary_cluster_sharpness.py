"""Round 059 focused tests; no repository-wide test discovery."""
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

from typeb.transport import branch01_secondary_cluster_sharpness as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_secondary_cluster_sharpness.py"
READONLY = ROOT / "测试/只读分支01第059轮二级聚点验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的二级聚点逆命题边界.md"
WITNESS = ROOT / "见证/运输/branch01-secondary-cluster-sharpness.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
RECORD = ROOT / "思维过程/分支01/第059轮-2026-12-13.md"
ROUND058_MODULE = ROOT / "src/typeb/transport/branch01_secondary_optimal_convergence.py"
ROUND058_READONLY = ROOT / "测试/只读分支01第058轮二级最优解验证.py"
ROUND058_THEOREM = ROOT / "文档/分支01/定理/横超射线值的二级最优解聚点与永不激活边界.md"
ROUND058_RECORD = ROOT / "思维过程/分支01/第058轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-secondary-optimal-convergence.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_059", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round059SecondaryClusterSharpnessTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_two_arm_audit"]
        cls.infinite = cls.primary["infinite_two_arm_audit"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "扩展实值非负权重", "\\gamma<\\infty",
            "非空紧致子集", "有限交性质", "紧致Hausdorff空间", "子网",
            "\\mathfrak M_*=\\{R_*\\}", "S_\\alpha\\longrightarrow R_*",
            "四个顶点", "四元边", "E_B(t)<E_A(t)", "逐对并",
            "\\mathfrak M_*=\\{R_A,R_B\\}",
            "\\mathfrak C((S_\\alpha))=\\{R_B\\}",
            "任何有限时刻都不是全局最优横超", "任意无限输入统一算法",
            "原 ballot 字问题",
        ):
            self.assertIn(phrase, text)
        self.assertEqual(text.count(r"\["), text.count(r"\]"))
        self.assertEqual(text.count(r"\("), text.count(r"\)"))
        law = self.primary["secondary_cluster_sharpness_law"]
        self.assertTrue(law["arbitrary_nonempty_ground_set"])
        self.assertTrue(law["extended_nonnegative_weights_allowed"])
        self.assertTrue(law["finite_secondary_intercept_required"])
        self.assertTrue(law["late_cluster_set_nonempty"])
        self.assertTrue(law["late_cluster_set_closed_and_compact"])
        self.assertTrue(law["late_cluster_set_contained_in_secondary_optimal_set"])
        self.assertTrue(law["singleton_secondary_optimal_set_forces_convergence"])
        self.assertTrue(law["convergence_applies_to_every_optimal_selection_net"])
        self.assertFalse(law["metrizability_required"])
        self.assertFalse(law["general_converse_for_finite_secondary_optimal_sets_claimed"])
        boundary = self.primary["secondary_converse_counterexample"]
        self.assertTrue(boundary["all_actual_edges_have_size_four"])
        self.assertTrue(boundary["secondary_optimal_set_has_exactly_two_points"])
        self.assertTrue(boundary["late_cluster_set_has_exactly_one_point"])
        self.assertTrue(boundary["one_secondary_minimizer_is_never_a_cluster_point"])
        self.assertTrue(boundary["invisible_minimizer_is_never_optimal_at_finite_time"])
        self.assertFalse(self.primary["scope"]["complete_converse_cluster_characterization_claimed"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in (
            "finite_two_arm_audit", "closed_pair_defect", "closed_form_certificate",
            "strict_dominance_certificate", "model_parameter_certificate",
            "infinite_two_arm_audit",
        ):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("WITNESS", dumped)
        self.assertNotIn("--force", source)
        self.assertNotIn("scipy", source)
        self.assertIn("separately", source)
        self.assertIn("No saved target, solver", source)

    def test_03_all_finite_two_arm_audits(self) -> None:
        expected = {
            "arm_pair_count": 100,
            "arm_hypergraph_total": 200,
            "cross_edge_total": 169,
            "product_transversal_total": 1040,
            "branch_law_check_count": 100,
            "cost_additivity_check_count": 1040,
            "value_min_check_count": 300,
            "finite_secondary_minimizer_total": 106,
            "finite_late_secondary_activation_check_count": 106,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["arm_universe_sizes"], [1, 2])
        self.assertTrue(self.finite["finite_ground_sets_make_the_converse_hold_at_a_late_time"])
        self.assertFalse(self.finite["finite_activation_exported_to_infinite_models"])
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])

    def test_04_explicit_two_arm_crossings_phases_and_guards(self) -> None:
        for arm in main.ARMS:
            for index in range(7):
                crossing = main.crossing_time(arm, index)
                self.assertEqual(crossing, Fraction((1 if arm == "A" else 3)
                                                    * (1 << index)))
                left = (main.left_base(arm, index)
                        + crossing * main.left_direction(arm, index))
                self.assertEqual(left, main.right_base(index))
                self.assertEqual(main.pair_term(arm, index, crossing), left)
                self.assertEqual(main.pair_term(arm, index, crossing + 1),
                                 main.right_base(index))
        expected_values = {
            "A": {Fraction(0): Fraction(1, 2), Fraction(1, 2): Fraction(2, 3),
                  Fraction(1): Fraction(5, 6), Fraction(2): Fraction(11, 12),
                  Fraction(7): Fraction(187, 192), Fraction(16): Fraction(95, 96)},
            "B": {Fraction(0): Fraction(1, 4), Fraction(1, 2): Fraction(1, 3),
                  Fraction(1): Fraction(5, 12), Fraction(2): Fraction(7, 12),
                  Fraction(3): Fraction(3, 4), Fraction(7): Fraction(85, 96),
                  Fraction(16): Fraction(91, 96)},
        }
        for arm, values in expected_values.items():
            for time, value in values.items():
                self.assertEqual(main.closed_pair_defect(arm, time), value)
            for horizon in range(5):
                for time in (Fraction(0), Fraction(1, 2), Fraction(3)):
                    self.assertEqual(main.prefix_pair_value(arm, horizon, time),
                                     main.prefix_pair_direct(arm, horizon, time))
        self.assertEqual(main.phase_index("A", Fraction(8)), 4)
        self.assertEqual(main.phase_index("B", Fraction(2)), 0)
        self.assertEqual(main.phase_index("B", Fraction(3)), 1)
        self.assertEqual(main.phase_index("B", Fraction(7)), 2)
        with self.assertRaises(main.VerificationError):
            main.right_base(-1)
        with self.assertRaises(main.VerificationError):
            main.phase_index("A", Fraction(-1))
        with self.assertRaises(main.VerificationError):
            main.left_base("C", 0)
        with self.assertRaises(main.VerificationError):
            main.prefix_pair_direct("B", -1, Fraction(0))

    def test_05_infinite_dominance_and_two_minimizer_certificates(self) -> None:
        certificate = main.closed_form_certificate("B", Fraction(7))
        self.assertEqual(certificate["phase"], 2)
        self.assertEqual(Fraction(certificate["pair_defect_value"]), Fraction(85, 96))
        self.assertEqual(Fraction(certificate["distance_to_limit"]), Fraction(11, 96))
        self.assertTrue(certificate["distance_strictly_positive"])
        self.assertTrue(certificate["residual_band_checked"])
        dominance = main.strict_dominance_certificate(Fraction(7))
        self.assertEqual(dominance["strict_witness_index"], 2)
        self.assertEqual(Fraction(dominance["one_term_gap_lower_bound"]), Fraction(5, 128))
        self.assertEqual(Fraction(dominance["exact_pair_defect_gap"]), Fraction(17, 192))
        model = main.model_parameter_certificate(2, 3)
        self.assertEqual(Fraction(model["actual_slope"]), 3)
        self.assertEqual(Fraction(model["secondary_intercept"]), 3)
        self.assertEqual(Fraction(model["initial_value"]), Fraction(9, 4))
        self.assertEqual(model["secondary_minimizers"], ["R_A", "R_B"])
        self.assertEqual(model["late_cluster_points"], ["R_B"])
        self.assertTrue(model["invisible_minimizer_never_optimal_at_finite_time"])
        self.assertEqual(self.infinite["closed_form_certificate_count"], 26)
        self.assertEqual(self.infinite["geometric_tail_identity_check_count"], 78)
        self.assertEqual(self.infinite["nonactivation_check_count"], 26)
        self.assertEqual(self.infinite["residual_band_check_count"], 19)
        self.assertEqual(self.infinite["prefix_direct_check_count"], 60)
        self.assertEqual(self.infinite["canonical_optimal_choice_check_count"], 185)
        self.assertEqual(self.infinite["strict_dominance_certificate_count"], 13)
        self.assertEqual(self.infinite["termwise_order_check_count"], 98)
        self.assertEqual(self.infinite["parameter_certificate_count"], 5)
        self.assertEqual(self.infinite["parameter_value_check_count"], 20)
        self.assertEqual(self.infinite["late_coordinate_certificate_count"], 10)
        self.assertEqual(self.infinite["secondary_minimizer_count"], 2)
        self.assertEqual(self.infinite["late_cluster_point_count"], 1)
        self.assertFalse(self.infinite["every_secondary_minimizer_is_a_cluster_point"])
        self.assertFalse(self.infinite["infinite_sets_enumerated"])
        self.assertFalse(self.infinite["finite_prefixes_replace_general_proof"])
        with self.assertRaises(main.VerificationError):
            main.model_parameter_certificate(0, 0)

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
        self.assertIn("Combination-based enumeration", source)
        self.assertIn("left/right products", source)
        self.assertIn("independent geometric-tail arithmetic", source)
        self.assertEqual(readonly.build_audit(), self.primary)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_secondary_cluster_sharpness",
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
        frozen = {
            ROUND058_MODULE: "219132e65c94bd74326f99265712402b7d726739a4eb553ec01eceb3a840ad08",
            ROUND058_READONLY: "ff158972a8136e0f99069adc547b371fb1535b073927712c9d33db5408c9c253",
            ROUND058_THEOREM: "b44f3dea325994ef09f54a129cd063e3e0f9cea2d7d9bfb93bb59939f8558a69",
            ROUND058_RECORD: "daeb3e11751c07a0ed07a30451c0562391c7df045f71937eaaecd597d375da55",
        }
        for path, expected in frozen.items():
            self.assertEqual(sha256(path), expected)
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        if not WITNESS.exists():
            self.skipTest("pre-witness run: frozen predecessor checks passed")
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 59)
        self.assertEqual(payload["claim_ids"], ["B01-T159", "B01-T160"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T159", "B01-T160"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record = RECORD.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第060轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        if WITNESS.exists():
            self.assertIn("第059轮", branch_readme)
            self.assertIn("第059轮", outcomes)
            self.assertIn("第059轮", reproduction)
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
