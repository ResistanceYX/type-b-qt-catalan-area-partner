"""Round 058 focused tests; no repository-wide test discovery."""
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

from typeb.transport import branch01_secondary_optimal_convergence as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_secondary_optimal_convergence.py"
READONLY = ROOT / "测试/只读分支01第058轮二级最优解验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的二级最优解聚点与永不激活边界.md"
WITNESS = ROOT / "见证/运输/branch01-secondary-optimal-convergence.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
RECORD = ROOT / "思维过程/分支01/第058轮-2026-12-13.md"
ROUND057_MODULE = ROOT / "src/typeb/transport/branch01_actual_slope_intercept.py"
ROUND057_READONLY = ROOT / "测试/只读分支01第057轮实际斜率验证.py"
ROUND057_THEOREM = ROOT / "文档/分支01/定理/横超射线值的实际斜率与二级截距公式.md"
ROUND057_RECORD = ROOT / "思维过程/分支01/第057轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-actual-slope-intercept.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_058", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round058SecondaryOptimalConvergenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_cluster_audit"]
        cls.infinite = cls.primary["infinite_nonactivation_audit"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "扩展实值非负权重", "\\gamma<\\infty",
            "每个聚点都属于二级最优集", "子网", "下半连续性",
            "w(S_\\alpha)\\longrightarrow\\gamma",
            "v(S_\\alpha)\\longrightarrow\\eta",
            "t_\\alpha(v(S_\\alpha)-\\eta)\\longrightarrow0",
            "唯一二级最优横超", "渐近线永不激活", "交叉时刻",
            "E(t)=1-2^{-(N+1)}+\\frac{t}{3}4^{-N}",
            "S_t\\longrightarrow R_*", "任意无限输入统一算法",
            "原 ballot 字问题",
        ):
            self.assertIn(phrase, text)
        self.assertEqual(text.count(r"\["), text.count(r"\]"))
        self.assertEqual(text.count(r"\("), text.count(r"\)"))
        theorem = self.primary["secondary_optimal_cluster_law"]
        self.assertTrue(theorem["arbitrary_nonempty_ground_set"])
        self.assertTrue(theorem["extended_nonnegative_weights_allowed"])
        self.assertTrue(theorem["finite_secondary_intercept_required"])
        self.assertTrue(theorem["secondary_optimal_set_nonempty"])
        self.assertTrue(theorem["base_costs_converge_to_secondary_intercept"])
        self.assertTrue(theorem["direction_costs_converge_to_actual_slope"])
        self.assertTrue(theorem["time_times_direction_excess_converges_to_zero"])
        self.assertTrue(theorem["nets_allowed_for_nonmetrizable_product_spaces"])
        self.assertFalse(theorem["every_secondary_minimizer_is_a_cluster_point_claimed"])
        self.assertFalse(theorem["finite_time_asymptote_activation_claimed"])
        boundary = self.primary["finite_nonactivation_boundary"]
        self.assertTrue(boundary["unique_secondary_minimizer"])
        self.assertTrue(boundary["unique_minimizer_never_active_at_finite_time"])
        self.assertTrue(boundary["exact_dyadic_phase_closed_form"])
        self.assertFalse(self.primary["scope"]["complete_converse_cluster_characterization_claimed"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in (
            "finite_cluster_audit", "closed_pair_defect", "closed_form_certificate",
            "model_parameter_certificate", "infinite_nonactivation_audit",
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

    def test_03_all_finite_cluster_audits(self) -> None:
        expected = {
            "universe_size_total": 6,
            "hypergraph_count": 138,
            "extended_weighted_instance_count": 93978,
            "finite_ray_feasible_instance_count": 28803,
            "infeasible_instance_count": 65175,
            "feasible_transversal_total": 105670,
            "secondary_optimal_transversal_total": 33411,
            "strict_slope_gap_instance_count": 898,
            "positive_time_value_check_count": 86837,
            "optimal_transversal_check_count": 101137,
            "base_cost_bound_check_count": 101137,
            "direction_excess_bound_check_count": 101137,
            "defect_decomposition_check_count": 101137,
            "late_optimal_transversal_check_count": 99796,
            "late_secondary_optimality_check_count": 99796,
            "weighted_direction_excess_vanishing_check_count": 99796,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["universe_sizes"], [1, 2, 3])
        self.assertEqual(self.finite["weight_alphabet"], [0, 1, "infinity"])
        self.assertTrue(self.finite["finite_targets_eventually_activate_the_asymptote"])
        self.assertFalse(self.finite["finite_activation_exported_to_infinite_models"])
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])
        self.assertEqual(self.finite["extended_weighted_instance_count"],
                         self.finite["finite_ray_feasible_instance_count"]
                         + self.finite["infeasible_instance_count"])

    def test_04_explicit_crossings_phases_and_guards(self) -> None:
        for index in range(7):
            crossing = main.crossing_time(index)
            self.assertEqual(crossing, Fraction(1 << index))
            left = main.left_base(index) + crossing * main.left_direction(index)
            self.assertEqual(left, main.right_base(index))
            self.assertEqual(main.pair_term(index, crossing), left)
            self.assertEqual(main.pair_term(index, crossing + 1),
                             main.right_base(index))
        expected_values = {
            Fraction(0): Fraction(1, 2), Fraction(1, 2): Fraction(2, 3),
            Fraction(1): Fraction(5, 6), Fraction(2): Fraction(11, 12),
            Fraction(7): Fraction(187, 192), Fraction(16): Fraction(95, 96),
        }
        for time, value in expected_values.items():
            self.assertEqual(main.closed_pair_defect(time), value)
        self.assertEqual(main.phase_index(Fraction(0)), 0)
        self.assertEqual(main.phase_index(Fraction(1)), 1)
        self.assertEqual(main.phase_index(Fraction(7)), 3)
        self.assertEqual(main.phase_index(Fraction(8)), 4)
        for horizon in range(5):
            for time in (Fraction(0), Fraction(1, 2), Fraction(3)):
                self.assertEqual(main.prefix_pair_value(horizon, time),
                                 main.prefix_pair_direct(horizon, time))
        with self.assertRaises(main.VerificationError):
            main.right_base(-1)
        with self.assertRaises(main.VerificationError):
            main.phase_index(Fraction(-1))
        with self.assertRaises(main.VerificationError):
            main.prefix_pair_direct(-1, Fraction(0))

    def test_05_infinite_nonactivation_symbolic_certificates(self) -> None:
        certificate = main.closed_form_certificate(Fraction(7))
        self.assertEqual(certificate["phase"], 3)
        self.assertEqual(Fraction(certificate["pair_defect_value"]), Fraction(187, 192))
        self.assertEqual(Fraction(certificate["distance_to_limit"]), Fraction(5, 192))
        self.assertTrue(certificate["distance_strictly_positive"])
        self.assertTrue(certificate["residual_band_checked"])
        initial = main.closed_form_certificate(Fraction(0))
        self.assertEqual(initial["phase"], 0)
        self.assertFalse(initial["residual_band_checked"])
        model = main.model_parameter_certificate(2, 3)
        self.assertEqual(Fraction(model["actual_slope"]), 3)
        self.assertEqual(Fraction(model["secondary_intercept"]), 3)
        self.assertEqual(Fraction(model["initial_value"]), Fraction(5, 2))
        self.assertFalse(model["unique_secondary_minimizer_activated_at_finite_time"])
        self.assertTrue(model["all_late_optimal_transversals_converge_to_it"])
        self.assertEqual(main.canonical_pair_choice(2, Fraction(7)), "right")
        self.assertEqual(main.canonical_pair_choice(3, Fraction(7)), "left")
        self.assertEqual(self.infinite["closed_form_certificate_count"], 13)
        self.assertEqual(self.infinite["geometric_tail_identity_check_count"], 39)
        self.assertEqual(self.infinite["nonactivation_check_count"], 13)
        self.assertEqual(self.infinite["residual_band_check_count"], 11)
        self.assertEqual(self.infinite["prefix_direct_check_count"], 30)
        self.assertEqual(self.infinite["canonical_optimal_choice_check_count"], 100)
        self.assertEqual(self.infinite["parameter_certificate_count"], 5)
        self.assertEqual(self.infinite["parameter_value_check_count"], 20)
        self.assertEqual(self.infinite["late_coordinate_certificate_count"], 10)
        self.assertFalse(self.infinite["asymptote_activated_at_some_finite_time"])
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
                prefix + ["-m", "typeb.transport.branch01_secondary_optimal_convergence",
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
        self.assertEqual(sha256(ROUND057_MODULE),
                         "8bf454264823917425a91815d3e08005f19df558640b8ea93b7a5db79e93c164")
        self.assertEqual(sha256(ROUND057_READONLY),
                         "d652c132d688a1e63bb7dc1268fa0e148d909b8e3c754e1201f8c77c7fd09455")
        self.assertEqual(sha256(ROUND057_THEOREM),
                         "0710f67f97ad99bd73d258ca8f2e4fed8903821ed7c435a9b83206b66318d8ce")
        self.assertEqual(sha256(ROUND057_RECORD),
                         "cc95df8fa6fc0c3b8b594a3c5b362609c116b4c7b1876eaa770e21a1e6d59389")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        if not WITNESS.exists():
            self.skipTest("pre-witness run: frozen predecessor checks passed")
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 58)
        self.assertEqual(payload["claim_ids"], ["B01-T157", "B01-T158"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T157", "B01-T158"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record = RECORD.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第059轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        if WITNESS.exists():
            self.assertIn("第058轮", branch_readme)
            self.assertIn("第058轮", outcomes)
            self.assertIn("第058轮", reproduction)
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
