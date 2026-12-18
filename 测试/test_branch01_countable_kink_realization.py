"""Round 055 focused tests; no repository-wide test discovery."""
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

from typeb.transport import branch01_countable_kink_realization as main

ROOT = Path(__file__).resolve().parents[1]
MODULE = ROOT / "src/typeb/transport/branch01_countable_kink_realization.py"
READONLY = ROOT / "测试/只读分支01第055轮可数折点实现验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的可数折点谱与任意实现.md"
WITNESS = ROOT / "见证/运输/branch01-countable-kink-realization.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
RECORD = ROOT / "思维过程/分支01/第055轮-2026-12-13.md"
ROUND054_MODULE = ROOT / "src/typeb/transport/branch01_finite_core_piecewise_value.py"
ROUND054_READONLY = ROOT / "测试/只读分支01第054轮有限核心分段值验证.py"
ROUND054_THEOREM = ROOT / "文档/分支01/定理/有限本质基的有限核心与最优值分段线性.md"
ROUND054_RECORD = ROOT / "思维过程/分支01/第054轮-2026-12-13.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-finite-core-piecewise-value.json"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


spec = importlib.util.spec_from_file_location("branch01_readonly_055", READONLY)
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)


class Branch01Round055CountableKinkRealizationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.finite = cls.primary["finite_threshold_audit"]
        cls.lines = cls.primary["finite_line_envelope_audit"]
        cls.symbolic = cls.primary["symbolic_countable_realization_audit"]

    def test_01_general_proof_and_scope(self) -> None:
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "任意非空基集", "有限凹性", "有理分隔子", "至多可数",
            "有限本质基", "至多 \\(m-1\\) 个真实折点", "任意可数正实数集合",
            "有限截取—尾部估计", "重复", "每个正无理点", "不替代",
            "任意无限输入的统一编码", "原 ballot 字问题",
        ):
            self.assertIn(phrase, text)
        self.assertEqual(text.count(r"\["), text.count(r"\]"))
        self.assertEqual(text.count(r"\("), text.count(r"\)"))
        self.assertNotIn("就恰为 \\(a_k\\)", text)
        theorem = self.primary["countable_kink_bound"]
        self.assertTrue(theorem["arbitrary_nonempty_ground_set"])
        self.assertTrue(theorem["finite_actual_edges"])
        self.assertTrue(theorem["interior_kink_set_at_most_countable"])
        self.assertTrue(theorem["rational_separator_proof"])
        self.assertFalse(theorem["uncountable_kink_set_possible"])
        realization = self.primary["countable_kink_realization"]
        self.assertTrue(realization["every_countable_positive_real_set_realized_exactly"])
        self.assertTrue(realization["all_actual_edges_have_size_two"])
        self.assertTrue(realization["base_weights_and_direction_are_ell_one"])
        self.assertTrue(realization["left_and_right_derivative_series_proved"])
        self.assertTrue(realization[
            "no_extra_kinks_at_accumulation_points_outside_prescribed_set"])
        self.assertTrue(realization["dense_positive_rationals_realizable"])
        self.assertFalse(realization["arbitrary_concave_function_representation_claimed"])
        self.assertFalse(realization["infinite_essential_basis_claimed_necessary"])
        self.assertFalse(self.primary["scope"]["uniform_algorithm_for_arbitrary_infinite_inputs"])
        self.assertFalse(self.primary["scope"]["original_ballot_problem_solved"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in (
            "normalized_coefficient", "dense_rational_certificate",
            "geometric_kink_certificate", "unbounded_kink_certificate",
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

    def test_03_all_finite_threshold_audits(self) -> None:
        expected = {
            "threshold_family_count": 66,
            "empty_threshold_family_count": 1,
            "repeated_threshold_family_count": 2,
            "pair_edge_total": 170,
            "distinct_threshold_total": 168,
            "weighted_norm_bound_check_count": 66,
            "binary_transversal_total": 517,
            "unique_base_optimum_check_count": 66,
            "value_check_count": 768,
            "right_secant_check_count": 768,
            "left_secant_check_count": 702,
            "base_right_derivative_check_count": 66,
            "kink_membership_check_count": 702,
            "kink_time_count": 168,
            "smooth_time_count": 534,
            "repeated_mass_check_count": 2,
            "rational_separator_count": 168,
            "separator_order_check_count": 167,
            "finite_core_kink_bound_check_count": 66,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.finite[key], value, key)
        self.assertEqual(self.finite["candidate_subset_universe"],
                         ["1/4", "1/2", "1", "2", "4"])
        self.assertTrue(self.finite["subset_and_reverse_families"])
        self.assertFalse(self.finite["finite_enumeration_replaces_general_proof"])
        self.assertEqual(self.finite["kink_time_count"] + self.finite["smooth_time_count"], 702)

    def test_04_all_finite_line_envelopes_and_sharp_example(self) -> None:
        expected = {
            "line_family_count": 819,
            "line_total": 2358,
            "intersection_candidate_count": 450,
            "candidate_value_check_count": 450,
            "candidate_right_secant_check_count": 450,
            "candidate_left_secant_check_count": 450,
            "true_kink_count": 264,
            "smooth_candidate_count": 186,
            "noncandidate_smooth_check_count": 2307,
            "line_kink_bound_check_count": 819,
            "line_separator_count": 264,
            "line_separator_order_check_count": 6,
            "maximum_kinks_in_three_line_family": 2,
            "families_attaining_line_bound_count": 33,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(self.lines[key], value, key)
        self.assertEqual(self.lines["intercepts"], [0, 1, 4])
        self.assertEqual(self.lines["slopes"], [0, 1, 3])
        example = ((0, 3), (1, 1), (4, 0))
        self.assertEqual(main.line_intersection_candidates(example),
                         (Fraction(1, 2), Fraction(4, 3), Fraction(3)))
        self.assertEqual(main.active_line_derivatives(example, Fraction(1, 2)),
                         (Fraction(1), Fraction(3)))
        self.assertEqual(main.active_line_derivatives(example, Fraction(4, 3)),
                         (Fraction(1), Fraction(1)))
        self.assertEqual(main.active_line_derivatives(example, Fraction(3)),
                         (Fraction(0), Fraction(1)))
        self.assertEqual(main.line_envelope_value(example, Fraction(2)), Fraction(3))
        self.assertFalse(self.lines["finite_enumeration_replaces_general_proof"])

    def test_05_arbitrary_parameter_and_repetition_certificates(self) -> None:
        row = main.dense_rational_certificate(11, 13)
        index = main.pairing_index(11, 13)
        self.assertEqual(main.cantor_pair(index), (11, 13))
        self.assertEqual(row["pairing_index"], index)
        threshold = Fraction(11, 13)
        self.assertEqual(Fraction(row["jump_mass_lower_bound"]),
                         main.normalized_coefficient(index, threshold))
        self.assertGreater(Fraction(row["jump_mass_lower_bound"]), 0)
        for index in range(80):
            pair = main.cantor_pair(index)
            self.assertEqual(main.pairing_index(*pair), index)
        repeated = (Fraction(1, 2), Fraction(1, 2), Fraction(2))
        coefficients = tuple(main.normalized_coefficient(i, r)
                             for i, r in enumerate(repeated))
        mass = coefficients[0] + coefficients[1]
        self.assertEqual(main.left_derivative_series(repeated, coefficients, Fraction(1, 2))
                         - main.right_derivative_series(repeated, coefficients, Fraction(1, 2)),
                         mass)
        self.assertNotEqual(mass, coefficients[0])
        geometric = main.geometric_kink_certificate(Fraction(7, 5), 6)
        self.assertEqual(Fraction(geometric["threshold"]), Fraction(7, 5) ** -6)
        self.assertEqual(Fraction(geometric["left_derivative"])
                         - Fraction(geometric["right_derivative"]),
                         Fraction(geometric["jump_mass"]))
        unbounded = main.unbounded_kink_certificate(37)
        self.assertEqual(unbounded["index"], 36)
        self.assertGreater(Fraction(unbounded["jump_mass"]), 0)
        self.assertEqual(Fraction(main.normalized_tail_certificate(9)[
            "coefficient_tail_upper_bound"]), Fraction(2, 2 ** 9))
        self.assertEqual(self.symbolic["dense_rational_certificate_count"], 6)
        self.assertEqual(self.symbolic["tail_certificate_count"], 5)
        self.assertEqual(self.symbolic["geometric_certificate_count"], 5)
        self.assertEqual(self.symbolic["unbounded_certificate_count"], 4)
        self.assertFalse(self.symbolic["infinite_sets_enumerated"])
        for parameters in ((0, 1), (1, 0), (True, 2)):
            with self.assertRaises(main.VerificationError):
                main.dense_rational_certificate(*parameters)
        with self.assertRaises(main.VerificationError):
            main.normalized_coefficient(-1, Fraction(1))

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
        self.assertIn("Independent diagonal-walk", source)
        self.assertIn("direct per-edge minima", source)
        self.assertIn("midpoint rational", source)
        self.assertEqual(readonly.build_audit(), self.primary)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_countable_kink_realization",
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
        self.assertEqual(sha256(ROUND054_MODULE),
                         "50a7242998b28a21b3bee65a248879b479c1eb9500c646e25ce5ae90b2c9e81c")
        self.assertEqual(sha256(ROUND054_READONLY),
                         "adaae01d147bf62ad14d53ac3c65c3cb448ba54384cd8455af1f36fb602a1328")
        self.assertEqual(sha256(ROUND054_THEOREM),
                         "9842c956859f46e50bfbb39b688d42ab0a38a2bced06e850d984004e7e30f5f7")
        self.assertEqual(sha256(ROUND054_RECORD),
                         "1f2a101911ba9339136d55ee801d2ecba6295b8d56ad712d4d47a225571da708")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        if not WITNESS.exists():
            self.skipTest("pre-witness run: frozen predecessor checks passed")
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 55)
        self.assertEqual(payload["claim_ids"], ["B01-T151", "B01-T152"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T151", "B01-T152"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record = RECORD.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第056轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        if WITNESS.exists():
            self.assertIn("第055轮", branch_readme)
            self.assertIn("第055轮", outcomes)
            self.assertIn("第055轮", reproduction)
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
