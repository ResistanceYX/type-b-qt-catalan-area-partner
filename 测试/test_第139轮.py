#!/usr/bin/env python3
"""第139轮：任意整数对角阈值族与保存残差出生上界障碍。"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from unittest import mock

from typeb.rowmotion import area_four_overflow_diagonal_thresholds as adt

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区对角阈值族.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区对角阈值残差有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区对角阈值验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_diagonal_thresholds.py"
HASH = "3a5ea294dfd0f951c824f0dc9f7248eee340cbe4b0a515edf72d25cc135e287e"
AUDIT_HASH = "60b0c76d0392c8690788049631c0130d78abd1cc1a43cdf644dae5d9d5e47025"
OLD_WITNESSES = {
    "面积四越区自适应末端解码.json": "7750d422ac5a01453d049e52fdd92ce06c301cbb2137667b50e99e9a1edbc637",
    "面积四越区有界后缀刚性.json": "f06448e1326644c4eef92027eadef94644997cabd94732dc72ac51cbd8be2be9",
    "面积四越区新生cohort支撑延拓.json": "6100826c4317edaafc115160d7c728ae8c219268adb9eea4b6d91c4e58bf3488",
    "面积四越区新生cohort支撑延拓有限审计.json": "1b3b38accb44e4a9da83f8d44da6529acc830611ca0160b42d6f88bb38f6588c",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def environment() -> dict[str, str]:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    return env


def run_replay(optimized: bool = False, witness: Path = WITNESS,
               audit: Path = AUDIT, hashes: bool = True) -> subprocess.CompletedProcess:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += [str(VERIFIER), "--witness", str(witness), "--audit-witness", str(audit)]
    if hashes:
        command += ["--sha256", HASH, "--audit-sha256", AUDIT_HASH]
    return subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)


class Round139Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = adt.build_analysis()
        cls.audit = adt.build_saved_target_audit()

    def test_01_dual_witnesses_and_old_hashes(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 4536)
        self.assertEqual(AUDIT.stat().st_size, 5008)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(json.loads(AUDIT.read_text(encoding="utf-8")), self.audit)
        self.assertEqual(self.main["metadata"]["round"], 139)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertTrue(self.audit["metadata"]["target_file_read"])
        self.assertFalse(self.audit["metadata"]["used_in_main_construction"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_formula_and_direct_path_certificates(self) -> None:
        formula = self.main["formula_path_certificate"]
        direct = self.main["direct_path_certificate"]
        self.assertEqual(formula["orders"], [4, 60])
        self.assertEqual(formula["overflow_positions"], 18271)
        self.assertEqual(formula["layer_evaluations"], 73084)
        self.assertEqual(set(formula["evaluations_by_rule"].values()), {18271})
        self.assertEqual(formula["cohort_birth_positions"], 30)
        self.assertTrue(formula["uniform_rule_identified_with_round138"])
        self.assertEqual(direct["actual_overflow_paths"], 131)
        self.assertEqual(direct["layer_evaluations"], 524)
        self.assertFalse(formula["saved_target_read"])
        self.assertFalse(direct["saved_target_read"])

    def test_03_arbitrary_integer_threshold_formulas(self) -> None:
        checked = 0
        for age in range(9):
            r = max(2, age)
            for z in range(11):
                for threshold in range(-5, 13):
                    row = adt.threshold_row(age, z, threshold)
                    self.assertEqual(row["H"], [max(0, x - threshold) for x in range(z + 1)])
                    self.assertEqual(row["layers"],
                                     [2 * r + 1 + z + min(x, threshold) for x in range(z + 1)])
                    self.assertEqual(row["eta"], max(0, z - threshold))
                    self.assertEqual(row["tau"], 2 * r + 1 + z + min(z, threshold))
                    self.assertEqual(row["sum_deviation"], adt.closed_form_deviation(z, threshold))
                    self.assertEqual(row["plateau_multiplicity"],
                                     max(1, min(z + 1, z - threshold + 1)))
                    expected_curvature = [-1 if 1 <= threshold < z and x == threshold else 0
                                          for x in range(1, z)]
                    self.assertEqual(row["curvature"], expected_curvature)
                    if z:
                        self.assertEqual(row["g"], 2 if 1 <= z <= threshold else 1)
                    checked += 1
        self.assertEqual(checked, 1782)
        certificate = self.main["cohort_certificate"]
        self.assertEqual(certificate["rows_checked"], 4641)
        self.assertEqual(certificate["positions_checked"], 41769)
        self.assertEqual(certificate["birth_rows_checked"], 273)
        self.assertEqual(certificate["prefix_T_i_edges_checked"], 37128)
        self.assertEqual(certificate["curvature_entries_checked"], 32760)
        self.assertEqual(certificate["rows_with_one_negative_curvature_checked"], 1560)

    def test_04_explicit_examples_cover_all_threshold_regimes(self) -> None:
        negative = adt.threshold_row(2, 5, -2)
        zero = adt.threshold_row(2, 5, 0)
        kink = adt.threshold_row(2, 5, 2)
        near = adt.threshold_row(2, 5, 4)
        high = adt.threshold_row(2, 5, 8)
        self.assertEqual(negative["layers"], [8] * 6)
        self.assertEqual(negative["sum_deviation"], 27)
        self.assertEqual(zero["layers"], [10] * 6)
        self.assertEqual(kink["layers"], [10, 11, 12, 12, 12, 12])
        self.assertEqual(kink["curvature"], [0, -1, 0, 0])
        self.assertEqual(kink["plateau_multiplicity"], 4)
        self.assertEqual(near["layers"], [10, 11, 12, 13, 14, 14])
        self.assertEqual(near["curvature"], [0, 0, 0, -1])
        self.assertEqual(high["layers"], [10, 11, 12, 13, 14, 15])
        self.assertEqual(high["g"], 2)
        self.assertEqual(high["sum_deviation"], 0)

    def test_05_birth_upper_bound_forced_platform_and_uniform_identification(self) -> None:
        for age in range(21):
            maximum = 2 * max(2, age) + 1
            for threshold in range(-20, 21):
                self.assertEqual(adt.birth_layer(age, threshold),
                                 maximum + min(0, threshold))
                self.assertLessEqual(adt.birth_layer(age, threshold), maximum)
        for n in range(4, 61):
            self.assertEqual(adt.forced_age0_row(n), [n - 1] * (n - 3))
        self.assertEqual(adt.newborn_age(4), 0)
        self.assertEqual(adt.newborn_age(5), 1)
        self.assertEqual(adt.newborn_age(6), 2)
        self.assertIsNone(adt.newborn_age(7))
        for age in range(16):
            for z in range(20):
                self.assertEqual(adt.uniform_row(age, z), adt.threshold_row(age, z, age))
        self.assertEqual(self.main["cohort_certificate"]["round138_uniform_rows_identified"], 221)
        self.assertEqual(self.main["cohort_certificate"]["forced_negative_two_age0_rows_checked"], 17)

    def test_06_uniform_rule_minimum_failure_is_order4(self) -> None:
        rows = self.audit["uniform_rule_comparisons"]
        self.assertEqual([row["order"] for row in rows], list(range(4, 10)))
        self.assertFalse(any(row["exact_match"] for row in rows))
        fourth = rows[0]
        self.assertEqual(fourth["predicted_layers"], {"0": [5]})
        self.assertEqual(fourth["saved_residual_counter"], [[3, 1]])
        self.assertEqual(fourth["missing_from_prediction"], [[3, 1]])
        self.assertEqual(fourth["excess_in_prediction"], [[5, 1]])
        self.assertEqual(self.audit["metadata"]["round138_uniform_rule_minimum_failure_order"], 4)
        self.assertEqual(self.audit["metadata"]["all_nonnegative_threshold_rules_minimum_failure_order"], 4)

    def test_07_general_integer_threshold_obstruction_uses_only_orders4_to6(self) -> None:
        proof = self.audit["general_threshold_obstruction"]
        self.assertEqual(proof["order4"]["forced_f0"], -2)
        self.assertEqual(proof["order4"]["round138_predicted_layer"], 5)
        self.assertEqual(proof["order5_after_order4_forcing"]["forced_age0_layers"], [4, 4])
        self.assertEqual(proof["order5_after_order4_forcing"]["forced_condition"], "f(1)>=0")
        sixth = proof["order6_after_previous_forcing"]
        self.assertEqual(sixth["forced_age0_layers"], [5, 5, 5])
        self.assertEqual(sixth["remaining_saved_residual"], [[6, 2], [7, 1]])
        self.assertEqual(sixth["newborn_age"], 2)
        self.assertEqual(sixth["newborn_layer_upper_bound"], 5)
        self.assertEqual(sixth["remaining_minimum_layer"], 6)
        self.assertTrue(sixth["age1_choice_cannot_repair_the_contradiction"])
        self.assertEqual(proof["minimum_failure_order_after_matching_orders4_and5"], 6)
        self.assertTrue(proof["general_proof_uses_no_threshold_bound"])
        self.assertTrue(proof["general_proof_uses_no_conditional_saved_target_orders"])
        self.assertFalse(self.audit["metadata"]["core_threshold_obstruction_uses_conditional_orders_7_to_9"])
        self.assertTrue(self.audit["metadata"]["orders4_and5_are_not_falsifications_of_the_whole_integer_threshold_class"])

    def test_08_bounded_replay_is_corroboration_not_general_proof(self) -> None:
        bounded = self.audit["bounded_threshold_replay"]
        rows = bounded["rows"]
        self.assertEqual([row["threshold_tuples_checked"] for row in rows], [11, 121, 1331])
        self.assertEqual([row["exact_matches_in_window"] for row in rows], [1, 7, 0])
        self.assertEqual(rows[0]["matches"][0]["thresholds"], [-2])
        self.assertEqual([match["thresholds"] for match in rows[1]["matches"]],
                         [[-2, value] for value in range(7)])
        self.assertEqual(rows[2]["matches"], [])
        self.assertTrue(bounded["bounded_enumeration_is_not_the_general_obstruction_proof"])
        self.assertTrue(self.audit["metadata"]["bounded_threshold_search_is_not_the_general_proof"])

    def test_09_residual_provenance_and_evidence_boundaries(self) -> None:
        source = self.audit["saved_target_source"]
        self.assertIn("published/cyclic n<=4", source)
        self.assertIn("reported direct-computation n=5,6", source)
        self.assertIn("conditional SL2-string completions n=7,8,9", source)
        self.assertEqual(self.audit["metadata"]["core_threshold_obstruction_orders"], [4, 6])
        self.assertFalse(self.audit["metadata"]["saved_target_provenance_independently_recomputed"])
        self.assertTrue(self.audit["order10_missing_from_saved_targets"])
        self.assertFalse(self.audit["metadata"]["order10_saved_residual_available"])
        self.assertTrue(self.audit["uniform_rule_is_not_target_compatible"])
        self.assertFalse(self.audit["original_problem_solved"])
        for result in (self.main, self.audit):
            self.assertFalse(result["metadata"]["natural_area_partner_constructed"])
            self.assertFalse(result["metadata"]["original_problem_solved"])

    def test_10_main_build_isolated_from_saved_target_and_audit(self) -> None:
        with mock.patch.object(adt, "saved_residuals",
                               side_effect=AssertionError("target residual called")), \
             mock.patch.object(adt, "build_saved_target_audit",
                               side_effect=AssertionError("audit called")), \
             mock.patch.object(adt.ans, "saved_target_coverage_and_residuals",
                               side_effect=AssertionError("target called")), \
             mock.patch.object(adt.ans.research, "load_targets",
                               side_effect=AssertionError("target read")):
            rebuilt = adt.build_analysis()
        self.assertEqual(rebuilt, self.main)
        self.assertFalse(rebuilt["summary"]["saved_target_read"])
        self.assertFalse(rebuilt["metadata"]["finite_saved_target_audit_in_main_witness"])

    def test_11_field_byte_determinism_and_project_cli(self) -> None:
        self.assertEqual(WITNESS.read_bytes(), serialized(self.main))
        self.assertEqual(AUDIT.read_bytes(), serialized(adt.build_saved_target_audit()))
        self.assertEqual(adt.verify_audit_witness()["integer_threshold_class_failure_order"], 6)
        result = subprocess.run([sys.executable, "-m",
                                 "typeb.rowmotion.area_four_overflow_diagonal_thresholds", "--verify"],
                                cwd=ROOT, env=environment(), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["formula_overflow_positions"], 18271)
        self.assertFalse(output["saved_target_read"])

    def test_12_standard_library_replay_normal_mode(self) -> None:
        result = run_replay()
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertTrue(output["field_identical"] and output["byte_identical"])
        self.assertTrue(output["audit_field_identical"] and output["audit_byte_identical"])
        self.assertEqual(output["bounded_exact_match_counts_at_orders_4_5_6"], [1, 7, 0])
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])
        self.assertFalse(output["core_uses_conditional_orders_7_to_9"])

    def test_13_optimized_refusal_and_optimized_independent_replay(self) -> None:
        refused = subprocess.run([sys.executable, "-O", "-m",
                                  "typeb.rowmotion.area_four_overflow_diagonal_thresholds", "--verify"],
                                 cwd=ROOT, env=environment(), text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode, 0)
        result = run_replay(optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["round138_uniform_rule_minimum_failure_order"], 4)
        self.assertEqual(output["integer_threshold_class_failure_order"], 6)
        self.assertFalse(output["target_file_read"])

    def test_14_tamper_overwrite_invalid_ast_json_types_and_no_solver(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bad = root / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_overflow_positions"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(adt.VerificationError):
                adt.verify_witness(bad)
            with self.assertRaises(adt.VerificationError):
                adt.write_new({}, bad)
            rejected = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("replay failed", rejected.stderr)
        invalid = [lambda: adt.anchor(-1), lambda: adt.active_ages(3),
                   lambda: adt.threshold_H(-1, 0), lambda: adt.threshold_H(0, 1.0),
                   lambda: adt.threshold_row(0, -1, 0), lambda: adt.threshold_layer(0, 2, 1, 0),
                   lambda: adt.closed_form_deviation(-1, 0), lambda: adt.forced_age0_row(3),
                   lambda: adt.predicted_layers(4, {}), lambda: adt.birth_layer(-1, 0)]
        for call in invalid:
            with self.assertRaises(ValueError):
                call()
        for path in (MODULE, VERIFIER, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8")); imported = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    imported.update(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    imported.add(node.module)
            self.assertFalse(any(name.startswith(("scipy", "z3", "ortools", "pulp"))
                                 for name in imported))
        text = VERIFIER.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", text); self.assertNotIn("import typeb", text)
        def check(value) -> None:
            if isinstance(value, dict):
                for item in value.values(): check(item)
            elif isinstance(value, list):
                for item in value: check(item)
            else:
                self.assertNotIsInstance(value, float)
        check(self.main); check(self.audit)

    def test_15_theorem_log_registration_navigation_and_quick_counts(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区对角阈值残差障碍.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第139轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in ("定理145.1", "推论145.2", "有限审计145.3", "有限计算145.4",
                       "f(0)=-2", "f(1)\\ge0", "最小失败阶恰为6", HASH, AUDIT_HASH,
                       "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        self.assertIn("第140轮", log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮", (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T171", registry); self.assertIn("id: T172", registry)
        self.assertIn("第139轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区对角阈值验证.py", test_readme)
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertEqual(digest(WITNESS), HASH); self.assertEqual(digest(AUDIT), AUDIT_HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
