#!/usr/bin/env python3
"""第140轮：任意整数双对角阈值族、零增量输运与保存残差六阶障碍。"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from typeb.rowmotion import area_four_overflow_double_thresholds as adt

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区双对角阈值族.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区双对角阈值残差有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区双对角阈值验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_double_thresholds.py"
HASH = "bd96e657d7af1c330406ba8bb3430cc827f6f170b5feec5039a135bdf9dd3197"
AUDIT_HASH = "1593b78e61f8c884d5807c1beb2e93b367da20a2906a1238abe51b868772fcdc"
OLD_WITNESSES = {
    "面积四越区对角阈值族.json": "3a5ea294dfd0f951c824f0dc9f7248eee340cbe4b0a515edf72d25cc135e287e",
    "面积四越区对角阈值残差有限审计.json": "60b0c76d0392c8690788049631c0130d78abd1cc1a43cdf644dae5d9d5e47025",
    "面积四越区自适应末端解码.json": "7750d422ac5a01453d049e52fdd92ce06c301cbb2137667b50e99e9a1edbc637",
    "面积四越区有界后缀刚性.json": "f06448e1326644c4eef92027eadef94644997cabd94732dc72ac51cbd8be2be9",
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


class Round140Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = adt.build_analysis()
        cls.audit = adt.build_saved_target_audit()

    def test_01_dual_witnesses_and_old_hashes(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 5278)
        self.assertEqual(AUDIT.stat().st_size, 23159)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(json.loads(AUDIT.read_text(encoding="utf-8")), self.audit)
        self.assertEqual(self.main["metadata"]["round"], 140)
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
        self.assertTrue(formula["round138_rule_recovered_rowwise"])
        self.assertEqual(direct["actual_overflow_paths"], 131)
        self.assertEqual(direct["layer_evaluations"], 524)
        self.assertFalse(formula["saved_target_read"])
        self.assertFalse(direct["saved_target_read"])

    def test_03_arbitrary_integer_double_threshold_formulas(self) -> None:
        checked = 0
        for age in range(7):
            r = max(2, age)
            for z in range(8):
                for threshold_f in range(-3, 6):
                    for threshold_h in range(-3, 6):
                        row = adt.double_row(age, z, threshold_f, threshold_h)
                        self.assertEqual(row["H_x"], [max(0, x - threshold_f)
                                                     for x in range(z + 1)])
                        self.assertEqual(row["H_z"], max(0, z - threshold_h))
                        self.assertEqual(row["layers"],
                                         [2 * r + 1 + min(x, threshold_f) + min(z, threshold_h)
                                          for x in range(z + 1)])
                        self.assertEqual(row["eta"], max(0, z - threshold_f) + max(0, z - threshold_h))
                        self.assertEqual(row["tau"], 2 * r + 1 + min(z, threshold_f) + min(z, threshold_h))
                        self.assertEqual(row["sum_deviation"],
                                         adt.closed_form_deviation(z, threshold_f, threshold_h))
                        self.assertEqual(row["plateau_multiplicity"],
                                         max(1, min(z + 1, z - threshold_f + 1)))
                        expected_curvature = [-1 if 1 <= threshold_f < z and x == threshold_f else 0
                                              for x in range(1, z)]
                        self.assertEqual(row["curvature"], expected_curvature)
                        if z:
                            previous = adt.double_row(age, z - 1, threshold_f, threshold_h)
                            prefix = int(1 <= z <= threshold_h)
                            self.assertEqual(row["prefix_increment"], prefix)
                            self.assertEqual(row["layers"][:-1],
                                             [value + prefix for value in previous["layers"]])
                            self.assertEqual(row["g"], int(1 <= z <= threshold_f) + prefix)
                        checked += 1
        self.assertEqual(checked, 4536)
        certificate = self.main["cohort_certificate"]
        self.assertEqual(certificate["rows_checked"], 20592)
        self.assertEqual(certificate["positions_checked"], 144144)
        self.assertEqual(certificate["birth_rows_checked"], 1584)
        self.assertEqual(certificate["prefix_T_i_edges_checked"], 123552)
        self.assertEqual(certificate["curvature_entries_checked"], 104544)
        self.assertEqual(certificate["rows_with_one_negative_curvature_checked"], 7920)

    def test_04_zero_one_two_tail_increments_and_frozen_prefixes(self) -> None:
        zero = adt.double_row(0, 2, -2, 1)
        one = adt.double_row(0, 2, -2, 2)
        kink = adt.double_row(2, 5, 2, 3)
        two = adt.double_row(2, 5, 8, 8)
        self.assertEqual(zero["layers"], [4, 4, 4])
        self.assertEqual((zero["prefix_increment"], zero["g"], zero["H_z"]), (0, 0, 1))
        self.assertEqual(one["layers"], [5, 5, 5])
        self.assertEqual((one["prefix_increment"], one["g"]), (1, 1))
        self.assertEqual(kink["layers"], [8, 9, 10, 10, 10, 10])
        self.assertEqual(kink["curvature"], [0, -1, 0, 0])
        self.assertEqual((kink["prefix_increment"], kink["g"]), (0, 0))
        self.assertEqual(kink["plateau_multiplicity"], 4)
        self.assertEqual(two["layers"], [10, 11, 12, 13, 14, 15])
        self.assertEqual((two["prefix_increment"], two["g"]), (1, 2))
        self.assertEqual(two["sum_deviation"], 0)
        certificate = self.main["cohort_certificate"]
        self.assertEqual(certificate["prefix_frozen_rows_checked"], 14256)
        self.assertEqual(certificate["zero_diagonal_tail_increment_rows_checked"], 11748)
        self.assertEqual(certificate["two_diagonal_tail_increment_rows_checked"], 2244)

    def test_05_birth_upper_bound_forced_platform_and_rowwise_recovery(self) -> None:
        for age in range(16):
            maximum = 2 * max(2, age) + 1
            for threshold_f in range(-8, 9):
                for threshold_h in range(-8, 9):
                    value = adt.birth_layer(age, threshold_f, threshold_h)
                    self.assertEqual(value, maximum + min(0, threshold_f) + min(0, threshold_h))
                    self.assertLessEqual(value, maximum)
        for n in range(4, 61):
            for threshold_h in range(1, 9):
                self.assertEqual(adt.negative_two_age0_row(n, threshold_h),
                                 [3 + min(n - 4, threshold_h)] * (n - 3))
        self.assertEqual(adt.newborn_age(4), 0)
        self.assertEqual(adt.newborn_age(5), 1)
        self.assertEqual(adt.newborn_age(6), 2)
        self.assertIsNone(adt.newborn_age(7))
        for age in range(12):
            for z in range(14):
                self.assertEqual(adt.one_sided_row(age, z, age - 2),
                                 adt.double_row(age, z, age - 2, z + 1))
                self.assertEqual(adt.uniform_row(age, z), adt.double_row(age, z, age, z + 1))
        certificate = self.main["cohort_certificate"]
        self.assertEqual(certificate["round139_rows_identified"], 1056)
        self.assertEqual(certificate["round138_uniform_rows_identified"], 72)
        self.assertEqual(certificate["forced_negative_two_age0_rows_checked"], 104)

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

    def test_07_general_double_threshold_obstruction_uses_only_orders4_to6(self) -> None:
        proof = self.audit["general_double_threshold_obstruction"]
        self.assertEqual(proof["order4"]["sign_classes"],
                         ["f0=-2,h0>=0", "f0=h0=-1", "f0>=0,h0=-2"])
        self.assertEqual(proof["order4"]["round138_predicted_layer"], 5)
        fifth = proof["order5_after_order4_forcing"]
        self.assertEqual(fifth["age0_case_rows"], {
            "f0=-2,h0=0": [3, 3], "f0=-2,h0=1": [4, 4],
            "f0=h0=-1": [3, 3], "f0=0,h0=-2": [3, 3],
            "f0=1,h0=-2": [3, 4]})
        self.assertEqual(fifth["only_surviving_sign_class"], "f0=-2 and h0>=1")
        self.assertEqual(fifth["forced_age0_layers"], [4, 4])
        self.assertEqual(fifth["forced_condition"], "f(1)>=0 and h(1)>=0")
        sixth = proof["order6_after_previous_forcing"]
        self.assertEqual(sixth["age0_if_h0_equals_1"], [4, 4, 4])
        self.assertEqual(sixth["forced_age0_layers_if_h0_at_least_2"], [5, 5, 5])
        self.assertEqual(sixth["remaining_saved_residual"], [[6, 2], [7, 1]])
        self.assertEqual(sixth["newborn_age"], 2)
        self.assertEqual(sixth["newborn_layer_upper_bound"], 5)
        self.assertEqual(sixth["remaining_minimum_layer"], 6)
        self.assertTrue(sixth["age1_choice_cannot_repair_the_contradiction"])
        self.assertEqual(proof["minimum_failure_order_after_matching_orders4_and5"], 6)
        self.assertTrue(proof["general_proof_uses_no_threshold_bound"])
        self.assertTrue(proof["general_proof_uses_no_conditional_saved_target_orders"])
        self.assertFalse(self.audit["metadata"]["core_threshold_obstruction_uses_conditional_orders_7_to_9"])
        self.assertTrue(self.audit["metadata"]["orders4_and5_are_not_falsifications_of_the_whole_double_threshold_class"])

    def test_08_bounded_stable_extensions_are_corroboration_not_general_proof(self) -> None:
        bounded = self.audit["bounded_threshold_replay"]
        rows = bounded["rows"]
        self.assertEqual([row["stable_tables_extended"] for row in rows], [0, 15, 294])
        self.assertEqual([row["candidate_tables_checked"] for row in rows], [121, 1815, 35574])
        self.assertEqual([row["exact_matches_in_window"] for row in rows], [15, 294, 0])
        self.assertTrue(all(row["threshold_pairs_per_age"] == 121 for row in rows))
        fifth_matches = rows[1]["matches"]
        self.assertTrue(all(match["thresholds"][0][0] == -2 and match["thresholds"][0][1] >= 1
                            for match in fifth_matches))
        self.assertTrue(all(match["thresholds"][1][0] >= 0 and match["thresholds"][1][1] >= 0
                            for match in fifth_matches))
        self.assertEqual(len({tuple(match["thresholds"][0]) for match in fifth_matches}), 6)
        self.assertEqual(len({tuple(match["thresholds"][1]) for match in fifth_matches}), 49)
        self.assertEqual(rows[2]["matches"], [])
        self.assertTrue(bounded["tables_are_extended_stably_from_orders4_through6"])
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
        self.assertTrue(self.audit["double_threshold_class_is_not_a_natural_area_partner"])
        self.assertFalse(self.audit["original_problem_solved"])
        for result in (self.main, self.audit):
            self.assertFalse(result["metadata"]["natural_area_partner_constructed"])
            self.assertFalse(result["metadata"]["actual_individual_target_exponents_identified"])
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
        self.assertEqual(adt.verify_audit_witness()["integer_double_threshold_class_failure_order"], 6)
        result = subprocess.run([sys.executable, "-m",
                                 "typeb.rowmotion.area_four_overflow_double_thresholds", "--verify"],
                                cwd=ROOT, env=environment(), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["formula_overflow_positions"], 18271)
        self.assertEqual(output["prefix_frozen_rows_checked"], 14256)
        self.assertFalse(output["saved_target_read"])

    def test_12_standard_library_replay_normal_mode(self) -> None:
        result = run_replay()
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertTrue(output["field_identical"] and output["byte_identical"])
        self.assertTrue(output["audit_field_identical"] and output["audit_byte_identical"])
        self.assertEqual(output["bounded_exact_match_counts_at_orders_4_5_6"], [15, 294, 0])
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])
        self.assertFalse(output["core_uses_conditional_orders_7_to_9"])

    def test_13_optimized_refusal_and_optimized_independent_replay(self) -> None:
        refused = subprocess.run([sys.executable, "-O", "-m",
                                  "typeb.rowmotion.area_four_overflow_double_thresholds", "--verify"],
                                 cwd=ROOT, env=environment(), text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("optimized mode is refused", refused.stderr)
        result = run_replay(optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["round138_uniform_rule_minimum_failure_order"], 4)
        self.assertEqual(output["integer_double_threshold_class_failure_order"], 6)
        self.assertEqual(output["prefix_frozen_rows_checked"], 14256)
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
                   lambda: adt.double_H(-1, 0, 0, 0), lambda: adt.double_H(0, -1, 0, 0),
                   lambda: adt.double_H(0, 0, 1.0, 0), lambda: adt.double_row(0, -1, 0, 0),
                   lambda: adt.double_layer(0, 2, 1, 0, 0),
                   lambda: adt.closed_form_deviation(-1, 0, 0),
                   lambda: adt.negative_two_age0_row(3, 1),
                   lambda: adt.negative_two_age0_row(4, 0),
                   lambda: adt.predicted_layers(4, {}), lambda: adt.birth_layer(-1, 0, 0)]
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
        theorem = (ROOT / "文档" / "定理" / "面积四越区双对角阈值残差障碍.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第140轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in ("定理146.1", "推论146.2", "有限审计146.3", "有限计算146.4",
                       "f(0)=-2", "h(0)\\ge1", "最小失败阶恰为6", "[15,294,0]",
                       HASH, AUDIT_HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        self.assertIn("第141轮", log)
        self.assertIn("KeyError: 2", log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮", (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T173", registry); self.assertIn("id: T174", registry)
        self.assertIn("第140轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区双对角阈值验证.py", test_readme)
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
