#!/usr/bin/env python3
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.rowmotion import area_four_residual_origin as aro

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四残余来源障碍.json"
VERIFIER = ROOT / "测试" / "只读面积四残余来源障碍验证.py"
HASH = "29234ce18296cbc65b3246d2a7f99b1ecbc347f3af8fe44aa80592a2f586e046"
OLD109 = ROOT / "见证" / "行运动" / "面积四残余流自由度.json"
OLD109_HASH = "bb3c5e7503832fd9e68be937502362d4d2a3b77f336dc780cbfcf76d912fee5a"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_residual_origin", *args]
    return subprocess.run(command, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


class Round110Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = aro.build_analysis()

    def test_01_deterministic_witness_hash_and_isolation(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 153336)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used", "Z_n_equals_one_proved",
                    "stable_three_fan_rule_proved", "anchor_exponent_prediction_proved",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        self.assertEqual(digest(OLD109), OLD109_HASH)

    def test_02_bounded_partitions_and_three_fan_values(self) -> None:
        self.assertEqual([aro.p2(r) for r in range(-2, 8)],
                         [0, 0, 1, 1, 2, 2, 3, 3, 4, 4])
        self.assertEqual([aro.p3(r) for r in range(9)],
                         [1, 1, 2, 3, 4, 5, 7, 8, 10])
        self.assertEqual([aro.p4(r) for r in range(9)],
                         [1, 1, 2, 3, 5, 6, 9, 11, 15])
        self.assertEqual([aro.fan_value(k) for k in range(1, 9)],
                         [1, 2, 3, 4, 6, 7, 9, 10])
        with self.assertRaises(aro.VerificationError):
            aro.fan_value(0)

    def test_03_direct_boundary_fitting_and_two_exceptions(self) -> None:
        for n in range(3, 21):
            row = aro.fitting_certificate(n, direct=True)
            self.assertEqual(row["global_source_count"], aro.p4(n - 2))
            self.assertEqual(row["current_fitted_count"], row["global_source_count"])
            self.assertEqual(row["newly_fittable_count"], 1 if n in (3, 4) else 0)
            self.assertEqual(row["all_global_sources_fit_previous_order"], n >= 5)
        self.assertEqual(aro.fitting_certificate(3)["previous_order_exceptions"],
                         [{"active_lambda": [1], "strict_partition": [5, 1]}])
        self.assertEqual(aro.fitting_certificate(4)["previous_order_exceptions"],
                         [{"active_lambda": [1, 1], "strict_partition": [6, 2]}])

    def test_04_arbitrary_order_analytic_fitting_tail(self) -> None:
        for n in (8, 9, 20, 21, 50, 100, 1000):
            row = aro.analytic_fitting_certificate(n)
            self.assertTrue(row["all_sources_fit_previous_order"])
            self.assertLessEqual(row["first_part_upper_bound"], 2 * n - 3)
            self.assertGreater((n - 2) * (n - 1), 4 * n)
            formula = aro.fitting_certificate(n)
            self.assertFalse(formula["direct_enumeration_checked"])
            self.assertEqual(formula["newly_fittable_count"], 0)
        with self.assertRaises(aro.VerificationError):
            aro.analytic_fitting_certificate(7)

    def test_05_target_origin_trichotomy_and_anchor(self) -> None:
        for n in range(3, 13):
            row = aro.target_origin_certificate(n, direct=True)
            self.assertEqual(row["nonrecursive_target_count"],
                             row["cross_area_j3_count"] + 1 + row["separated_j2_count"])
            self.assertEqual(row["adjacent_j2_anchor_count"], 1)
            self.assertEqual(row["separated_j2_count"], n - 3)
            self.assertFalse(row["aggregate_coefficients_identify_origin"])
            self.assertFalse(row["anchor_prediction_is_proved"])
            self.assertTrue(row["direct_target_enumeration_checked"])
        anchor = aro.adjacent_anchor(10)
        self.assertEqual(anchor, (17, 16, 14, 13, 11, 9, 7, 5, 3, 1))
        self.assertEqual(sum(anchor), 96)
        self.assertEqual((sum(anchor) - 80) // 2, 8)
        self.assertEqual(aro.target_origin_certificate(3)["adjacent_anchor"], [3, 2])

    def test_06_conditional_fan_recursion_and_new_predictions(self) -> None:
        predictions = self.rebuilt["predictions"]
        rows = predictions["order_10_nonrecursive_near_minimum"]
        self.assertEqual([row["predicted_nonrecursive_coefficient"] for row in rows],
                         [1, 2, 3, 4, 6, 7, 9, 10])
        self.assertEqual([row["exponent"] for row in rows],
                         [80, 78, 76, 74, 72, 70, 68, 66])
        self.assertEqual(predictions["new_order_10_eighth_nonrecursive_prediction"],
                         {"exponent": 66, "coefficient": 10})
        self.assertEqual(predictions["order_10_third_residual_formula"],
                         "C_(10,3)=C_(9,4)+3")
        self.assertEqual(predictions["anchor_prediction"]["predicted_second_exponent"], 80)
        self.assertFalse(predictions["predictions_used_in_fitting_proof"])
        self.assertFalse(predictions["predictions_are_actual_target_theorems"])

    def test_07_saved_target_audit_is_explicit_and_refutes_cross_residual_origin(self) -> None:
        audit = aro.saved_target_audit(ROOT / "data" / "polynomials.json")
        self.assertTrue(audit["target_file_read"])
        self.assertEqual(audit["stable_fan_orders_checked"], [3, 9])
        self.assertEqual(audit["cross_residual_lift_refuted_as_general_origin_at_order"], 5)
        self.assertEqual([row["Z"] for row in audit["orders"] if row["n"] >= 3], [1] * 7)
        self.assertEqual(audit["new_order_10_third_residual_prediction"]["coefficient"], 20)
        self.assertEqual(audit["new_order_10_third_residual_prediction"]["exponent"], 76)
        self.assertTrue(audit["orders_7_through_9_remain_conditional"])
        self.assertFalse(self.raw["metadata"]["saved_target_compared"])

    def test_08_missing_saved_target_cannot_change_main_build(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with self.assertRaises(aro.VerificationError):
            aro.saved_target_audit(ROOT / "data" / "definitely-missing-r110.json")
        after = json.dumps(aro.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)

    def test_09_verify_and_tamper_rejection(self) -> None:
        summary = aro.verify_witness(WITNESS)
        self.assertEqual(summary["newly_fittable_sources_for_n_at_least_5"], 0)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["newly_fittable_sources_for_n_at_least_5"] = 1
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(aro.VerificationError):
                aro.verify_witness(bad)

    def test_10_overwrite_and_optimized_mode_refused(self) -> None:
        refused = run_module("--output", str(WITNESS))
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("refusing to overwrite", refused.stderr)
        optimized = run_module("--verify", str(WITNESS), optimized=True)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        self.assertEqual(digest(WITNESS), HASH)

    def test_11_independent_standard_library_replay(self) -> None:
        result = subprocess.run([sys.executable, str(VERIFIER), "--witness", str(WITNESS)],
                                cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["status"], "ok")
        self.assertEqual(output["sha256"], HASH)
        self.assertTrue(output["full_witness_reconstructed"])
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])

    def test_12_documentation_registration_and_navigation(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四残余来源障碍.md").read_text(encoding="utf-8")
        for phrase in ("定理116.1", "定理116.2", "定理116.3", "三层扇", "恰有一个",
                       "不能", "猜想", "20", "66", "10", "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第110轮-2026-12-03.md").read_text(encoding="utf-8")
        self.assertIn(HASH, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 111", registry)
        self.assertIn("id: T133", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("110", (ROOT / relative).read_text(encoding="utf-8"), relative)

    def test_13_invalid_inputs_and_evidence_boundary(self) -> None:
        for call in (lambda: aro.validate_order(0), lambda: aro.p3(-1),
                     lambda: aro.p4(-1), lambda: aro.adjacent_anchor(2),
                     lambda: aro.fan_certificate(2), lambda: aro.target_origin_certificate(2)):
            with self.assertRaises(aro.VerificationError):
                call()
        summary = self.rebuilt["summary"]
        self.assertFalse(summary["unique_new_minimum_structurally_identified"])
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["original_problem_solved"])


if __name__ == "__main__":
    unittest.main()
