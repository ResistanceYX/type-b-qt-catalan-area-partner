#!/usr/bin/env python3
"""Focused regression tests for round 101."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from typeb.rowmotion import sylvester_active_mate_obstruction as sam

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "sylvester-active-mate-obstruction.json"
READ_ONLY = ROOT / "测试" / "只读Sylvester活动弦对合验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "sylvester_active_mate_obstruction.py"
EXPECTED_HASH = "206193035e6c19aed5c9e8cf15e37feb702066152ddf87e7d096f3965f921f39"


class Round101Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = json.loads(WITNESS.read_text(encoding="utf-8"))

    def test_01_hash_and_deterministic_reconstruction(self):
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), EXPECTED_HASH)
        summary = sam.verify_witness(WITNESS)
        self.assertEqual(summary["high_partitions_checked"], 212)
        self.assertEqual(summary["same_lambda_targets_fitting_staircase"], 9)
        self.assertEqual(summary["unconditional_empty_obstructions"], 99)
        self.assertEqual(summary["unconditional_depth_one_obstructions"], 98)

    def test_02_order_census_and_low_order_exceptions(self):
        self.assertEqual([row["high_partitions_checked"] for row in self.raw["orders"]],
                         [2, 5, 10, 19, 33, 55, 88])
        self.assertEqual([row["same_lambda_targets_fitting_staircase"] for row in self.raw["orders"]],
                         [2, 4, 3, 0, 0, 0, 0])
        self.assertEqual([row["bound_triggered_records"] for row in self.raw["orders"]],
                         [0, 1, 7, 19, 33, 55, 88])
        self.assertTrue(all(row["all_high_terms_obstructed"] == (row["n"] >= 4)
                            for row in self.raw["orders"]))

    def test_03_active_coordinates_and_mate_identities(self):
        for row in self.raw["high_records"]:
            mu = tuple(row["partition"])
            lam = tuple(row["active_lambda"])
            self.assertEqual(row["size"], 2 * row["active_lambda_size"] + row["alternating_sum"])
            self.assertEqual(row["active_k"], row["alternating_sum"] - (lam[0] if lam else 0))
            self.assertEqual(sam.active_pair_from_strict(mu), (lam, row["active_k"]))
            self.assertLessEqual(row["alternating_sum"], row["first_part"])
            if row["target_partition"] is not None:
                target = tuple(row["target_partition"])
                self.assertEqual(target[1:], mu[1:])
                self.assertEqual(row["target_size"], row["required_target_size"])

    def test_04_exact_second_and_third_order_fitting_exceptions(self):
        expected = {
            (2, ()): (4,),
            (2, (1,)): (3,),
            (2, (2,)): (2,),
            (2, (2, 1)): (2, 1),
            (2, (3,)): (1,),
            (3, (4,)): (5,),
            (3, (4, 1)): (5, 1),
            (3, (5,)): (4,),
        }
        for (n, mu), target in expected.items():
            row = sam.active_preserving_mate(n, mu)
            self.assertEqual(tuple(row["target_partition"]), target)
        self.assertFalse(sam.active_preserving_mate(2, ())["target_fits_staircase"])
        for mu in [(1,), (2,), (2, 1), (3,)]:
            self.assertTrue(sam.active_preserving_mate(2, mu)["target_fits_staircase"])
        for mu in [(4,), (4, 1), (5,)]:
            self.assertTrue(sam.active_preserving_mate(3, mu)["target_fits_staircase"])

    def test_05_unconditional_longest_string_obstructions(self):
        for n in range(2, 101):
            row = sam.forced_longest_string_certificate(n, 0)
            self.assertEqual(row["required_target_first_part"], n * n)
            self.assertTrue(row["is_unconditional_obstruction"])
            self.assertFalse(row["source_value_is_conditional_on_C002"])
        for n in range(3, 101):
            row = sam.forced_longest_string_certificate(n, 1)
            self.assertEqual(row["required_target_first_part"], n * n - 1)
            self.assertTrue(row["is_unconditional_obstruction"])
            self.assertFalse(row["source_value_is_conditional_on_C002"])
        self.assertFalse(sam.forced_longest_string_certificate(1, 0)["is_unconditional_obstruction"])
        self.assertFalse(sam.forced_longest_string_certificate(2, 1)["is_unconditional_obstruction"])

    def test_06_universal_high_obstruction_for_every_order_four_through_one_hundred(self):
        for n in range(4, 101):
            certificate = sam.universal_high_certificate(n)
            self.assertGreater((n - 1) ** 2, 2 * n - 1)
            self.assertTrue(certificate["every_same_lambda_high_mate_leaves_staircase"])
        for n in range(4, 8):
            for mu in sam.fitted_high_partitions(n):
                row = sam.active_preserving_mate(n, mu)
                self.assertTrue(row["bound_triggered"])
                self.assertFalse(row["target_fits_staircase"])

    def test_07_new_fixed_family_predictions(self):
        for mu in [(2, 1), (3, 1), (3, 2)]:
            for n in range(3, 31):
                row = sam.active_preserving_mate(n, mu)
                self.assertTrue(row["bound_triggered"])
                self.assertFalse(row["target_fits_staircase"])
                self.assertEqual(row["size_bound_A"], 2 if mu == (2, 1) else 3)
                self.assertEqual(row["required_target_first_part"],
                                 n * n - (2 if mu == (2, 1) else 3))

    def test_08_bound_is_not_misstated_as_sufficiency(self):
        row = sam.active_preserving_mate(3, (5,))
        self.assertFalse(row["bound_triggered"])
        self.assertTrue(row["target_fits_staircase"])
        self.assertEqual(row["target_partition"], [4])
        self.assertEqual(row["first_part_shift"], -1)

    def test_09_invalid_inputs_and_target_isolation(self):
        with self.assertRaises(sam.VerificationError):
            sam.active_preserving_mate(3, (6,))
        with self.assertRaises(sam.VerificationError):
            sam.active_preserving_mate(3, (2, 2))
        with self.assertRaises(sam.VerificationError):
            sam.active_preserving_mate(2, (4, 1))
        with self.assertRaises(sam.VerificationError):
            sam.universal_high_certificate(3)
        with self.assertRaises(sam.VerificationError):
            sam.active_pair_from_strict((2, 2))
        for path in [MODULE, READ_ONLY]:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("polynomials.json", text)
            self.assertNotIn("load_targets", text)
        metadata = self.raw["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["natural_area_partner_constructed"])
        self.assertFalse(metadata["original_problem_solved"])

    def test_10_tamper_rejection_overwrite_refusal_and_optimized_refusal(self):
        with tempfile.TemporaryDirectory() as directory:
            changed = dict(self.raw)
            changed["summary"] = dict(self.raw["summary"])
            changed["summary"]["high_partitions_checked"] += 1
            path = Path(directory) / "changed.json"
            path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(sam.VerificationError):
                sam.verify_witness(path)
            env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
            overwrite = subprocess.run(
                [sys.executable, str(MODULE), "--output", str(WITNESS)],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(overwrite.returncode, 0)
            optimized = subprocess.run(
                [sys.executable, "-O", str(MODULE), "--verify", str(WITNESS)],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(optimized.returncode, 0)

    def test_11_independent_standard_library_replay(self):
        result = subprocess.run([sys.executable, str(READ_ONLY), str(WITNESS)],
                                cwd=ROOT, capture_output=True, text=True,
                                check=True, timeout=300)
        report = json.loads(result.stdout)
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["sha256"], EXPECTED_HASH)
        self.assertEqual(report["high_partitions_checked"], 212)
        self.assertEqual(report["unconditional_obstructions"], 197)
        self.assertFalse(report["project_module_imported"])
        self.assertFalse(report["target_file_read"])

    def test_12_documentation_boundaries_and_round100_witness_unchanged(self):
        theorem = (ROOT / "文档" / "定理" / "Sylvester活动弦保型对合障碍.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第101轮-2026-12-03.md").read_text(encoding="utf-8")
        for text in [theorem, log]:
            self.assertIn("不排除", text)
            self.assertIn("自然 area partner", text)
            self.assertIn("C002", text)
        self.assertIn("四阶起全部高位项", theorem)
        self.assertIn("有限可行例外", theorem)
        old = ROOT / "见证" / "运输" / "central-dyck-cell-fold.json"
        self.assertEqual(hashlib.sha256(old.read_bytes()).hexdigest(),
                         "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c")


if __name__ == "__main__":
    unittest.main()
