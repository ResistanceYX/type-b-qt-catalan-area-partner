#!/usr/bin/env python3
"""Focused regression tests for round 102."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from typeb.rowmotion import active_staircase_deficit_obstruction as asd

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "活动弦楼梯亏量.json"
READ_ONLY = ROOT / "测试" / "只读活动弦楼梯亏量验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "active_staircase_deficit_obstruction.py"
EXPECTED_HASH = "e3740ca0e33c779adaeceb19a6e8cf711bd409c9ce5dd0103922c9f2b914965c"


class Round102Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = json.loads(WITNESS.read_text(encoding="utf-8"))

    def test_01_hash_and_deterministic_reconstruction(self):
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), EXPECTED_HASH)
        summary = asd.verify_witness(WITNESS)
        self.assertEqual(summary["high_partitions_checked"], 212)
        self.assertEqual(summary["negative_target_k_records"], 66)
        self.assertEqual(summary["targets_fitting_staircase"], 51)
        self.assertEqual(summary["unconditional_depth_two_obstructions"], 99)
        self.assertEqual(summary["new_two_part_prediction_records"], 79)

    def test_02_order_census_and_unfit_nonnegative_targets(self):
        self.assertEqual([row["high_partitions_checked"] for row in self.raw["orders"]],
                         [2, 5, 10, 19, 33, 55, 88])
        self.assertEqual([row["negative_target_k_records"] for row in self.raw["orders"]],
                         [0, 2, 4, 7, 11, 17, 25])
        self.assertEqual([row["nonnegative_target_k_records"] for row in self.raw["orders"]],
                         [2, 3, 6, 12, 22, 38, 63])
        self.assertEqual([row["targets_fitting_staircase"] for row in self.raw["orders"]],
                         [2, 3, 4, 5, 9, 11, 17])
        self.assertEqual([row["nonnegative_k_but_unfit_targets"] for row in self.raw["orders"]],
                         [0, 0, 2, 7, 13, 27, 46])

    def test_03_active_identities_and_high_lambda_fit(self):
        for row in self.raw["high_records"]:
            mu = tuple(row["partition"])
            lam = tuple(row["active_lambda"])
            transported = tuple(row["transported_lambda"])
            self.assertEqual(row["size"], 2 * row["active_lambda_size"] + row["alternating_sum"])
            self.assertEqual(row["active_k"], row["alternating_sum"] - (lam[0] if lam else 0))
            self.assertLess(row["active_lambda_size"], row["n"])
            self.assertTrue(asd.fits_ordinary_staircase(row["n"], lam))
            self.assertEqual(asd.rotated_deficit_rearrangement(row["n"], lam), transported)
            self.assertEqual(row["active_lambda_size"] + row["transported_lambda_size"],
                             row["n"] * (row["n"] - 1) // 2)
            self.assertEqual(row["required_target_k"],
                             row["n"] + 2 * row["active_lambda_size"]
                             - row["alternating_sum"] - row["transported_lambda_first_part"])
            if row["target_partition"] is not None:
                self.assertEqual(row["target_size"], row["required_target_size"])

    def test_04_arbitrary_order_deficit_collision(self):
        for n in range(3, 101):
            row = asd.deficit_collision_certificate(n)
            self.assertEqual(row["common_transported_lambda"],
                             list(asd.rotated_deficit_rearrangement(n, (2,))))
            self.assertFalse(row["transport_is_injective"])
            self.assertFalse(row["transport_is_involution"])
            self.assertEqual(row["common_size"], n * (n - 1) // 2 - 2)

    def test_05_two_endpoint_targets_for_orders_through_one_hundred(self):
        for n in range(1, 101):
            empty = asd.one_part_certificate(n, 0)
            one = asd.one_part_certificate(n, 1)
            self.assertEqual(empty["required_target_k"], 1)
            self.assertEqual(empty["target_partition"], list(asd.gsp.staircase(n)))
            self.assertTrue(empty["target_fits_staircase"])
            expected = [] if n == 1 else [2 * n - 2] + list(asd.gsp.staircase(n)[1:])
            self.assertEqual(one["required_target_k"], 0)
            self.assertEqual(one["target_partition"], expected)
            self.assertTrue(one["target_fits_staircase"])
            self.assertFalse(empty["is_obstruction"])
            self.assertFalse(one["is_obstruction"])

    def test_06_unconditional_depth_two_obstruction(self):
        for n in range(2, 101):
            row = asd.one_part_certificate(n, 2)
            self.assertEqual(row["required_target_k"], -1)
            self.assertIsNone(row["target_partition"])
            self.assertFalse(row["source_value_is_conditional_on_C002"])
            self.assertTrue(row["is_unconditional_longest_string_obstruction"])
            self.assertEqual(row["required_target_size"], n * n - 2)

    def test_07_conditional_one_part_family(self):
        for n in range(2, 101):
            row = asd.one_part_conditional_order_certificate(n)
            self.assertEqual(row["records_checked"], 2 * n - 3)
            self.assertEqual(row["first_required_target_k"], -2)
            self.assertEqual(row["last_required_target_k"], 2 - 2 * n)
            for a in (3, 2 * n - 1):
                certificate = asd.one_part_certificate(n, a)
                self.assertEqual(certificate["required_target_k"], 1 - a)
                self.assertTrue(certificate["source_value_is_conditional_on_C002"])

    def test_08_new_two_part_family_predictions(self):
        for a in range(2, 9):
            for n in range((a + 3) // 2, 31):
                row = asd.two_part_certificate(n, a)
                self.assertEqual(row["active_lambda"], [1])
                self.assertEqual(row["active_k"], a - 2)
                self.assertEqual(row["required_target_k"], 5 - a)
                self.assertEqual(row["is_conditional_obstruction"], a >= 6)
        self.assertEqual(len(self.raw["new_two_part_prediction_records"]), 79)

    def test_09_nonnegative_k_is_not_sufficiency_and_transport_not_injective(self):
        row = asd.active_deficit_mate(3, (2, 1))
        self.assertEqual(row["required_target_k"], 3)
        self.assertEqual(row["target_partition"], [6, 2])
        self.assertFalse(row["target_fits_staircase"])
        self.assertEqual(asd.rotated_deficit_rearrangement(3, (2,)), (1,))
        self.assertEqual(asd.rotated_deficit_rearrangement(3, (1, 1)), (1,))
        for record in self.raw["high_records"]:
            self.assertFalse(record["transport_is_injective_on_active_lambdas"])

    def test_10_invalid_inputs_target_isolation_and_no_assert(self):
        with self.assertRaises(asd.VerificationError):
            asd.active_deficit_mate(3, (6,))
        with self.assertRaises(asd.VerificationError):
            asd.active_deficit_mate(3, (2, 2))
        with self.assertRaises(asd.VerificationError):
            asd.active_deficit_mate(2, (4, 1))
        with self.assertRaises(asd.VerificationError):
            asd.rotated_deficit_rearrangement(2, (2, 1))
        with self.assertRaises(asd.VerificationError):
            asd.deficit_collision_certificate(2)
        with self.assertRaises(asd.VerificationError):
            asd.one_part_certificate(2, 4)
        with self.assertRaises(asd.VerificationError):
            asd.two_part_certificate(2, 3)
        for path in [MODULE, READ_ONLY]:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("polynomials.json", text)
            self.assertNotIn("load_targets", text)
        self.assertNotIn("assert ", MODULE.read_text(encoding="utf-8"))
        metadata = self.raw["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["natural_area_partner_constructed"])
        self.assertFalse(metadata["original_problem_solved"])

    def test_11_tamper_overwrite_optimized_and_independent_replay(self):
        with tempfile.TemporaryDirectory() as directory:
            changed = dict(self.raw)
            changed["summary"] = dict(self.raw["summary"])
            changed["summary"]["high_partitions_checked"] += 1
            path = Path(directory) / "changed.json"
            path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(asd.VerificationError):
                asd.verify_witness(path)
            env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
            overwrite = subprocess.run(
                [sys.executable, str(MODULE), "--output", str(WITNESS)],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(overwrite.returncode, 0)
            optimized = subprocess.run(
                [sys.executable, "-O", str(MODULE), "--verify", str(WITNESS)],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(optimized.returncode, 0)
        result = subprocess.run([sys.executable, str(READ_ONLY), str(WITNESS)],
                                cwd=ROOT, capture_output=True, text=True,
                                check=True, timeout=300)
        report = json.loads(result.stdout)
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["sha256"], EXPECTED_HASH)
        self.assertEqual(report["high_partitions_checked"], 212)
        self.assertEqual(report["unconditional_obstructions"], 99)
        self.assertFalse(report["project_module_imported"])
        self.assertFalse(report["target_file_read"])

    def test_12_documentation_boundaries_and_round101_witness_unchanged(self):
        theorem = (ROOT / "文档" / "定理" / "活动弦楼梯亏量障碍.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第102轮-2026-12-03.md").read_text(encoding="utf-8")
        for text in [theorem, log]:
            self.assertIn("不排除", text)
            self.assertIn("自然 area partner", text)
            self.assertIn("C002", text)
            self.assertIn("非单射", text)
        self.assertIn("无条件", theorem)
        self.assertIn("5-a", theorem)
        self.assertIn("有限", theorem)
        old = ROOT / "见证" / "行运动" / "sylvester-active-mate-obstruction.json"
        self.assertEqual(hashlib.sha256(old.read_bytes()).hexdigest(),
                         "206193035e6c19aed5c9e8cf15e37feb702066152ddf87e7d096f3965f921f39")


if __name__ == "__main__":
    unittest.main()
