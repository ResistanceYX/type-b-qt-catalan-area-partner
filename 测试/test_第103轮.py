#!/usr/bin/env python3
"""Focused regression tests for round 103."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from typeb.rowmotion import active_conjugate_transport_obstruction as act

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "活动弦共轭运输.json"
READ_ONLY = ROOT / "测试" / "只读活动弦共轭运输验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "active_conjugate_transport_obstruction.py"
EXPECTED_HASH = "0332886ce29ae849d71c701ef828e1df88c026621ee588f1bcc3aeb72ca12507"


class Round103Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = json.loads(WITNESS.read_text(encoding="utf-8"))

    def test_01_hash_and_deterministic_reconstruction(self):
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), EXPECTED_HASH)
        summary = act.verify_witness(WITNESS)
        self.assertEqual(summary["high_partitions_checked"], 212)
        self.assertEqual(summary["negative_target_k_records"], 0)
        self.assertEqual(summary["targets_fitting_staircase"], 10)
        self.assertEqual(summary["unconditional_longest_string_obstructions"], 295)
        self.assertEqual(summary["new_two_part_prediction_records"], 2470)

    def test_02_order_census_and_all_nonnegative_parameters(self):
        self.assertEqual([row["high_partitions_checked"] for row in self.raw["orders"]],
                         [2, 5, 10, 19, 33, 55, 88])
        self.assertEqual([row["negative_target_k_records"] for row in self.raw["orders"]],
                         [0, 0, 0, 0, 0, 0, 0])
        self.assertEqual([row["targets_fitting_staircase"] for row in self.raw["orders"]],
                         [2, 4, 4, 0, 0, 0, 0])
        self.assertEqual([row["necessary_bound_satisfied_records"] for row in self.raw["orders"]],
                         [2, 4, 5, 0, 0, 0, 0])
        self.assertEqual([row["bound_satisfied_but_unfit_records"] for row in self.raw["orders"]],
                         [0, 0, 1, 0, 0, 0, 0])

    def test_03_active_conjugate_and_target_identities(self):
        for row in self.raw["high_records"]:
            n = row["n"]
            lam = tuple(row["active_lambda"])
            transported = tuple(row["conjugate_lambda"])
            self.assertEqual(row["size"], 2 * row["active_lambda_size"] + row["alternating_sum"])
            self.assertEqual(row["active_k"],
                             row["alternating_sum"] - row["active_lambda_first_part"])
            self.assertEqual(act.conjugate(lam), transported)
            self.assertEqual(act.conjugate(transported), lam)
            self.assertEqual(row["conjugate_lambda_size"], row["active_lambda_size"])
            self.assertEqual(row["conjugate_first_part"], row["active_lambda_length"])
            self.assertEqual(row["required_target_k"],
                             n * n - row["size"] - row["active_lambda_length"])
            self.assertEqual(row["target_size"], n * n - row["alternating_sum"])
            self.assertEqual(row["target_alternating_sum"], n * n - row["size"])
            self.assertGreaterEqual(row["required_target_k"], 0)
            if row["target_fits_staircase"]:
                self.assertGreaterEqual(row["size"], (n - 1) ** 2)

    def test_04_arbitrary_order_nonnegative_and_universal_certificates(self):
        for n in range(2, 101):
            row = act.nonnegative_high_certificate(n)
            self.assertEqual(row["target_k_lower_bound"], (n - 1) * (n - 2))
            self.assertGreaterEqual(row["target_k_lower_bound"], 0)
        for n in range(4, 101):
            row = act.universal_high_certificate(n)
            self.assertGreater(row["threshold"], row["high_h_at_most"])
            self.assertTrue(row["every_high_conjugate_target_leaves_staircase"])
            self.assertTrue(row["every_size_preserving_active_reallocation_leaves_staircase"])
            self.assertTrue(row["source_high_alpha_values_conditional_on_C002"])

    def test_05_one_part_exact_classification(self):
        expected_low = {1: [0, 1], 2: [1, 2, 3], 3: [4, 5]}
        for n in range(1, 101):
            order = act.one_part_order_certificate(n)
            self.assertEqual(order["records_checked"], 2 * n)
            self.assertEqual(order["fitting_a_values"], expected_low.get(n, []))
            for a in {0, 2 * n - 1, (n - 1) ** 2}:
                if 0 <= a < 2 * n:
                    row = act.one_part_certificate(n, a)
                    target = n * n - a
                    self.assertEqual(row["target_partition"], [] if target == 0 else [target])
                    self.assertEqual(row["target_fits_staircase"], a >= (n - 1) ** 2)

    def test_06_unconditional_longest_string_obstructions(self):
        for a, start in [(0, 2), (1, 3), (2, 3)]:
            for n in range(start, 101):
                row = act.one_part_certificate(n, a)
                self.assertFalse(row["source_value_is_conditional_on_C002"])
                self.assertTrue(row["is_unconditional_longest_string_obstruction"])
                self.assertFalse(row["target_fits_staircase"])
                self.assertEqual(row["target_partition"], [n * n - a])
                self.assertGreater(n * n - a, 2 * n - 1)

    def test_07_sylvester_base_identities_for_new_family(self):
        for m in range(1, 41):
            source_lambda = (1,) * m
            for k in (0, 1, 4):
                theta = act.haa.odd_from_active_pair(source_lambda, k)
                self.assertEqual(act.haa.sylvester_image(theta), (m + k + 1, m))
                transported = act.conjugate(source_lambda)
                target = act.haa.sylvester_image(act.haa.odd_from_active_pair(transported, k))
                self.assertEqual(target, tuple(x for x in (m + k + 1, m, m - 1) if x))

    def test_08_new_two_part_family_predictions(self):
        fitting = []
        for n in range(2, 21):
            for m in range(1, n):
                for a in range(m + 1, 2 * n - m):
                    row = act.two_part_certificate(n, a, m)
                    self.assertEqual(row["active_lambda"], [1] * m)
                    self.assertEqual(row["active_k"], a - m - 1)
                    self.assertEqual(row["required_target_k"], n * n - a - 2 * m)
                    expected = [x for x in (n * n - a - m + 1, m, m - 1) if x]
                    self.assertEqual(row["target_partition"], expected)
                    self.assertEqual(row["target_fits_staircase"],
                                     a >= (n - 1) ** 2 - m + 1)
                    if row["target_fits_staircase"]:
                        fitting.append((n, a, m))
        self.assertEqual(fitting, [(2, 2, 1), (3, 4, 1), (3, 3, 2)])
        self.assertEqual(len(self.raw["two_part_prediction_records"]), 2470)

    def test_09_necessary_bound_not_sufficient_and_low_order_exceptions(self):
        row = act.active_conjugate_mate(3, (3, 1))
        self.assertTrue(row["staircase_necessary_bound_satisfied"])
        self.assertEqual(row["target_partition"], [6, 1])
        self.assertEqual(row["target_alternating_sum"], 5)
        self.assertFalse(row["target_fits_staircase"])
        fits = {(record["n"], tuple(record["partition"]))
                for record in self.raw["high_records"] if record["target_fits_staircase"]}
        self.assertEqual(fits, {
            (1, ()), (1, (1,)),
            (2, (1,)), (2, (2,)), (2, (3,)), (2, (2, 1)),
            (3, (4,)), (3, (5,)), (3, (4, 1)), (3, (3, 2)),
        })

    def test_10_conjugation_avoids_deficit_collision(self):
        self.assertNotEqual(act.conjugate((2,)), act.conjugate((1, 1)))
        for size in range(9):
            for lam in act.sam.research.partitions(size):
                transported = act.conjugate(lam)
                self.assertEqual(sum(transported), size)
                self.assertEqual(act.conjugate(transported), lam)

    def test_11_invalid_inputs_target_isolation_and_no_assert(self):
        with self.assertRaises(act.VerificationError):
            act.active_conjugate_mate(3, (6,))
        with self.assertRaises(act.VerificationError):
            act.active_conjugate_mate(3, (2, 2))
        with self.assertRaises(act.VerificationError):
            act.active_conjugate_mate(2, (4, 1))
        with self.assertRaises(act.VerificationError):
            act.nonnegative_high_certificate(1)
        with self.assertRaises(act.VerificationError):
            act.universal_high_certificate(3)
        with self.assertRaises(act.VerificationError):
            act.one_part_certificate(2, 4)
        with self.assertRaises(act.VerificationError):
            act.two_part_certificate(3, 3, 3)
        with self.assertRaises(act.VerificationError):
            act.two_part_certificate(3, 5, 1)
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

    def test_12_tamper_overwrite_optimized_and_independent_replay(self):
        with tempfile.TemporaryDirectory() as directory:
            changed = dict(self.raw)
            changed["summary"] = dict(self.raw["summary"])
            changed["summary"]["high_partitions_checked"] += 1
            path = Path(directory) / "changed.json"
            path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(act.VerificationError):
                act.verify_witness(path)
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
        self.assertEqual(report["unconditional_obstructions"], 295)
        self.assertEqual(report["new_two_part_prediction_records"], 2470)
        self.assertFalse(report["project_module_imported"])
        self.assertFalse(report["target_file_read"])

    def test_13_documentation_boundaries_and_round102_witness_unchanged(self):
        theorem = (ROOT / "文档" / "定理" / "活动弦共轭运输障碍.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第103轮-2026-12-03.md").read_text(encoding="utf-8")
        for text in [theorem, log]:
            self.assertIn("不排除", text)
            self.assertIn("自然 area partner", text)
            self.assertIn("C002", text)
            self.assertIn("共轭", text)
        self.assertIn("无条件", theorem)
        self.assertIn("n^2-a-m+1", theorem)
        self.assertIn("充分", theorem)
        old = ROOT / "见证" / "行运动" / "活动弦楼梯亏量.json"
        self.assertEqual(hashlib.sha256(old.read_bytes()).hexdigest(),
                         "e3740ca0e33c779adaeceb19a6e8cf711bd409c9ce5dd0103922c9f2b914965c")


if __name__ == "__main__":
    unittest.main()
