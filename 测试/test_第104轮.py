#!/usr/bin/env python3
"""Focused regression tests for round 104."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from typeb.rowmotion import active_staircase_degree_obstruction as asd

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "活动弦楼梯次运输.json"
READ_ONLY = ROOT / "测试" / "只读活动弦楼梯次运输验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "active_staircase_degree_obstruction.py"
EXPECTED_HASH = "ba27dd1e0719d2d5395b97519ae169aeeef890ef458ad26a8c796800e9abd451"


class Round104Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = json.loads(WITNESS.read_text(encoding="utf-8"))

    def test_01_hash_deterministic_reconstruction_and_summary(self):
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), EXPECTED_HASH)
        self.assertEqual(WITNESS.stat().st_size, 1310301)
        summary = asd.verify_witness(WITNESS)
        self.assertEqual(summary["high_partitions_checked"], 212)
        self.assertEqual(summary["source_degree_assignments_checked"], 1229)
        self.assertEqual(summary["negative_target_k_records"], 177)
        self.assertEqual(summary["feasible_source_degree_pairs"], 61)
        self.assertEqual(summary["new_two_part_prediction_records"], 2470)
        self.assertEqual(summary["new_two_part_feasible_source_degree_pairs"], 209)

    def test_02_order_census_and_low_order_exceptions(self):
        self.assertEqual([x["high_partitions_checked"] for x in self.raw["orders"]],
                         [2, 5, 10, 19, 33, 55, 88])
        self.assertEqual([x["source_degree_assignments_checked"] for x in self.raw["orders"]],
                         [2, 10, 30, 76, 165, 330, 616])
        self.assertEqual([x["feasible_source_degree_pairs"] for x in self.raw["orders"]],
                         [2, 7, 10, 9, 10, 11, 12])
        self.assertEqual([asd.closed_band_degrees(2, a) for a in range(4)],
                         [[1], [0, 1], [0], [0]])
        self.assertEqual([asd.closed_band_degrees(3, a) for a in range(6)],
                         [[2], [2], [], [1], [0, 1], [0, 1]])

    def test_03_every_high_assignment_and_variable_size_identity(self):
        count = 0
        for record in self.raw["high_records"]:
            n = record["n"]
            r = record["active_lambda_size"]
            self.assertEqual(record["size"], 2 * r + record["alternating_sum"])
            for row in record["assignments"]:
                count += 1
                d = row["degree"]
                delta = row["size_potential_delta"]
                self.assertEqual(delta, d * (d + 1) // 2 - r)
                self.assertEqual(row["required_target_k"],
                                 n * n - record["size"] - 2 * delta - d)
                self.assertEqual(row["target_alternating_sum"],
                                 n * n - record["size"] - 2 * delta)
                self.assertEqual(row["target_fits_staircase"],
                                 row["closed_fitting_window"])
                if row["target_k_is_nonnegative"]:
                    self.assertTrue(row["sylvester_algorithm_cross_checked"])
                    self.assertEqual(row["target_size"], n * n - record["alternating_sum"])
                else:
                    self.assertIsNone(row["target_partition"])
                    self.assertFalse(row["target_fits_staircase"])
        self.assertEqual(count, 1229)

    def test_04_arbitrary_order_fitting_window(self):
        for n in range(1, 101):
            for alpha in range(2 * n):
                direct = [d for d in range(n)
                          if ((n - 1) ** 2 - d * d <= alpha <= n * n - d * (d + 2))]
                self.assertEqual(asd.feasible_degrees(n, alpha), direct)
                self.assertEqual(asd.closed_band_degrees(n, alpha), direct)
            row = asd.band_certificate(n)
            self.assertEqual(row["feasible_source_degree_pairs"],
                             {1: 2, 2: 7, 3: 10}.get(n, n + 5))

    def test_05_three_bands_for_every_order_at_least_four(self):
        for n in range(4, 101):
            for alpha in range(2 * n):
                expected = ([n - 1] if alpha <= 1 else
                            [] if alpha <= 2 * n - 4 else [n - 2])
                self.assertEqual(asd.closed_band_degrees(n, alpha), expected)
            self.assertGreater(4 * n - 8, 2 * n - 1)
            self.assertEqual(n * n - (n - 1) * (n + 1), 1)
            self.assertEqual((n - 1) ** 2 - (n - 2) ** 2, 2 * n - 3)
            self.assertEqual(n * n - (n - 2) * n, 2 * n)

    def test_06_sylvester_staircase_identity_not_part_doubling(self):
        for d in range(0, 11):
            lam = tuple(range(d, 0, -1))
            for k in range(5):
                theta = asd.haa.odd_from_active_pair(lam, k)
                target = asd.haa.sylvester_image(theta)
                expected = tuple(x for x in [2 * d + k, *range(2 * d - 1, 0, -2)] if x)
                self.assertEqual(target, expected)
                self.assertEqual(sum(target), d * (d + 2) + k)
                self.assertEqual(asd.haa.alternating_sum(target), d + k)
        self.assertEqual(asd.haa.odd_from_active_pair((1, 1, 1), 0), (7,))
        self.assertNotEqual(asd.haa.odd_from_active_pair((1, 1, 1), 0), (3, 3, 3))

    def test_07_unconditional_depth_two_obstruction(self):
        for n in range(3, 101):
            row = asd.depth_two_certificate(n)
            self.assertFalse(row["conditional_on_C002"])
            self.assertEqual(row["feasible_degrees"], [])
            self.assertTrue(row["source_value_from_unique_longest_string"])
        row = asd.staircase_degree_transport(2, 2, 0, algorithm_check=True)
        self.assertTrue(row["target_fits_staircase"])
        self.assertEqual(row["target_partition"], [2])

    def test_08_conditional_alpha_one_n_fold_collision(self):
        for n in range(3, 101):
            row = asd.alpha_one_collision_certificate(n)
            self.assertEqual(row["source_count"], n)
            self.assertEqual(row["collision_multiplicity"], n)
            self.assertEqual(row["unique_feasible_degree"], n - 1)
            expected = [2 * n - 2, *range(2 * n - 3, 0, -2)]
            self.assertEqual(row["common_target_partition"], expected)
            self.assertTrue(row["injectivity_obstruction_conditional_on_C002"])
        self.assertEqual(self.raw["summary"]["conditional_alpha_one_collision_orders"], 98)

    def test_09_two_part_complete_predictions(self):
        self.assertEqual(len(self.raw["two_part_prediction_records"]), 2470)
        counts = []
        for n in range(2, 21):
            rows = [x for x in self.raw["two_part_prediction_records"] if x["n"] == n]
            fits = [x for x in rows if x["feasible_targets"]]
            counts.append(sum(len(x["feasible_targets"]) for x in rows))
            if n >= 4:
                self.assertEqual(len(fits), n)
                for row in rows:
                    a, b = row["a"], row["b"]
                    if a == b + 1:
                        self.assertEqual(row["feasible_degrees"], [n - 1])
                        self.assertEqual(row["feasible_targets"][0]["target_partition"],
                                         [2 * n - 2, *range(2 * n - 3, 0, -2)])
                    elif (a, b) == (2 * n - 2, 1):
                        self.assertEqual(row["feasible_degrees"], [n - 2])
                        self.assertEqual(row["feasible_targets"][0]["target_partition"],
                                         [2 * n - 1, *range(2 * n - 5, 0, -2)])
                        self.assertEqual(row["feasible_targets"][0]["required_target_k"], 3)
                    else:
                        self.assertEqual(row["feasible_degrees"], [])
        self.assertEqual(counts, [2, 3, *range(4, 21)])
        self.assertEqual(sum(counts), 209)

    def test_10_two_part_arbitrary_order_closed_certificates(self):
        for n in range(4, 101):
            row = asd.two_part_order_certificate(n)
            self.assertEqual(row["consecutive_source_count"], n - 1)
            self.assertEqual(row["feasible_two_part_source_degree_pairs"], n)
            self.assertEqual(row["exceptional_source"], [2 * n - 2, 1])
            self.assertEqual(row["exceptional_target"],
                             [2 * n - 1, *range(2 * n - 5, 0, -2)])
            self.assertEqual(row["exceptional_target_k"], 3)

    def test_11_invalid_inputs_target_isolation_and_no_assert(self):
        for args in [(0, 0, 0), (3, 6, 0), (3, 0, 3), (3, 0, -1)]:
            with self.assertRaises(asd.VerificationError):
                asd.staircase_degree_transport(*args)
        with self.assertRaises(asd.VerificationError):
            asd.depth_two_certificate(2)
        with self.assertRaises(asd.VerificationError):
            asd.alpha_one_collision_certificate(2)
        with self.assertRaises(asd.VerificationError):
            asd.two_part_certificate(3, 3, 3)
        with self.assertRaises(asd.VerificationError):
            asd.two_part_certificate(3, 5, 1)
        for path in [MODULE, READ_ONLY]:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("polynomials.json", text)
            self.assertNotIn("load_targets", text)
        self.assertNotIn("assert ", MODULE.read_text(encoding="utf-8"))
        metadata = self.raw["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["non_staircase_output_shapes_excluded"])
        self.assertFalse(metadata["natural_area_partner_constructed"])
        self.assertFalse(metadata["original_problem_solved"])

    def test_12_tamper_overwrite_optimized_and_independent_replay(self):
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
        self.assertEqual(report["source_degree_assignments_checked"], 1229)
        self.assertEqual(report["new_two_part_prediction_records"], 2470)
        self.assertFalse(report["project_module_imported"])
        self.assertFalse(report["target_file_read"])

    def test_13_documentation_boundaries_and_old_witnesses_unchanged(self):
        theorem = (ROOT / "文档" / "定理" / "活动弦楼梯次运输障碍.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第104轮-2026-12-03.md").read_text(encoding="utf-8")
        for text in [theorem, log]:
            self.assertIn("不排除", text)
            self.assertIn("自然 area partner", text)
            self.assertIn("C002", text)
            self.assertIn("楼梯次", text)
        self.assertIn("无条件", theorem)
        self.assertIn("n+5", theorem)
        self.assertIn("充分", theorem)
        self.assertIn("2n-2,1", theorem)
        old103 = ROOT / "见证" / "行运动" / "活动弦共轭运输.json"
        old102 = ROOT / "见证" / "行运动" / "活动弦楼梯亏量.json"
        self.assertEqual(hashlib.sha256(old103.read_bytes()).hexdigest(),
                         "0332886ce29ae849d71c701ef828e1df88c026621ee588f1bcc3aeb72ca12507")
        self.assertEqual(hashlib.sha256(old102.read_bytes()).hexdigest(),
                         "e3740ca0e33c779adaeceb19a6e8cf711bd409c9ce5dd0103922c9f2b914965c")


if __name__ == "__main__":
    unittest.main()
