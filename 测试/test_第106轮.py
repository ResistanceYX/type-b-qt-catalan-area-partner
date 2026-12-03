#!/usr/bin/env python3
"""Focused regression tests for round 106."""

import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from typeb.rowmotion import area_three_deficit_capacity as adc

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积三亏量容量断崖.json"
READ_ONLY = ROOT / "测试" / "只读面积三亏量容量验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_three_deficit_capacity.py"
EXPECTED_HASH = "54be4748f8d919aae829162453cbfbe4dc6079717b582195482bfcf3a6051653"


class Round106Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = json.loads(WITNESS.read_text(encoding="utf-8"))

    def test_01_hash_deterministic_reconstruction_and_summary(self):
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), EXPECTED_HASH)
        self.assertEqual(WITNESS.stat().st_size, 1543293)
        summary = adc.verify_witness(WITNESS)
        self.assertEqual(summary["area_three_targets_in_low_orders"], 91)
        self.assertEqual(summary["high_alpha_three_sources_in_low_orders"], 41)
        self.assertEqual(summary["detailed_target_records"], 6175)
        self.assertEqual(summary["detailed_source_records"], 1600)
        self.assertEqual(summary["capacity_cliff_order"], 8)
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["original_problem_solved"])

    def test_02_target_recursion_closed_count_and_histogram(self):
        self.assertEqual(adc.target_count(1), 0)
        for n in range(2, 101):
            row = adc.target_certificate(n, direct=n <= 20)
            self.assertEqual(row["target_count"], n - 1 + math.comb(n, 3))
            self.assertEqual(row["nonrecursive_target_count"], 1 + math.comb(n - 1, 2))
            self.assertEqual(row["recursive_target_count"], adc.target_count(n - 1))
            expected = {"1": 1, "2": math.comb(n - 1, 2), "3": adc.target_count(n - 1)}
            self.assertEqual(row["tail_deficit_histogram"],
                             {key: value for key, value in expected.items() if value})

    def test_03_loss_patterns_recursive_tail_bijection_and_low_targets(self):
        second = adc.area_three_target_records(2)
        self.assertEqual(second, [{"partition": [1], "row_losses": [2, 1],
                                   "first_row_loss": 2, "tail_deficit": 1,
                                   "loss_class": "nonrecursive"}])
        third = adc.area_three_target_records(3)
        self.assertEqual([row["partition"] for row in third], [[5, 1], [4, 2], [3, 2, 1]])
        self.assertEqual([row["tail_deficit"] for row in third], [3, 2, 1])
        for n in range(2, 21):
            row = adc.recursive_tail_certificate(n)
            self.assertTrue(row["tail_deletion_is_bijection"])
            self.assertEqual(row["recursive_targets"], adc.target_count(n - 1))

    def test_04_bounded_partition_accumulators_and_capacity_identity(self):
        self.assertEqual([adc.p3(r) for r in range(10)], [1, 1, 2, 3, 4, 5, 7, 8, 10, 12])
        self.assertEqual([adc.F2(m) for m in range(-3, 6)], [0, 0, 0, 1, 2, 4, 6, 9, 12])
        self.assertEqual([adc.F3(m) for m in range(-1, 7)], [0, 1, 2, 4, 7, 11, 16, 23])
        for n in range(2, 101):
            self.assertEqual(adc.F2(n - 2) + adc.F2(n - 5),
                             1 + math.comb(n - 1, 2))
            self.assertEqual(adc.source_count(n),
                             sum(adc.p3(r) for r in range(n - 1)))

    def test_05_source_census_active_coordinates_and_categories(self):
        self.assertEqual([row["high_alpha_three_sources"] for row in self.raw["orders"]],
                         [0, 1, 2, 4, 7, 11, 16])
        for n in range(2, 21):
            records = adc.alpha_three_source_records(n)
            self.assertEqual(len(records), adc.source_count(n))
            for row in records:
                lam = tuple(row["active_lambda"])
                self.assertLessEqual(max(lam, default=0), 3)
                self.assertEqual(row["active_k"], 3 - max(lam, default=0))
                self.assertEqual(row["source_size"], 3 + 2 * sum(lam))
                self.assertEqual(row["second_exponent_conditional_on_C002"],
                                 n * n - row["source_size"])
                if row["source_category"] == "at_least_two_threes":
                    self.assertEqual(lam[:2], (3, 3))

    def test_06_capacity_cliff_and_residual_table_for_every_order(self):
        expected = {2: (1, 0, 1, 1, 0), 3: (2, 0, 2, 3, 1),
                    4: (4, 0, 4, 7, 3), 5: (7, 0, 7, 14, 7),
                    6: (11, 0, 11, 25, 14), 7: (16, 0, 16, 41, 25),
                    8: (22, 1, 23, 63, 40), 9: (29, 2, 31, 92, 61),
                    10: (37, 4, 41, 129, 88), 11: (46, 7, 53, 175, 122),
                    12: (56, 11, 67, 231, 164)}
        for n in range(2, 101):
            row = adc.capacity_certificate(n, direct=n <= 20)
            got = (row["nonrecursive_target_capacity"],
                   row["at_least_two_three_source_count"], row["source_count"],
                   row["target_count"], row["residual_target_count"])
            if n in expected:
                self.assertEqual(got, expected[n])
            self.assertEqual(row["nonrecursive_capacity_insufficient"], n >= 8)
            self.assertEqual(row["minimum_sources_sent_to_recursive_j3_by_any_full_fiber_injection"],
                             adc.F3(n - 8))
            self.assertFalse(row["arbitrary_injection_forces_particular_excess_source"])
            self.assertFalse(row["complete_source_fiber_injection_constructed"])

    def test_07_order_eight_unique_representative_is_not_forced_source(self):
        row = adc.order_eight_excess_certificate()
        self.assertEqual(row["active_lambda"], [3, 3])
        self.assertEqual(row["odd_partition"], [5, 5, 5])
        self.assertEqual(row["strict_source"], [5, 4, 3, 2, 1])
        self.assertEqual(row["second_exponent_conditional_on_C002"], 49)
        self.assertTrue(row["unique_at_least_two_threes_representative"])
        self.assertTrue(row["every_full_fiber_injection_requires_at_least_one_recursive_target"])
        self.assertFalse(row["forced_to_recursive_class_in_every_arbitrary_injection"])

    def test_08_conditional_residual_bound_is_sharpened(self):
        for n in range(2, 101):
            row = adc.capacity_certificate(n)
            if row["residual_target_count"]:
                self.assertEqual(row["conditional_residual_deficit_lower_bound"], n - 1)
                self.assertEqual(row["conditional_residual_second_exponent_upper_bound"],
                                 n * n - 2 * n - 1)
            else:
                self.assertIsNone(row["conditional_residual_second_exponent_upper_bound"])
            self.assertTrue(row["residual_exponents_conditional_on_C002_and_symmetry"])
            self.assertFalse(row["individual_residual_exponents_determined"])
        self.assertEqual(adc.capacity_certificate(8)["conditional_residual_second_exponent_upper_bound"], 47)

    def test_09_detailed_records_and_conditional_source_exponents(self):
        self.assertEqual([row["n"] for row in self.raw["target_detailed_orders"]],
                         list(range(2, 21)))
        self.assertEqual([row["n"] for row in self.raw["source_detailed_orders"]],
                         list(range(2, 21)))
        self.assertEqual(sum(len(row["records"]) for row in self.raw["target_detailed_orders"]), 6175)
        self.assertEqual(sum(len(row["records"]) for row in self.raw["source_detailed_orders"]), 1600)
        third = adc.alpha_three_source_records(3)
        self.assertEqual([row["source"] for row in third], [[3], [4, 1]])
        self.assertEqual([row["second_exponent_conditional_on_C002"] for row in third], [6, 4])

    def test_10_invalid_inputs_target_isolation_and_no_assert(self):
        for function, argument in [(adc.target_certificate, 1), (adc.capacity_certificate, 1),
                                   (adc.alpha_three_source_records, 1), (adc.p3, -1),
                                   (adc.bounded_partitions, -1)]:
            with self.assertRaises(Exception):
                function(argument) if function is not adc.bounded_partitions else function(argument, 3)
        with self.assertRaises(adc.VerificationError):
            adc.build_analysis(8)
        for path in [MODULE, READ_ONLY]:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("polynomials.json", text)
            self.assertNotIn("load_targets", text)
            self.assertNotIn("assert ", text)
        self.assertFalse(self.raw["metadata"]["target_file_read"])
        self.assertFalse(self.raw["metadata"]["solver_used"])

    def test_11_tamper_overwrite_optimized_and_independent_replay(self):
        with tempfile.TemporaryDirectory() as directory:
            changed = dict(self.raw)
            changed["summary"] = dict(self.raw["summary"])
            changed["summary"]["detailed_target_records"] += 1
            path = Path(directory) / "changed.json"
            path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(adc.VerificationError):
                adc.verify_witness(path)
            env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
            overwrite = subprocess.run([sys.executable, str(MODULE), "--output", str(WITNESS)],
                                       cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(overwrite.returncode, 0)
            optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify", str(WITNESS)],
                                       cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(optimized.returncode, 0)
        result = subprocess.run([sys.executable, str(READ_ONLY), str(WITNESS)], cwd=ROOT,
                                capture_output=True, text=True, check=True, timeout=300)
        report = json.loads(result.stdout)
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["sha256"], EXPECTED_HASH)
        self.assertEqual(report["detailed_target_records"], 6175)
        self.assertEqual(report["detailed_source_records"], 1600)
        self.assertFalse(report["project_module_imported"])
        self.assertFalse(report["target_file_read"])

    def test_12_documentation_boundaries_and_old_witnesses_unchanged(self):
        theorem = (ROOT / "文档" / "定理" / "面积三亏量递推与容量断崖.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第106轮-2026-12-03.md").read_text(encoding="utf-8")
        for text in [theorem, log]:
            self.assertIn("不排除", text)
            self.assertIn("自然 area partner", text)
            self.assertIn("C002", text)
            self.assertIn("八阶", text)
            self.assertIn("(3,3)", text)
        self.assertIn("N-2n-1", theorem)
        self.assertIn("不是任意单射", theorem)
        self.assertIn("(5,4,3,2,1)", theorem)
        old105 = ROOT / "见证" / "行运动" / "目标尾部亏量纤维.json"
        old104 = ROOT / "见证" / "行运动" / "活动弦楼梯次运输.json"
        self.assertEqual(hashlib.sha256(old105.read_bytes()).hexdigest(),
                         "7f0e6f38d31c190e766f8d7b912974648d2bcfc22473cb67bde1c86b3d288fbf")
        self.assertEqual(hashlib.sha256(old104.read_bytes()).hexdigest(),
                         "ba27dd1e0719d2d5395b97519ae169aeeef890ef458ad26a8c796800e9abd451")

    def test_13_witness_metadata_does_not_overclaim(self):
        metadata = self.raw["metadata"]
        self.assertTrue(metadata["area_three_classification_proved_for_arbitrary_order"])
        self.assertTrue(metadata["capacity_cliff_is_unconditional_combinatorics"])
        self.assertFalse(metadata["C002_proved_or_disproved"])
        self.assertFalse(metadata["unique_excess_representative_forced_in_every_injection"])
        self.assertFalse(metadata["complete_area_three_fiber_injection_constructed"])
        self.assertFalse(metadata["nonrecursive_bijection_constructed_for_orders_two_through_seven"])
        self.assertFalse(metadata["individual_residual_exponents_determined"])
        self.assertFalse(metadata["global_path_partner_involution_constructed"])
        self.assertFalse(metadata["original_problem_solved"])


if __name__ == "__main__":
    unittest.main()
