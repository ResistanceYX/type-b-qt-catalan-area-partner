#!/usr/bin/env python3
"""Focused regression tests for round 105."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from typeb.rowmotion import target_tail_deficit_fibers as tdf

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "目标尾部亏量纤维.json"
READ_ONLY = ROOT / "测试" / "只读目标尾部亏量纤维验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "target_tail_deficit_fibers.py"
EXPECTED_HASH = "7f0e6f38d31c190e766f8d7b912974648d2bcfc22473cb67bde1c86b3d288fbf"


class Round105Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = json.loads(WITNESS.read_text(encoding="utf-8"))

    def test_01_hash_deterministic_reconstruction_and_summary(self):
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), EXPECTED_HASH)
        self.assertEqual(WITNESS.stat().st_size, 245534)
        summary = tdf.verify_witness(WITNESS)
        self.assertEqual(summary["shallow_targets_checked"], 91)
        self.assertEqual(summary["depth_one_source_records"], 210)
        self.assertEqual(summary["depth_two_detailed_source_records"], 715)
        self.assertEqual(summary["depth_two_formula_orders"], 99)
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["original_problem_solved"])

    def test_02_shallow_counts_and_order_one_empty_target(self):
        self.assertEqual([row["shallow_target_counts"] for row in self.raw["orders"]],
                         [[1, 1, 0], [1, 2, 1], [1, 3, 3], [1, 4, 6],
                          [1, 5, 10], [1, 6, 15], [1, 7, 21]])
        one = tdf.shallow_classification_certificate(1)
        self.assertEqual(one["alpha_rows"][1]["targets"], [[]])
        record = tdf.tail_deficit_record(1, ())
        self.assertEqual((record["alpha"], record["tail_deficit"],
                          record["first_part_formula"]), (1, 0, 0))
        for n in range(1, 8):
            for alpha in range(3):
                if n == 1 and alpha == 2:
                    continue
                self.assertEqual(tdf.near_staircase_targets(n, alpha),
                                 sorted(tdf.closed_shallow_targets(n, alpha), reverse=True))

    def test_03_tail_deficit_formula_histograms_and_strict_interface(self):
        for n in range(1, 11):
            certificate = tdf.shallow_classification_certificate(n)
            for row in certificate["alpha_rows"]:
                for target in row["targets"]:
                    partition = tuple(target)
                    record = tdf.tail_deficit_record(n, partition)
                    alpha = n * n - sum(partition)
                    j = record["tail_deficit"]
                    first = partition[0] if partition else 0
                    self.assertEqual(first, 2 * n - 1 - alpha + j)
                    self.assertLessEqual(j, alpha)
                    self.assertTrue(record["strict_first_tail_interface"])
            if n >= 2:
                self.assertEqual(certificate["alpha_rows"][2]["deficit_histogram"],
                                 {"1": n - 1, "2": (n - 1) * (n - 2) // 2}
                                 if n >= 3 else {"1": 1})

    def test_04_depth_one_complete_bijection(self):
        for n in range(1, 21):
            row = tdf.depth_one_certificate(n)
            self.assertEqual(row["source_count"], n)
            self.assertEqual(row["target_count"], n)
            self.assertTrue(row["is_explicit_fiber_bijection"])
            self.assertFalse(row["is_global_involution"])
            self.assertEqual(len({tuple(x["target"]) for x in row["records"]}), n)
            for record in row["records"]:
                source = tuple(record["source"])
                expected_row = 1 if source == (1,) else source[1] + 1
                self.assertEqual(record["deleted_row"], expected_row)
                self.assertEqual(record["second_exponent_conditional_on_C002"],
                                 n * n - sum(source))

    def test_05_depth_one_arbitrary_order_row_arithmetic(self):
        for n in range(1, 101):
            sources = tdf.alpha_one_sources(n)
            self.assertEqual(sources, [(1,)] + [(b + 1, b) for b in range(1, n)])
            rows = [tdf.alpha_one_row(source) for source in sources]
            self.assertEqual(rows, list(range(1, n + 1)))
            self.assertEqual([n * n - sum(source) for source in sources],
                             [n * n - 1 - 2 * b for b in range(n)])

    def test_06_depth_two_injection_and_capacity_for_every_order(self):
        for n in range(2, 101):
            row = tdf.depth_two_certificate(n)
            self.assertEqual(row["source_count"], n * n // 4)
            self.assertEqual(row["target_capacity"], n * (n - 1) // 2)
            self.assertEqual(row["residual_count"], (n - 1) ** 2 // 4)
            self.assertTrue(row["is_explicit_fiber_injection"])
            self.assertFalse(row["is_fiber_bijection"])
            self.assertTrue(row["all_first_row_pairs_are_in_image"])
            if n >= 3:
                self.assertEqual(row["universal_residual_pair_for_n_at_least_3"], [2, n])
            self.assertTrue(row["residual_exponents_not_determined"])

    def test_07_depth_two_family_row_pair_formulas(self):
        self.assertEqual(tdf.depth_two_row_pair("singleton", 1, []), (1, 2))
        for k in range(2, 30):
            self.assertEqual(tdf.depth_two_row_pair("two_part", k, [k - 1]), (1, k + 1))
            if k >= 3:
                self.assertEqual(tdf.depth_two_row_pair("three_part", k, [k - 1]), (2, k))
            for b in range(1, (k - 3) // 2 + 1):
                a = k - 1 - b
                pair = tdf.depth_two_row_pair("four_part", k, [a, b])
                self.assertEqual(pair, (b + 2, a + 2))
                self.assertGreaterEqual(pair[1], pair[0] + 2)
                self.assertLessEqual(sum(pair), k + 3)

    def test_08_detailed_depth_two_predictions_and_low_orders(self):
        self.assertEqual([row["n"] for row in self.raw["depth_two_detailed_orders"]],
                         list(range(2, 21)))
        self.assertEqual(sum(len(row["records"]) for row in self.raw["depth_two_detailed_orders"]), 715)
        second = tdf.depth_two_records(2)
        self.assertEqual(second, [{"family": "singleton", "parameters": [], "k": 1,
                                   "source": [2], "source_size": 2, "row_pair": [1, 2],
                                   "target": [2], "tail_deficit": 1,
                                   "second_exponent_conditional_on_C002": 2}])
        third = tdf.depth_two_records(3)
        self.assertEqual([row["source"] for row in third], [[2], [3, 1]])
        self.assertEqual([row["target"] for row in third], [[4, 2, 1], [4, 3]])
        self.assertEqual([row["second_exponent_conditional_on_C002"] for row in third], [7, 5])

    def test_09_source_censuses_match_independent_high_enumeration(self):
        self.assertEqual([row["high_alpha_one_sources"] for row in self.raw["orders"]],
                         list(range(1, 8)))
        self.assertEqual([row["high_alpha_two_sources"] for row in self.raw["orders"]],
                         [0, 1, 2, 4, 6, 9, 12])
        for row in self.raw["orders"]:
            self.assertTrue(row["all_high_shallow_sources_match_closed_families"])
            self.assertTrue(row["depth_one_bijection_checked"])

    def test_10_invalid_inputs_target_isolation_and_no_assert(self):
        for n, partition in [(0, ()), (2, (3, 2)), (2, (4,))]:
            with self.assertRaises(Exception):
                tdf.tail_deficit_record(n, partition)
        with self.assertRaises(tdf.VerificationError):
            tdf.closed_shallow_targets(1, 2)
        with self.assertRaises(tdf.VerificationError):
            tdf.depth_two_row_pair("singleton", 2, [])
        with self.assertRaises(tdf.VerificationError):
            tdf.depth_two_certificate(1)
        for path in [MODULE, READ_ONLY]:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("polynomials.json", text)
            self.assertNotIn("load_targets", text)
        self.assertNotIn("assert ", MODULE.read_text(encoding="utf-8"))
        metadata = self.raw["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["depth_two_injection_is_forced_assignment"])
        self.assertFalse(metadata["residual_area_two_exponents_determined"])
        self.assertFalse(metadata["natural_area_partner_constructed"])

    def test_11_tamper_overwrite_optimized_and_independent_replay(self):
        with tempfile.TemporaryDirectory() as directory:
            changed = dict(self.raw)
            changed["summary"] = dict(self.raw["summary"])
            changed["summary"]["shallow_targets_checked"] += 1
            path = Path(directory) / "changed.json"
            path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(tdf.VerificationError):
                tdf.verify_witness(path)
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
        self.assertEqual(report["depth_two_detailed_source_records"], 715)
        self.assertFalse(report["project_module_imported"])
        self.assertFalse(report["target_file_read"])

    def test_12_documentation_boundaries_and_old_witnesses_unchanged(self):
        theorem = (ROOT / "文档" / "定理" / "目标尾部亏量与浅纤维分离.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第105轮-2026-12-03.md").read_text(encoding="utf-8")
        for text in [theorem, log]:
            self.assertIn("不排除", text)
            self.assertIn("自然 area partner", text)
            self.assertIn("C002", text)
            self.assertIn("尾部亏量", text)
        self.assertIn("不是全局对合", theorem)
        self.assertIn("不是被迫", theorem)
        self.assertIn("(2,n)", theorem)
        self.assertIn("空分拆", theorem)
        old104 = ROOT / "见证" / "行运动" / "活动弦楼梯次运输.json"
        old103 = ROOT / "见证" / "行运动" / "活动弦共轭运输.json"
        self.assertEqual(hashlib.sha256(old104.read_bytes()).hexdigest(),
                         "ba27dd1e0719d2d5395b97519ae169aeeef890ef458ad26a8c796800e9abd451")
        self.assertEqual(hashlib.sha256(old103.read_bytes()).hexdigest(),
                         "0332886ce29ae849d71c701ef828e1df88c026621ee588f1bcc3aeb72ca12507")

    def test_13_witness_metadata_does_not_overclaim(self):
        metadata = self.raw["metadata"]
        self.assertTrue(metadata["tail_deficit_is_global_target_coordinate"])
        self.assertFalse(metadata["depth_one_bijection_is_global_involution"])
        self.assertTrue(metadata["source_exponents_conditional_on_C002"])
        self.assertFalse(metadata["C002_proved_or_disproved"])
        self.assertFalse(metadata["global_path_partner_involution_constructed"])
        self.assertFalse(metadata["original_problem_solved"])
        for row in self.raw["depth_two_order_certificates"]:
            self.assertFalse(row["is_fiber_bijection"])
            self.assertTrue(row["residual_exponents_not_determined"])


if __name__ == "__main__":
    unittest.main()
