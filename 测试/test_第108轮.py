#!/usr/bin/env python3
"""Focused regression tests for round 108."""

import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from typeb.rowmotion import area_four_recursive_lift as arl

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四源递归提升.json"
READ_ONLY = ROOT / "测试" / "只读面积四源递归提升验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_recursive_lift.py"
EXPECTED_HASH = "ded207ed02e6d4c59347c4a52de487341f9ae24663b06692031d19e3664283af"


class Round108Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = json.loads(WITNESS.read_text(encoding="utf-8"))

    def test_01_hash_deterministic_reconstruction_summary_and_erratum(self):
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), EXPECTED_HASH)
        self.assertEqual(WITNESS.stat().st_size, 5819868)
        summary = arl.verify_witness(WITNESS)
        self.assertEqual(summary["area_four_targets_in_low_orders"], 132)
        self.assertEqual(summary["detailed_target_records"], 22648)
        self.assertEqual(summary["detailed_source_records"], 2123)
        self.assertEqual(summary["recursive_injection_records"], 2123)
        self.assertTrue(summary["complete_area_four_fiber_injection_constructed"])
        self.assertTrue(summary["residuals_strictly_increase_for_n_at_least_3"])
        self.assertFalse(summary["natural_area_partner_constructed"])
        erratum = self.raw["round_107_erratum"]
        self.assertTrue(erratum["old_witness_preserved_unchanged"])
        self.assertTrue(erratum["missed_order_two_empty_target"])
        self.assertTrue(erratum["order_79_capacity_cliff_unchanged"])

    def test_02_corrected_base_short_prefix_and_closed_counts(self):
        self.assertEqual(arl.target_count(1), 0)
        second = arl.area_four_target_records(2)
        self.assertEqual(len(second), 1)
        self.assertEqual(second[0]["partition"], [])
        self.assertEqual(second[0]["row_losses"], [3, 1])
        self.assertEqual(second[0]["tail_deficit"], 1)
        third = arl.area_four_target_records(3)
        self.assertEqual([row["partition"] for row in third], [[5], [4, 1], [3, 2]])
        self.assertEqual([row["tail_deficit"] for row in third], [4, 3, 2])
        for n in range(2, 101):
            row = arl.target_certificate(n, direct=n <= 20)
            self.assertEqual(row["target_count"],
                             1 + (n - 1) * (n - 2) + math.comb(n, 4))
            self.assertEqual(row["round_107_count_correction"], 1)
            if n >= 3:
                self.assertEqual(arl.short_prefix_target(n), tuple(range(2 * n - 1, 4, -2)))
                self.assertEqual(row["tail_deficit_histogram"]["4"], arl.target_count(n - 1))

    def test_03_corrected_dual_tail_bijections(self):
        for n in range(3, 21):
            row = arl.tail_bijection_certificate(n)
            self.assertTrue(row["recursive_tail_deletion_is_bijection"])
            self.assertTrue(row["unit_first_loss_tail_deletion_is_bijection"])
            self.assertTrue(row["restored_short_prefix_participates"])
            self.assertEqual(row["recursive_j4_targets"], arl.target_count(n - 1))
            lifted = (2 * n - 1,) + arl.short_prefix_target(n - 1) if n >= 4 else (5,)
            self.assertEqual(lifted, arl.short_prefix_target(n))

    def test_04_sources_boundary_layers_and_conditional_exponents(self):
        self.assertEqual([arl.p4(r) for r in range(10)],
                         [1, 1, 2, 3, 5, 6, 9, 11, 15, 18])
        self.assertEqual([row["high_alpha_four_sources"] for row in self.raw["orders"]],
                         [0, 0, 1, 2, 4, 7, 12])
        for n in range(2, 21):
            records = arl.alpha_four_source_records(n)
            self.assertEqual(len(records), arl.source_count(n))
            boundary = [row for row in records if row["boundary_stratum"]]
            self.assertEqual(len(boundary), arl.p4(n - 3))
            for row in records:
                size = row["active_lambda_size"]
                self.assertEqual(row["source_size"], 4 + 2 * size)
                self.assertEqual(row["second_exponent_conditional_on_C002"],
                                 n * n - 4 - 2 * size)
                if row in boundary:
                    self.assertEqual(size, n - 3)
                    self.assertEqual(row["second_exponent_conditional_on_C002"],
                                     n * n - 2 * n + 2)

    def test_05_boundary_capacity_strictification_and_shifted_polynomial(self):
        self.assertEqual((arl.boundary_surplus(3), arl.boundary_surplus(4)), (1, 4))
        for n in range(3, 301):
            row = arl.boundary_capacity_certificate(n)
            self.assertGreater(row["nonrecursive_surplus_B"], 0)
            self.assertLessEqual(24 * arl.p4(n - 3), math.comb(n + 6, 3))
            if n >= 4:
                m = n - 4
                self.assertEqual(144 * arl.nonrecursive_capacity(n) - 6 * math.comb(n + 6, 3),
                                 23 * m ** 3 + 117 * m ** 2 + 310 * m)

    def test_06_complete_recursive_injections_and_unused_decomposition(self):
        for n in range(2, 21):
            row = arl.injection_certificate(n, direct=True)
            self.assertTrue(row["complete_source_fiber_injection_constructed"])
            self.assertFalse(row["natural_area_partner_constructed"])
            self.assertFalse(row["full_target_residual_lift_assumed"])
            self.assertEqual(row["source_count"], arl.source_count(n))
            if n >= 3:
                self.assertEqual(row["interior_sources_lifted"], arl.source_count(n - 1))
                self.assertEqual(row["boundary_sources_assigned_to_nonrecursive_targets"],
                                 arl.p4(n - 3))
                self.assertEqual(row["unused_nonrecursive_targets"], arl.boundary_surplus(n))
                self.assertEqual(row["unused_recursive_targets_from_previous_order"],
                                 arl.residual_count(n - 1))
        detailed = self.raw["recursive_injections_orders_2_through_20"]
        self.assertEqual(sum(len(row["records"]) for row in detailed), 2123)
        for row in detailed:
            for record in row["records"]:
                size = record["active_lambda_size"]
                self.assertEqual(record["conditional_second_exponent"],
                                 row["n"] ** 2 - 4 - 2 * size)

    def test_07_corrected_residual_growth_and_order_79_cliff(self):
        self.assertEqual([arl.residual_count(n) for n in range(2, 8)],
                         [1, 2, 6, 14, 29, 54])
        for n in range(3, 301):
            self.assertEqual(arl.residual_count(n) - arl.residual_count(n - 1),
                             arl.boundary_surplus(n))
            self.assertGreater(arl.residual_count(n), arl.residual_count(n - 1))
        expected = {2: (1, 0, 1, -1, 1), 3: (2, 1, 3, -1, 2),
                    4: (5, 2, 8, -3, 6), 8: (47, 18, 113, -29, 95),
                    78: (73302, 72730, 1432278, -572, 1359548),
                    79: (76230, 76419, 1508508, 189, 1432089),
                    80: (79235, 80241, 1587743, 1006, 1507502)}
        for n, values in expected.items():
            row = arl.capacity_certificate(n)
            got = (row["nonrecursive_target_capacity"], row["source_count"],
                   row["target_count"], row["signed_source_excess_over_nonrecursive_capacity"],
                   row["residual_target_count"])
            self.assertEqual(got, values)
        cliff = arl.order_79_corrected_certificate()
        self.assertEqual(cliff["nonrecursive_only_minimum_recursive_sources"], 189)
        self.assertEqual(cliff["residual_target_count_corrected"], 1432089)
        self.assertTrue(cliff["capacity_cliff_unchanged_by_base_case_erratum"])

    def test_08_conditional_corner_and_independent_order_10_prediction(self):
        for n in range(3, 101):
            row = arl.conditional_corner_certificate(n)
            self.assertEqual(row["boundary_second_exponent"], n * n - 2 * n + 2)
            self.assertEqual(row["minimal_residual_exponent"], n * n - 2 * n)
            self.assertEqual(row["predicted_minimal_residual_multiplicity"], arl.p4(n - 2))
            self.assertTrue(row["prediction_is_not_a_target_independent_theorem"])
        tenth = arl.conditional_corner_certificate(10)
        self.assertEqual(tenth["minimal_residual_exponent"], 80)
        self.assertEqual(tenth["predicted_minimal_residual_multiplicity"], 15)
        self.assertTrue(self.raw["metadata"]["minimal_residual_flow_prediction_not_used_by_main_injection"])

    def test_09_explicit_saved_target_post_hoc_audit(self):
        report = arl.saved_target_audit()
        self.assertTrue(report["target_file_read"])
        self.assertEqual([row["saved_minimal_residual_multiplicity"] for row in report["records"]],
                         [1, 1, 2, 3, 5, 6, 9, 11])
        for row in report["records"]:
            self.assertEqual(row["saved_area_four_target_count"], arl.target_count(row["n"]))
            self.assertEqual(row["saved_residual_count"], arl.residual_count(row["n"]))
            self.assertTrue(row["matches_conditional_flow_prediction"])
        self.assertEqual(report["first_unaudited_prediction"],
                         {"n": 10, "minimal_residual_exponent": 80, "predicted_multiplicity": 15})

    def test_10_low_order_census_and_all_detailed_records(self):
        self.assertEqual([row["area_four_targets"] for row in self.raw["orders"]],
                         [0, 1, 3, 8, 18, 36, 66])
        targets = self.raw["target_details_orders_2_through_20"]
        sources = self.raw["source_details_orders_2_through_20"]
        self.assertEqual(sum(len(row["records"]) for row in targets), 22648)
        self.assertEqual(sum(len(row["records"]) for row in sources), 2123)
        for n in range(2, 21):
            restored = [row for row in targets[n - 2]["records"] if row["restored_short_prefix"]]
            self.assertEqual(len(restored), 0 if n == 2 else 1)
            if n >= 3:
                self.assertEqual(restored[0]["partition"], list(arl.short_prefix_target(n)))

    def test_11_invalid_inputs_default_target_isolation_and_no_assert(self):
        for function, argument in [(arl.target_certificate, 1), (arl.capacity_certificate, 1),
                                   (arl.alpha_four_source_records, 1), (arl.p4, "3"),
                                   (arl.F4, "3"), (arl.boundary_capacity_certificate, 2),
                                   (arl.injection_certificate, 1), (arl.conditional_corner_certificate, 2)]:
            with self.assertRaises(Exception):
                function(argument)
        with self.assertRaises(arl.VerificationError):
            arl.build_analysis(8)
        with mock.patch.object(arl, "saved_target_audit", side_effect=AssertionError("target read")):
            summary = arl.build_analysis(4)["summary"]
            self.assertEqual(summary["order_10_minimal_residual_multiplicity_prediction"], 15)
        for path in [MODULE, READ_ONLY]:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("load_targets", text)
            self.assertNotIn("assert ", text)
        self.assertFalse(self.raw["metadata"]["target_file_read"])
        self.assertFalse(self.raw["metadata"]["solver_used"])

    def test_12_tamper_overwrite_optimized_and_independent_replay(self):
        with tempfile.TemporaryDirectory() as directory:
            changed = dict(self.raw)
            changed["summary"] = dict(self.raw["summary"])
            changed["summary"]["detailed_target_records"] += 1
            path = Path(directory) / "changed.json"
            path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(arl.VerificationError):
                arl.verify_witness(path)
            env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
            overwrite = subprocess.run([sys.executable, str(MODULE), "--output", str(WITNESS)],
                                       cwd=ROOT, env=env, capture_output=True, text=True, timeout=120)
            self.assertNotEqual(overwrite.returncode, 0)
            optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"],
                                       cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(optimized.returncode, 0)
        result = subprocess.run([sys.executable, str(READ_ONLY)], cwd=ROOT,
                                capture_output=True, text=True, check=True, timeout=300)
        report = json.loads(result.stdout)
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["sha256"], EXPECTED_HASH)
        self.assertEqual(report["detailed_target_records"], 22648)
        self.assertEqual(report["recursive_injection_records"], 2123)
        self.assertFalse(report["project_module_imported"])
        self.assertFalse(report["target_file_read"])

    def test_13_documentation_old_witnesses_and_metadata_boundaries(self):
        theorem = (ROOT / "文档" / "定理" / "面积四源递归提升与纠错.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第108轮-2026-12-03.md").read_text(encoding="utf-8")
        for text in [theorem, log]:
            for phrase in ["纠错", "自然 area partner", "C002", "七十九阶", "严格递增", "15"]:
                self.assertIn(phrase, text)
        self.assertIn("不指定", theorem)
        self.assertIn("不排除", theorem)
        old107 = ROOT / "见证" / "行运动" / "面积四递归容量断崖.json"
        old106 = ROOT / "见证" / "行运动" / "面积三亏量容量断崖.json"
        self.assertEqual(hashlib.sha256(old107.read_bytes()).hexdigest(),
                         "93f288df5f9c373d731668007764d32fa86116f0ee90fcd7b2407d7331e26bf3")
        self.assertEqual(hashlib.sha256(old106.read_bytes()).hexdigest(),
                         "54be4748f8d919aae829162453cbfbe4dc6079717b582195482bfcf3a6051653")
        metadata = self.raw["metadata"]
        self.assertFalse(metadata["main_construction_uses_round_107_target_enumerator"])
        self.assertTrue(metadata["complete_injection_is_recursive_but_not_natural"])
        for key in ["individual_residual_exponents_determined", "natural_area_partner_constructed",
                    "original_problem_solved"]:
            self.assertFalse(metadata[key])


if __name__ == "__main__":
    unittest.main()
