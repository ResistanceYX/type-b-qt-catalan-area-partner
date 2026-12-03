#!/usr/bin/env python3
"""Focused regression tests for round 109."""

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

from typeb.rowmotion import area_four_residual_flow_freedom as arf

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四残余流自由度.json"
READ_ONLY = ROOT / "测试" / "只读面积四残余流自由度验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_residual_flow_freedom.py"
EXPECTED_HASH = "bb3c5e7503832fd9e68be937502362d4d2a3b77f336dc780cbfcf76d912fee5a"


class Round109Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = json.loads(WITNESS.read_text(encoding="utf-8"))
        cls.pure = arf.flow_history(139)
        cls.redirected = arf.flow_history(139, redirected=True)

    def test_01_hash_deterministic_reconstruction_summary_and_isolation(self):
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), EXPECTED_HASH)
        self.assertEqual(WITNESS.stat().st_size, 119188)
        summary = arf.verify_witness(WITNESS)
        self.assertEqual(summary["formal_models"], 2)
        self.assertEqual(summary["detailed_orders"], 19)
        self.assertEqual(summary["compensation_orders"], 98)
        self.assertEqual(summary["direct_cohort_bound_orders"], 135)
        self.assertEqual(summary["redirected_Y_4"], 1)
        self.assertFalse(summary["Y_n_vanishing_proved_by_full_target_lift"])
        self.assertFalse(summary["pure_residual_flow_refuted"])
        self.assertFalse(summary["original_problem_solved"])
        self.assertFalse(self.raw["metadata"]["target_file_read"])

    def test_02_partition_counts_and_corrected_area_four_totals(self):
        self.assertEqual([arf.p3(r) for r in range(10)], [1, 1, 2, 3, 4, 5, 7, 8, 10, 12])
        self.assertEqual([arf.p4(r) for r in range(12)],
                         [1, 1, 2, 3, 5, 6, 9, 11, 15, 18, 23, 27])
        self.assertEqual([arf.residual_count(n) for n in range(2, 11)],
                         [1, 2, 6, 14, 29, 54, 95, 156, 245])
        for n in range(2, 101):
            self.assertEqual(arf.target_count(n),
                             1 + (n - 1) * (n - 2) + math.comb(n, 4))
            self.assertEqual(arf.target_count(n), arf.F4(n - 3) + arf.residual_count(n))
        for n in range(3, 101):
            self.assertEqual(arf.residual_count(n) - arf.residual_count(n - 1),
                             arf.boundary_surplus(n))

    def test_03_boundary_compensation_and_saturation_equivalence(self):
        for n in range(3, 140):
            for history in (self.pure, self.redirected):
                state = history[n]
                self.assertEqual(history[n - 1]["X"] + state["Y"], arf.p4(n - 3))
                self.assertEqual(state["X"], state["W"] + state["Z"])
                self.assertGreaterEqual(state["Y"], 0)
                self.assertGreaterEqual(state["Z"], 0)
            self.assertEqual(self.pure[n]["X"], arf.p4(n - 2))
            self.assertEqual(self.pure[n]["Y"], 0)
        self.assertEqual(self.redirected[3]["X"], 0)
        self.assertEqual(self.redirected[4]["Y"], 1)
        self.assertEqual(self.redirected[4]["X"], 2)
        for n in range(5, 140):
            self.assertEqual(self.redirected[n]["Y"], 0)

    def test_04_two_formal_flows_and_common_polynomial_from_order_four(self):
        self.assertEqual(arf.poly_records(self.pure[3]["E"]), [[3, 1], [1, 1]])
        self.assertEqual(arf.poly_records(self.redirected[3]["E"]), [[1, 2]])
        self.assertEqual(arf.poly_records(self.pure[4]["U"]), [[8, 1], [0, 4]])
        self.assertEqual(arf.poly_records(self.redirected[4]["U"]), [[10, 1], [0, 4]])
        common = [[12, 1], [10, 1], [8, 2], [0, 4]]
        self.assertEqual(arf.poly_records(self.pure[4]["P"]), common)
        self.assertEqual(arf.poly_records(self.redirected[4]["P"]), common)
        for n in range(4, 140):
            self.assertEqual(self.pure[n]["P"], self.redirected[n]["P"])
            self.assertEqual(self.pure[n]["E"], self.redirected[n]["E"])
        self.assertTrue(self.raw["nonuniqueness_core"]["formal_polynomial_models_not_path_level_realizations"])

    def test_05_full_lift_corner_support_parity_and_nonrecursive_counts(self):
        for history in (self.pure, self.redirected):
            for n in range(2, 140):
                state = history[n]
                self.assertEqual(sum(state["P"].values()), arf.target_count(n))
                self.assertEqual(sum(state["H"].values()), arf.F4(n - 3))
                self.assertEqual(sum(state["E"].values()), arf.residual_count(n))
                self.assertEqual(sum(state["U"].values()),
                                 0 if n == 2 else arf.nonrecursive_capacity(n))
                self.assertEqual(state["P"], arf.clean(state["H"] + state["E"]))
                m = arf.minimal_exponent(n)
                for exponent in state["E"]:
                    self.assertGreaterEqual(exponent, 0)
                    self.assertLessEqual(exponent, m)
                    self.assertEqual((exponent - m) % 2, 0)
                if n >= 3:
                    lifted = arf.shift(history[n - 1]["P"], 2 * n - 1)
                    self.assertEqual(state["P"], arf.clean(lifted + state["U"]))
                    self.assertEqual(state["H"],
                                     arf.clean(arf.shift(history[n - 1]["H"], 2 * n - 1) +
                                               arf.Counter({arf.boundary_exponent(n): arf.p4(n - 3)})))

    def test_06_cohort_bound_and_finite_pure_flow_positivity(self):
        for n in range(5, 140):
            row = arf.cohort_bound_certificate(n, self.pure)
            K = row["K_floor_sqrt_2n_plus_3"]
            self.assertEqual(K, math.isqrt(2 * n + 3))
            self.assertLessEqual(row["W_n"], 2 * row["A_K"])
            self.assertLessEqual(6 * row["A_K"], K ** 3)
            self.assertLessEqual(row["W_n"], row["p4_n_minus_2"])
            self.assertEqual(row["direct_finite_nonnegative_Z"], self.pure[n]["Z"])
            self.assertGreaterEqual(self.pure[n]["K"] - self.pure[n]["Z"], 0)

    def test_07_analytic_arbitrary_order_tail_and_shifted_polynomial(self):
        for n in (140, 141, 200, 500, 1000):
            row = arf.analytic_tail_certificate(n)
            K = row["K"]
            self.assertTrue(row["arbitrary_order_tail"])
            self.assertLessEqual(16 * K ** 6, (n - 2) ** 4)
            self.assertLessEqual(4 * K ** 3, 12 * arf.p4(n - 2))
            m = n - 140
            shifted = m ** 4 + 424 * m ** 3 + 59928 * m ** 2 + 2823744 * m + 30944
            self.assertGreater(shifted, 0)
        for r in range(300):
            self.assertGreaterEqual(12 * arf.p3(r), r * r)
            self.assertEqual(arf.p3_quadratic_lower_bound(r), r * r)

    def test_08_capacity_headroom_base_and_arbitrary_order_tail(self):
        for n in range(3, 101):
            row = arf.capacity_headroom_certificate(n)
            self.assertGreaterEqual(row["headroom_A_minus_p4"], 0)
            self.assertLessEqual(24 * arf.p4(n - 2), math.comb(n + 7, 3))
        for n in (15, 16, 100, 1000):
            row = arf.capacity_headroom_certificate(n)
            self.assertGreaterEqual(row["polynomial_144A_minus_6_binomial"], 0)
            self.assertEqual(row["polynomial_144A_minus_6_binomial"],
                             144 * arf.nonrecursive_capacity(n) - 6 * math.comb(n + 7, 3))
        self.assertEqual(arf.capacity_headroom_certificate(15)["polynomial_144A_minus_6_binomial"], 46920)

    def test_09_new_independent_predictions_and_evidence_boundaries(self):
        row = arf.prediction_certificate()
        tenth = row["first_unaudited_order_ten"]
        self.assertEqual(tenth["second_minimal_exponent"], 78)
        self.assertEqual(tenth["second_minimal_residual_multiplicity_new_prediction"], 17)
        self.assertEqual(tenth["minimal_residual_multiplicity_old_prediction"], 15)
        self.assertEqual(tenth["inherited_W_10_from_saved_order_nine_second_minimum"], 14)
        self.assertEqual(tenth["new_nonrecursive_at_minimum_Z_10_prediction"], 1)
        self.assertEqual(row["next_order_eleven"],
                         {"n": 11, "minimal_exponent": 99,
                          "minimal_residual_multiplicity_new_prediction": 18})
        self.assertTrue(row["prediction_not_used_by_formal_freedom_construction"])
        self.assertTrue(row["prediction_is_not_an_arbitrary_order_theorem"])
        self.assertFalse(row["target_file_read_by_this_certificate"])

    def test_10_explicit_saved_target_post_hoc_one_new_target_audit(self):
        report = arf.saved_target_audit()
        self.assertTrue(report["target_file_read"])
        self.assertEqual([row["X_n"] for row in report["records"]], [1, 1, 2, 3, 5, 6, 9, 11])
        self.assertEqual([row["Z_n"] for row in report["records"][1:]], [1] * 7)
        self.assertEqual([row["second_minimal_coefficient"] for row in report["records"][1:]],
                         [1, 2, 4, 5, 8, 10, 14])
        self.assertEqual(report["first_unaudited_order_ten"]["second_minimal_coefficient_prediction"], 17)
        self.assertTrue(report["finite_audit_does_not_prove_one_new_target_rule"])
        self.assertTrue(report["formal_models_do_not_encode_this_stronger_rule"])

    def test_11_invalid_inputs_default_target_isolation_and_no_assert(self):
        for function, argument in [(arf.p4, "3"), (arf.F4, "3"),
                                   (arf.nonrecursive_capacity, 1), (arf.boundary_surplus, 2),
                                   (arf.corner, 1), (arf.capacity_headroom_certificate, 2),
                                   (arf.cohort_bound_certificate, 4), (arf.analytic_tail_certificate, 139)]:
            with self.assertRaises(Exception):
                function(argument)
        with self.assertRaises(arf.VerificationError):
            arf.flow_history(1)
        with self.assertRaises(arf.VerificationError):
            arf.flow_history(140)
        with mock.patch.object(arf, "saved_target_audit", side_effect=AssertionError("target read")):
            summary = arf.build_analysis()["summary"]
            self.assertEqual(summary["order_10_second_minimal_residual_prediction"], 17)
        for path in (MODULE, READ_ONLY):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("assert ", text)
            self.assertNotIn("load_targets", text)
        self.assertFalse(self.raw["metadata"]["solver_used"])

    def test_12_tamper_overwrite_optimized_and_independent_replay(self):
        with tempfile.TemporaryDirectory() as directory:
            changed = dict(self.raw)
            changed["summary"] = dict(self.raw["summary"])
            changed["summary"]["redirected_Y_4"] = 0
            path = Path(directory) / "changed.json"
            path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(arf.VerificationError):
                arf.verify_witness(path)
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
        self.assertEqual(report["order_10_second_minimal_residual_prediction"], 17)
        self.assertFalse(report["project_module_imported"])
        self.assertFalse(report["target_file_read"])
        self.assertTrue(report["full_witness_reconstructed"])

    def test_13_documentation_old_witnesses_and_metadata_boundaries(self):
        theorem = (ROOT / "文档" / "定理" / "面积四残余流自由度.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第109轮-2026-12-03.md").read_text(encoding="utf-8")
        for text in (theorem, log):
            for phrase in ("非唯一", "自然 area partner", "C002", "完整目标提升", "17", "18"):
                self.assertIn(phrase, text)
        self.assertIn("不证明", theorem)
        self.assertIn("不排除", theorem)
        for filename, expected in (
            ("面积四递归容量断崖.json", "93f288df5f9c373d731668007764d32fa86116f0ee90fcd7b2407d7331e26bf3"),
            ("面积四源递归提升.json", "ded207ed02e6d4c59347c4a52de487341f9ae24663b06692031d19e3664283af"),
            ("面积三亏量容量断崖.json", "54be4748f8d919aae829162453cbfbe4dc6079717b582195482bfcf3a6051653"),
        ):
            path = ROOT / "见证" / "行运动" / filename
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), expected)
        metadata = self.raw["metadata"]
        self.assertTrue(metadata["formal_flows_are_not_actual_target_statistics"])
        for key in ("individual_path_residual_exponents_determined",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key])


if __name__ == "__main__":
    unittest.main()
