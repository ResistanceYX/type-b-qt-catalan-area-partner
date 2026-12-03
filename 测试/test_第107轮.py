#!/usr/bin/env python3
"""Focused regression tests for round 107."""

import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from typeb.rowmotion import area_four_recursive_cliff as arc

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四递归容量断崖.json"
READ_ONLY = ROOT / "测试" / "只读面积四递归容量验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_recursive_cliff.py"
EXPECTED_HASH = "93f288df5f9c373d731668007764d32fa86116f0ee90fcd7b2407d7331e26bf3"


class Round107Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = json.loads(WITNESS.read_text(encoding="utf-8"))

    def test_01_hash_deterministic_reconstruction_and_summary(self):
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), EXPECTED_HASH)
        self.assertEqual(WITNESS.stat().st_size, 4578126)
        summary = arc.verify_witness(WITNESS)
        self.assertEqual(summary["area_four_targets_in_low_orders"], 126)
        self.assertEqual(summary["high_alpha_four_sources_in_low_orders"], 26)
        self.assertEqual(summary["detailed_target_records"], 22629)
        self.assertEqual(summary["detailed_source_records"], 2123)
        self.assertEqual(summary["capacity_cliff_order"], 79)
        self.assertEqual(summary["order_79_minimum_recursive_sources"], 189)
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["original_problem_solved"])

    def test_02_target_recursion_closed_count_and_histogram(self):
        self.assertEqual(arc.target_count(1), 0)
        for n in range(2, 101):
            row = arc.target_certificate(n, direct=n <= 20)
            self.assertEqual(row["target_count"], (n - 1) * (n - 2) + math.comb(n, 4))
            self.assertEqual(row["nonrecursive_target_count"],
                             2 * n - 4 + math.comb(n - 1, 3))
            self.assertEqual(row["recursive_target_count"], arc.target_count(n - 1))
            expected = {"2": n - 2, "3": n - 2 + math.comb(n - 1, 3),
                        "4": arc.target_count(n - 1)}
            expected["3"] = (n - 2) + math.comb(n - 1, 3)
            # c_{n-1,3} uses n-2+binomial(n-1,3), including its order-two zero.
            expected["3"] = 0 if n == 2 else n - 2 + math.comb(n - 1, 3)
            self.assertEqual(row["tail_deficit_histogram"],
                             {key: value for key, value in expected.items() if value})

    def test_03_loss_patterns_and_dual_tail_bijections(self):
        self.assertEqual(arc.area_four_target_records(2), [])
        third = arc.area_four_target_records(3)
        self.assertEqual([row["partition"] for row in third], [[4, 1], [3, 2]])
        self.assertEqual([row["tail_deficit"] for row in third], [3, 2])
        for n in range(2, 21):
            row = arc.tail_bijection_certificate(n)
            self.assertTrue(row["recursive_tail_deletion_is_bijection"])
            self.assertTrue(row["unit_first_loss_tail_deletion_is_bijection"])
            self.assertEqual(row["recursive_j4_targets"], arc.target_count(n - 1))
            expected_three = 0 if n == 2 else n - 2 + math.comb(n - 1, 3)
            self.assertEqual(row["nonrecursive_j3_targets"], expected_three)

    def test_04_p4_accumulator_and_composition_bounds(self):
        self.assertEqual([arc.p4(r) for r in range(10)],
                         [1, 1, 2, 3, 5, 6, 9, 11, 15, 18])
        self.assertEqual([arc.F4(m) for m in range(-2, 8)],
                         [0, 0, 1, 2, 4, 7, 12, 18, 27, 38])
        for r in range(101):
            self.assertLessEqual(24 * arc.p4(r), 24 * math.comb(r + 3, 3))
            self.assertGreaterEqual(24 * arc.p4(r), math.comb(r + 3, 3))
        for n in range(2, 101):
            self.assertEqual(arc.source_count(n), sum(arc.p4(r) for r in range(n - 2)))

    def test_05_source_census_active_coordinates_and_boundary_strata(self):
        self.assertEqual([row["high_alpha_four_sources"] for row in self.raw["orders"]],
                         [0, 0, 1, 2, 4, 7, 12])
        for n in range(2, 21):
            records = arc.alpha_four_source_records(n)
            self.assertEqual(len(records), arc.source_count(n))
            boundary = 0
            for row in records:
                lam = tuple(row["active_lambda"])
                self.assertLessEqual(max(lam, default=0), 4)
                self.assertEqual(row["active_k"], 4 - max(lam, default=0))
                self.assertEqual(row["source_size"], 4 + 2 * sum(lam))
                self.assertEqual(row["second_exponent_conditional_on_C002"],
                                 n * n - row["source_size"])
                boundary += row["boundary_stratum"]
            self.assertEqual(boundary, arc.p4(n - 3) if n >= 3 else 0)

    def test_06_capacity_cliff_and_residual_table(self):
        expected = {
            2: (0, 0, 0, 0, 0), 3: (2, 1, 2, -1, 1),
            4: (5, 2, 7, -3, 5), 8: (47, 18, 112, -29, 94),
            12: (185, 71, 605, -114, 534),
            78: (73302, 72730, 1432277, -572, 1359547),
            79: (76230, 76419, 1508507, 189, 1432088),
            80: (79235, 80241, 1587742, 1006, 1507501),
        }
        for n in range(2, 101):
            row = arc.capacity_certificate(n, direct=n <= 20)
            got = (row["nonrecursive_target_capacity"], row["source_count"],
                   row["target_count"], row["signed_source_excess_over_nonrecursive_capacity"],
                   row["residual_target_count"])
            if n in expected:
                self.assertEqual(got, expected[n])
            self.assertEqual(row["nonrecursive_capacity_insufficient"], n >= 79)
            self.assertEqual(row["minimum_sources_sent_to_recursive_j4_by_any_full_fiber_injection"],
                             max(0, arc.signed_source_excess(n)))
            self.assertFalse(row["arbitrary_injection_forces_particular_source"])
            self.assertFalse(row["complete_source_fiber_injection_constructed"])

    def test_07_order_79_and_induction_beyond_every_finite_table(self):
        row = arc.order_79_cliff_certificate()
        self.assertEqual(row["minimum_sources_sent_to_recursive_j4"], 189)
        self.assertEqual(row["signed_excess_at_order_78"], -572)
        self.assertEqual(row["source_boundary_stratum_p4_76"], 3689)
        self.assertEqual(row["signed_excess_increment"], 761)
        self.assertEqual(row["conditional_residual_second_exponent_upper_bound"], 6083)
        self.assertFalse(row["particular_source_forced"])
        for n in range(80, 301):
            step = arc.tail_growth_certificate(n)
            self.assertTrue(step["signed_excess_strictly_increases"])
            self.assertGreater(arc.p4(n - 3), 2 + math.comb(n - 2, 2))
            m = n - 80
            self.assertEqual(n ** 3 - 75 * n ** 2 + 362 * n - 720,
                             m ** 3 + 165 * m ** 2 + 7562 * m + 60240)

    def test_08_total_capacity_and_conditional_residual_bound(self):
        self.assertEqual([arc.residual_count(n) for n in range(2, 7)], [0, 1, 5, 13, 28])
        for n in range(6, 101):
            self.assertLessEqual(24 * arc.F4(n - 3), math.comb(n + 7, 4))
            m = n - 6
            shifted_numerator = (23 * m ** 4 + 386 * m ** 3 + 2641 * m ** 2 +
                                 7366 * m + 3000)
            self.assertGreater(shifted_numerator, 0)
            self.assertEqual(24 * arc.target_count(n) - math.comb(n + 7, 4),
                             shifted_numerator // 24)
            self.assertEqual(shifted_numerator % 24, 0)
        for n in range(2, 101):
            row = arc.capacity_certificate(n)
            if row["residual_target_count"]:
                self.assertEqual(row["conditional_residual_deficit_lower_bound"], n - 2)
                self.assertEqual(row["conditional_residual_second_exponent_upper_bound"],
                                 n * n - 2 * n)
            else:
                self.assertIsNone(row["conditional_residual_second_exponent_upper_bound"])
            self.assertFalse(row["individual_residual_exponents_determined"])

    def test_09_fixed_area_recursive_dominance_is_independent_prediction(self):
        rows = [arc.fixed_area_framework(area) for area in range(1, 5)]
        self.assertEqual([row["source_asymptotic"] for row in rows],
                         ["n^1/1", "n^2/4", "n^3/36", "n^4/576"])
        self.assertEqual([row["bound_shift_for_M_n_minus_bound_shift"] for row in rows],
                         [1, 2, 2, 3])
        for row in rows:
            self.assertEqual(row["recursive_fraction_limit"], 1)
            self.assertTrue(row["nonrecursive_only_full_fiber_injection_has_finite_lifespan"])
            self.assertIn("binomial(n+area-2,area-1)",
                          row["nonrecursive_weak_composition_upper_bound"])

    def test_10_detailed_records_and_order_three_source(self):
        self.assertEqual([row["n"] for row in self.raw["target_detailed_orders"]],
                         list(range(2, 21)))
        self.assertEqual([row["n"] for row in self.raw["source_detailed_orders"]],
                         list(range(2, 21)))
        self.assertEqual(sum(len(row["records"]) for row in self.raw["target_detailed_orders"]),
                         22629)
        self.assertEqual(sum(len(row["records"]) for row in self.raw["source_detailed_orders"]),
                         2123)
        third = arc.alpha_four_source_records(3)
        self.assertEqual([row["source"] for row in third], [[4]])
        self.assertEqual(third[0]["second_exponent_conditional_on_C002"], 5)
        self.assertTrue(third[0]["boundary_stratum"])

    def test_11_invalid_inputs_target_isolation_and_no_assert(self):
        for function, argument in [(arc.target_certificate, 1), (arc.capacity_certificate, 1),
                                   (arc.alpha_four_source_records, 1), (arc.p4, -1),
                                   (arc.F4, "3"), (arc.tail_growth_certificate, 79)]:
            with self.assertRaises(Exception):
                function(argument)
        with self.assertRaises(arc.VerificationError):
            arc.build_analysis(8)
        for path in [MODULE, READ_ONLY]:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("polynomials.json", text)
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
            with self.assertRaises(arc.VerificationError):
                arc.verify_witness(path)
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
        self.assertEqual(report["detailed_target_records"], 22629)
        self.assertEqual(report["detailed_source_records"], 2123)
        self.assertEqual(report["order_79_minimum_recursive_sources"], 189)
        self.assertFalse(report["project_module_imported"])
        self.assertFalse(report["target_file_read"])

    def test_13_documentation_old_witnesses_and_metadata_boundaries(self):
        theorem = (ROOT / "文档" / "定理" / "面积四递归与容量断崖.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第107轮-2026-12-03.md").read_text(encoding="utf-8")
        for text in [theorem, log]:
            for phrase in ["不排除", "自然 area partner", "C002", "七十九阶", "189", "趋于1"]:
                self.assertIn(phrase, text)
        self.assertIn("N-2n", theorem)
        self.assertIn("不指定", theorem)
        old106 = ROOT / "见证" / "行运动" / "面积三亏量容量断崖.json"
        old105 = ROOT / "见证" / "行运动" / "目标尾部亏量纤维.json"
        self.assertEqual(hashlib.sha256(old106.read_bytes()).hexdigest(),
                         "54be4748f8d919aae829162453cbfbe4dc6079717b582195482bfcf3a6051653")
        self.assertEqual(hashlib.sha256(old105.read_bytes()).hexdigest(),
                         "7f0e6f38d31c190e766f8d7b912974648d2bcfc22473cb67bde1c86b3d288fbf")
        metadata = self.raw["metadata"]
        self.assertTrue(metadata["area_four_classification_proved_for_arbitrary_order"])
        self.assertTrue(metadata["capacity_cliff_after_order_79_proved_by_induction"])
        self.assertTrue(metadata["fixed_area_recursive_dominance_is_asymptotic"])
        for key in ["C002_proved_or_disproved", "arbitrary_injection_forces_particular_source",
                    "complete_area_four_fiber_injection_constructed",
                    "individual_residual_exponents_determined",
                    "global_path_partner_involution_constructed", "original_problem_solved"]:
            self.assertFalse(metadata[key])


if __name__ == "__main__":
    unittest.main()
