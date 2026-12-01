#!/usr/bin/env python3
"""第 56 轮：顶深消元、奇偶性加强与七／八阶显式非唯一性。"""

from __future__ import annotations

import collections
import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import top_depth_parity as tdp


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/top-depth-parity.json"
COMMITTED_HASH = "626a00be21612aa34b25b4eac925bc95e6531f5b777aac26cab02e0693e24173"


class RoundFiftySixTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = tdp.build_analysis(30)
        cls.cases = {row["n"]: row for row in cls.analysis["cases"]}

    @staticmethod
    def value(family, key):
        return next((row[3] for row in family if tuple(row[:3]) == key), 0)

    def test_stable_counts_and_universal_forced_strings(self):
        for n in range(5, 31):
            row = self.cases[n]
            N = n * n
            self.assertEqual(row["counts"]["high_area_at_N_minus_h"],
                             [1, 1, 1, 2, 2, 3, 4, 5])
            self.assertEqual(row["counts"]["gaussian_differences_d0_through_d4"],
                             [1, 0, 1, 1, 2])
            self.assertEqual(row["zero_top_depths"], [1, 2, 4])
            forced = row["forced_strings"]
            self.assertEqual([item["label"] for item in forced[:3]], ["H", "T3", "T5"])
            self.assertEqual([(item["m"], item["L"]) for item in forced[:3]],
                             [(0, N + 1), (1, N - 3), (1, N - 5)])
            self.assertTrue(all(item["forced_multiplicity"] == 1 for item in forced))
            self.assertEqual(row["unique_top_depths_with_u_v"]["0"], [0, 0])
            self.assertEqual(row["unique_top_depths_with_u_v"]["3"], [1, 3])
            self.assertEqual(row["unique_top_depths_with_u_v"]["5"], [1, 5])
            self.assertFalse(row["integrality_required"])
            if n <= 12:
                gaussian = research.central_gaussian_coefficients(n)
                self.assertEqual(list(gaussian[:5]), [1, 1, 2, 3, 5])

    def test_row4_real_relation_and_odd_parity_sharpening(self):
        for n in range(5, 61):
            row = tdp.verify_order(n)
            relation = row["row4_real_relation"]
            self.assertEqual(relation["a_plus_b"], 2)
            self.assertEqual((relation["a_lower_bound"], relation["a_upper_bound"]), (0, 1))
            self.assertEqual((relation["b_lower_bound"], relation["b_upper_bound"]), (1, 2))
            N = n * n
            if n % 2:
                self.assertEqual(relation["odd_order_exact_a_b"], [1, 1])
                self.assertTrue(relation["other_top_depth_6_and_7_strings_vanish_for_odd_order"])
                self.assertEqual([item["label"] for item in row["forced_strings"]],
                                 ["H", "T3", "T5", "T6", "T7"])
                self.assertEqual([(item["m"], item["L"]) for item in row["forced_strings"][-2:]],
                                 [(2, N - 7), (1, N - 7)])
                self.assertIsNone(row["even_order_dropout_kappa_u_v"])
            else:
                self.assertIsNone(relation["odd_order_exact_a_b"])
                self.assertEqual(len(row["forced_strings"]), 3)
                dropout = row["even_order_dropout_kappa_u_v"]
                self.assertEqual(dropout, [N // 2, N - 6, 6])
                # n=6 may have extra finite forced zeros; the shallow certificate does not claim them.
                self.assertTrue(row["even_order_dropout_is_not_removed_by_the_shallow_parity_argument"])

    def test_fixed_top_repair_is_a_long_string_not_a_small_adjustment(self):
        for n in range(5, 31):
            N = n * n
            repairs = {row["label"]: row for row in self.cases[n]["repairs"]}
            for label, depth, old_u in (("P-", 5, N - n - 3), ("Q-", 3, N - n - 1)):
                row = repairs[label]
                replacement = row["unique_replacement_if_top_is_retained"]
                self.assertEqual(row["old_bottom_u"], old_u)
                self.assertEqual(row["fixed_top_depth_v"], depth)
                self.assertTrue(row["old_position_forced_zero"])
                self.assertEqual(row["unique_bottom_u_if_top_is_retained"], 1)
                self.assertEqual((replacement["m"], replacement["top_area"], replacement["L"]),
                                 (1, N - depth, N - depth))
                self.assertFalse(row["small_bottom_adjustment_can_retain_the_old_top"])
                self.assertTrue(row["top_depths_above_five_are_not_classified_by_this_record"])

    def test_path_and_gaussian_stable_layer_regression(self):
        regression = self.analysis["stable_layer_regression"]
        self.assertEqual(regression["orders_checked"], [5, 8])
        self.assertEqual(regression["paths_checked"], 17478)
        self.assertEqual(regression["high_area_layers_checked_per_order"], 32)
        self.assertEqual(regression["gaussian_differences_checked_per_order"], 20)
        self.assertFalse(regression["target_file_read"])
        for n in range(5, 9):
            area, diagonal = tdp.requirements(n)
            N = n * n
            for depth, expected in enumerate([1, 1, 1, 2, 2, 3, 4, 5]):
                self.assertEqual(area[N - depth], expected)
            self.assertEqual(diagonal[:5], [1, 0, 1, 1, 2])

    def test_n7_eight_position_trade_sharpens_the_odd_result(self):
        row = tdp.verify_counterexample(7)
        self.assertEqual(row["base_support_size"], 58)
        self.assertEqual(row["alternative_support_size"], 61)
        self.assertEqual(row["total_string_multiplicity"], 169)
        self.assertEqual(row["changed_parameter_positions"], 8)
        self.assertEqual(row["distinguishing_kappa_u_v"], [5, 1, 9])
        self.assertEqual(row["base_and_alternative_values"], [2, 1])
        self.assertEqual(row["companion_base_and_alternative_values"], [0, 1])
        alternative = tdp.apply_trade(row["base_support"], row["trade_to_alternative"])
        expected = tdp.requirements(7)
        self.assertEqual(tdp.family_marginals(7, row["base_support"]), expected)
        self.assertEqual(tdp.family_marginals(7, alternative), expected)
        for forced in tdp.forced_strings(7):
            key = (forced["kappa"], forced["u"], forced["v"])
            self.assertEqual(self.value(row["base_support"], key), 1)
            self.assertEqual(self.value(alternative, key), 1)
        self.assertFalse(row["path_level_saturated_chain_realization_claimed"])

    def test_n8_eighteen_position_trade_blocks_all_even_order_exactness(self):
        row = tdp.verify_counterexample(8)
        self.assertEqual(row["base_support_size"], 84)
        self.assertEqual(row["alternative_support_size"], 89)
        self.assertEqual(row["total_string_multiplicity"], 526)
        self.assertEqual(row["changed_parameter_positions"], 18)
        self.assertEqual(row["distinguishing_kappa_u_v"], [4, 2, 6])
        self.assertEqual(row["base_and_alternative_values"], [1, 0])
        self.assertEqual(row["companion_base_and_alternative_values"], [1, 2])
        alternative = tdp.apply_trade(row["base_support"], row["trade_to_alternative"])
        dropout = (32, 58, 6)
        self.assertEqual((self.value(row["base_support"], dropout),
                          self.value(alternative, dropout)), (0, 1))
        for family in (row["base_support"], alternative):
            a = self.value(family, (4, 2, 6))
            b = self.value(family, (4, 1, 7))
            self.assertEqual(a + b, 2)
            self.assertTrue(0 <= a <= 1)
        self.assertFalse(row["path_level_saturated_chain_realization_claimed"])

    def test_deterministic_witness_tampering_hash_and_evidence_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertTrue(metadata["exploratory_saved_target_comparison_used"])
        self.assertTrue(metadata["exploratory_target_output_is_not_proof_input"])
        self.assertFalse(metadata["solver_used_by_build_or_verify"])
        self.assertTrue(metadata["exploratory_lp_milp_used_for_discovery_only"])
        self.assertTrue(metadata["explicit_counterexamples_verified_without_solver"])
        self.assertFalse(metadata["stable_triangle_uniqueness_claimed"])
        self.assertFalse(metadata["stable_zone_conjecture_proved"])
        self.assertFalse(metadata["original_problem_solved"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "top-depth.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(tdp.verify_witness(path)["orders_checked"], [5, 30])
            changed = copy.deepcopy(self.analysis)
            changed["exact_nonuniqueness"][0]["trade_to_alternative"][0][3] = -2
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(tdp.VerificationError):
                tdp.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = tdp.verify_witness(WITNESS)
        self.assertEqual(summary["orders_checked"], [5, 60])
        self.assertEqual(summary["universal_forced_string_certificates"], 168)
        self.assertEqual(summary["additional_odd_order_forced_string_certificates"], 56)
        self.assertEqual(summary["exact_two_solution_counterexamples"], 2)
        self.assertFalse(summary["integrality_required_for_general_certificates"])
        self.assertFalse(summary["target_coefficients_required"])

    def test_optimized_mode_and_overwrite_refusal(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/top_depth_parity.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/top_depth_parity.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")


if __name__ == "__main__":
    unittest.main()
