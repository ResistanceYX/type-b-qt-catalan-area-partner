#!/usr/bin/env python3
"""第 57 轮：高位交错和、Sylvester 细化、活动弦恒等式与锐利边界。"""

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

from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import high_area_alternating as haa


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/high-area-alternating.json"
COMMITTED_HASH = "188195e006e9098e9a8f7cf8e686f0ad781a9fdda29dcf4fb07a8dfe7086e5fa"


class RoundFiftySevenTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = haa.build_analysis(30, 14, 9)

    def test_odd_even_coordinates_and_small_strict_partitions(self):
        expected = {
            0: {0: 1}, 1: {1: 1}, 2: {2: 1}, 3: {1: 1, 3: 1},
            4: {2: 1, 4: 1}, 5: {1: 1, 3: 1, 5: 1},
            6: {2: 2, 4: 1, 6: 1}, 7: {1: 1, 3: 2, 5: 1, 7: 1},
        }
        for size, distribution in expected.items():
            observed = collections.Counter()
            for partition in elo.strict_partitions(size):
                c, r = haa.odd_even_sums(partition)
                self.assertEqual(c + r, size)
                self.assertEqual(haa.alternating_sum(partition), c - r)
                observed[c - r] += 1
            self.assertEqual(dict(observed), distribution)
        self.assertEqual(haa.conjugate((3, 3, 2, 1)), (4, 3, 2))
        self.assertEqual(haa.conjugate(haa.conjugate((3, 3, 2, 1))), (3, 3, 2, 1))

    def test_sylvester_formula_length_and_active_pair_roundtrip(self):
        theta = (13, 13, 11, 5, 5, 3, 1, 1)
        image = haa.sylvester_image(theta)
        self.assertEqual(image, (14, 11, 10, 8, 6, 3))
        self.assertEqual(haa.alternating_sum(image), len(theta))
        for size in range(13):
            strict = set(elo.strict_partitions(size))
            odd = [p for p in haa.research.partitions(size)
                   if all(part % 2 for part in p)]
            images = [haa.sylvester_image(p) for p in odd]
            self.assertEqual(set(images), strict)
            self.assertEqual(len(images), len(set(images)))
            for partition in odd:
                lam, k = haa.active_pair_from_odd(partition)
                self.assertEqual(haa.odd_from_active_pair(lam, k), partition)
                mapped = haa.sylvester_image(partition)
                self.assertEqual(sum(mapped),
                                 2 * sum(lam) + (lam[0] if lam else 0) + k)
                self.assertEqual(haa.alternating_sum(mapped),
                                 (lam[0] if lam else 0) + k)

    def test_three_generating_expansions_and_entry_row_differences(self):
        identity = haa.verify_identity(16)
        self.assertEqual(identity["strict_partition_counts"],
                         [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27])
        self.assertEqual(identity["active_string_entry_counts"],
                         [1, 0, 0, 1, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 5])
        self.assertTrue(identity["entry_count_is_strict_count_difference"])
        self.assertTrue(identity["three_expansions_equal"])
        self.assertEqual(identity["odd_strict_pairs_checked"], 137)
        self.assertEqual(haa.strict_terms(16), haa.odd_terms(16))
        self.assertEqual(haa.strict_terms(16), haa.active_string_terms(16))
        self.assertFalse(identity["target_file_read"])
        self.assertTrue(identity["finite_checks_are_not_general_proof"])

    def test_forced_high_terms_and_odd_order_extension(self):
        for n in range(5, 61):
            row = haa.forced_prefix(n)
            if n % 2:
                self.assertEqual(row["forced_through_depth"], 7)
                self.assertEqual(row["distinct_high_term_positions"], 17)
                self.assertEqual(row["high_path_terms_with_multiplicity"], 19)
                self.assertEqual([r["label"] for r in row["forced_string_sources"]],
                                 ["H", "T3", "T5", "T6", "T7"])
                self.assertEqual([r["even_position_sum_r"]
                                  for r in row["forced_string_sources"]],
                                 [0, 1, 2, 2, 3])
            else:
                self.assertEqual(row["forced_through_depth"], 5)
                self.assertEqual(row["distinct_high_term_positions"], 10)
                self.assertEqual(row["high_path_terms_with_multiplicity"], 10)
            self.assertTrue(row["forced_terms_equal_alternating_sum"])
            self.assertTrue(row["pointwise_path_assignment_is_not_forced_by_parameter_counts"])
            self.assertFalse(row["target_file_read"])

    def test_actual_high_area_path_regression(self):
        regression = self.analysis["path_regression"]
        self.assertEqual(regression["paths_checked"], 66098)
        self.assertEqual(regression["high_area_paths_checked"], 520)
        self.assertEqual([row["n"] for row in regression["orders"]], [5, 6, 7, 8, 9])
        self.assertEqual([row["high_area_paths_checked"] for row in regression["orders"]],
                         [33, 55, 88, 137, 207])
        self.assertTrue(all(row["path_terms_equal_active_string_terms"]
                            for row in regression["orders"]))
        self.assertFalse(regression["target_file_read"])
        self.assertTrue(regression["finite_path_regressions_are_not_general_target_proof"])

    def test_next_layer_sharpness_from_full_feasible_families(self):
        seven = haa.verify_sharpness(7)
        self.assertEqual(seven["matches_alternating_sum_through_depth"], 7)
        self.assertEqual(seven["first_difference_depth"], 8)
        self.assertEqual(seven["first_difference_h_s_feasible_candidate"],
                         [[8, 2, 1, 2], [8, 4, 3, 2]])
        eight = haa.verify_sharpness(8)
        self.assertEqual(eight["matches_alternating_sum_through_depth"], 5)
        self.assertEqual(eight["first_difference_depth"], 6)
        self.assertEqual(eight["first_difference_h_s_feasible_candidate"],
                         [[6, 2, 1, 2], [6, 58, 1, 0]])
        for row in (seven, eight):
            self.assertTrue(row["full_marginals_reverified"])
            self.assertFalse(row["path_level_saturated_chain_realization_claimed"])
            self.assertFalse(row["target_file_read"])

    def test_deterministic_witness_tampering_hash_and_evidence_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertTrue(metadata["exploratory_saved_target_comparison_used"])
        self.assertEqual(metadata["saved_target_direct_computation_orders"], [5, 6])
        self.assertEqual(metadata["saved_target_conditional_completion_orders"], [7, 8, 9])
        self.assertTrue(metadata["general_generating_identity_proved"])
        self.assertFalse(metadata["general_target_high_area_identity_proved"])
        self.assertFalse(metadata["stable_array_target_conjecture_proved"])
        self.assertFalse(metadata["original_problem_solved"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "alternating.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(haa.verify_witness(path)["orders_checked"], [5, 30])
            changed = copy.deepcopy(self.analysis)
            changed["generating_identity"]["active_string_entry_counts"][3] = 0
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(haa.VerificationError):
                haa.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = haa.verify_witness(WITNESS)
        self.assertEqual(summary["orders_checked"], [5, 60])
        self.assertEqual(summary["all_order_forced_path_terms_with_multiplicity"], 560)
        self.assertEqual(summary["additional_odd_order_forced_path_terms_with_multiplicity"], 252)
        self.assertEqual(summary["sharpness_first_differences"], {"7": 8, "8": 6})
        self.assertFalse(summary["general_target_high_area_identity_proved"])

    def test_optimized_mode_and_overwrite_refusal(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/high_area_alternating.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/high_area_alternating.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")


if __name__ == "__main__":
    unittest.main()
