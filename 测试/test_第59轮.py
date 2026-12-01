#!/usr/bin/env python3
"""第 59 轮：全路径互异分拆坐标、原始交错和障碍与条件角区。"""

from __future__ import annotations

import ast
import collections
import copy
import hashlib
import json
import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa
from typeb.rowmotion import high_area_tail_chains as hatc


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/global-strict-partition.json"
COMMITTED_HASH = "634b35c264a4e5e73d09f5e92c7be1294af438d981c0f89975468f3ddc1f7c65"
MODULE = ROOT / "src/typeb/rowmotion/global_strict_partition.py"


class RoundFiftyNineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = gsp.build_analysis(9)
        cls.audit = gsp.target_audit(6, ROOT / "data/polynomials.json")

    def test_staircase_generation_and_representative_coordinates(self):
        for n in range(1, 8):
            delta = gsp.staircase(n)
            self.assertEqual(delta, tuple(range(2 * n - 1, 0, -2)))
            self.assertEqual(sum(delta), n * n)
            self.assertEqual(haa.alternating_sum(delta), n)
            partitions = gsp.fitted_strict_partitions(n)
            self.assertEqual(len(partitions), math.comb(2 * n, n))
            self.assertIn((), partitions)
            self.assertIn(delta, partitions)
            for partition in partitions:
                self.assertTrue(elo.shifted_cells(partition) <= gsp.transformed_triangle(n))
        expected_two = {
            "NNNN": (),
            "NNNE": (1,),
            "NNEN": (2,),
            "NNEE": (2, 1),
            "NENN": (3,),
            "NENE": (3, 1),
        }
        self.assertEqual({word for word in research.enumerate_paths(2)}, set(expected_two))
        for word, partition in expected_two.items():
            self.assertEqual(gsp.root_filter_partition(2, word), partition)
            self.assertEqual(research.area(word), 4 - sum(partition))
            self.assertEqual(gsp.path_from_partition(2, partition), word)

    def test_full_two_sided_path_partition_regression(self):
        regression = self.analysis["path_regression"]
        self.assertEqual(regression["paths_checked"], 66196)
        self.assertEqual(regression["fitted_strict_partitions_checked"], 66196)
        self.assertEqual(regression["high_area_paths_checked"], 556)
        self.assertEqual([row["paths_checked"] for row in regression["orders"]],
                         [2, 6, 20, 70, 252, 924, 3432, 12870, 48620])
        self.assertEqual([row["high_area_paths_checked"] for row in regression["orders"]],
                         [2, 5, 10, 19, 33, 55, 88, 137, 207])
        for row in regression["orders"]:
            self.assertEqual(row["paths_checked"], row["expected_central_binomial"])
            self.assertEqual(row["paths_checked"], row["fitted_strict_partitions_checked"])
            self.assertTrue(row["all_path_labels_unique"])
            self.assertTrue(row["all_fitted_partitions_reached"])
            self.assertTrue(row["all_inverse_words_match_independent_path_enumeration"])
            self.assertTrue(row["area_equals_n_squared_minus_partition_size"])
        self.assertFalse(regression["target_file_read"])
        self.assertTrue(regression["finite_checks_are_not_general_proof"])

    def test_inverse_words_variable_north_count_and_old_high_interfaces(self):
        for n in range(1, 7):
            north_counts = set()
            for partition in gsp.fitted_strict_partitions(n):
                word = gsp.path_from_partition(n, partition)
                self.assertEqual(gsp.root_filter_partition(n, word), partition)
                self.assertEqual(research.area(word), n * n - sum(partition))
                self.assertEqual(gsp.word_from_ideal(n, research.path_cells(word)), word)
                north_counts.add(word.count("N"))
                if n >= 5 and sum(partition) < 2 * n:
                    self.assertEqual(elo.root_filter_partition(n, word), partition)
                    self.assertEqual(hatc.path_from_partition(n, partition), word)
            self.assertGreater(len(north_counts), 1)
            self.assertEqual(gsp.path_from_partition(n, ()), "N" * (2 * n))
            self.assertEqual(gsp.path_from_partition(n, gsp.staircase(n)), "NE" * n)

    def test_raw_alternating_sum_zero_area_obstruction_for_every_order(self):
        for n in range(1, 61):
            row = gsp.zero_area_record(n)
            self.assertEqual(row["partition"], list(gsp.staircase(n)))
            self.assertEqual(row["alternating_sum"], n)
            self.assertEqual(row["required_second_exponent_by_longest_string_and_symmetry"], n * n)
            self.assertEqual(row["is_counterexample"], n >= 2)
        candidate = gsp.alternating_candidate(2)
        target = research.load_targets(ROOT / "data/polynomials.json")[2]
        self.assertEqual(candidate[(0, 2)], 1)
        self.assertEqual(candidate[(0, 4)], 0)
        self.assertEqual(target[(0, 4)], 1)
        self.assertEqual(sum(candidate.values()), 6)

    def test_conditional_corner_formula_and_literal_complement_size_obstruction(self):
        for n in range(2, 11):
            row = gsp.complement_obstruction(n)
            self.assertEqual(row["high_partition"], [2, 1])
            self.assertEqual((row["depth"], row["alternating_sum"]), (3, 1))
            self.assertEqual(row["literal_complement_size"], n * n - 3)
            self.assertEqual(row["required_global_partition_size_under_C002_and_symmetry"], n * n - 1)
            self.assertTrue(row["sizes_differ"])
            self.assertTrue(row["conditional_on_C002"])
            self.assertFalse(row["excludes_non_size_preserving_or_more_general_involutions"])
            corner = gsp.conditional_corner_terms(n)
            self.assertEqual(sum(corner.values()),
                             sum(elo.distinct_partition_counts(2 * n - 1)))
            for (area, second), coefficient in corner.items():
                self.assertGreater(coefficient, 0)
                self.assertLess(area, 2 * n)
                self.assertGreater(second, n * n - 2 * n)
        for row in self.audit["orders"]:
            self.assertTrue(row["conditional_corner_formula_matches_saved_corner"])
            self.assertTrue(row["whole_low_area_strip_is_not_forced_by_high_terms"])

    def test_saved_target_audit_and_three_order_information_collision(self):
        self.assertTrue(self.audit["target_file_read"])
        self.assertTrue(self.audit["target_used_only_for_finite_audit"])
        self.assertEqual([row["different_positions_from_saved_target"]
                          for row in self.audit["orders"]], [0, 2, 11, 42, 114, 251])
        self.assertEqual([row["candidate_zero_area_exponent"] for row in self.audit["orders"]],
                         [1, 2, 3, 4, 5, 6])
        self.assertEqual([row["saved_target_zero_area_exponent"] for row in self.audit["orders"]],
                         [1, 4, 9, 16, 25, 36])
        collision = self.audit["three_order_low_information_collision"]
        self.assertEqual([row["area"] for row in collision["paths"]], [1, 1, 1])
        self.assertEqual([row["partition"] for row in collision["paths"]],
                         [[4, 3, 1], [5, 3], [5, 2, 1]])
        self.assertEqual([row["alternating_sum"] for row in collision["paths"]], [2, 2, 4])
        self.assertEqual(collision["saved_target_second_exponents_at_area_one"], [4, 6, 8])
        self.assertTrue(collision["any_function_of_only_area_and_alternating_sum_has_at_most_two_values"])
        self.assertTrue(collision["saved_target_has_three_distinct_values"])
        self.assertTrue(self.audit["finite_audit_is_not_an_arbitrary_order_distribution_theorem"])

    def test_invalid_inputs_and_explicit_checks_survive_as_code(self):
        invalid_calls = [
            lambda: gsp.fitted_strict_partitions(0),
            lambda: gsp.root_filter_partition(2, "ENEN"),
            lambda: gsp.root_filter_partition(2, "NNN"),
            lambda: gsp.root_filter_partition(2, "NNNX"),
            lambda: gsp.path_from_partition(2, (4,)),
            lambda: gsp.path_from_partition(2, (2, 2)),
            lambda: gsp.word_from_ideal(2, set()),
            lambda: gsp.complement_obstruction(2, (4,)),
            lambda: gsp.zero_area_record(True),
        ]
        for call in invalid_calls:
            with self.assertRaises((gsp.VerificationError, haa.VerificationError)):
                call()
        self.assertFalse(gsp.component_ideal_closed(frozenset({(1, 1)}), 2))
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))

    def test_deterministic_witness_tampering_hash_and_evidence_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertFalse(metadata["solver_used_by_build_or_verify"])
        self.assertTrue(metadata["global_root_filter_strict_partition_bijection_proved"])
        self.assertTrue(metadata["global_area_formula_proved"])
        self.assertFalse(metadata["raw_alternating_sum_is_global_partner"])
        self.assertTrue(metadata["raw_alternating_zero_area_obstruction_for_every_n_at_least_2"])
        self.assertFalse(metadata["conditional_corner_formula_is_unconditional_target_theorem"])
        self.assertTrue(metadata["literal_complement_obstruction_conditional_on_C002"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["original_problem_solved"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "global-strict.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(gsp.verify_witness(path)["paths_checked"], 66196)
            changed = copy.deepcopy(self.analysis)
            changed["zero_area_records"][1]["alternating_sum"] = 4
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(gsp.VerificationError):
                gsp.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = gsp.verify_witness(WITNESS)
        self.assertEqual(summary["paths_checked"], 66196)
        self.assertEqual(summary["fitted_strict_partitions_checked"], 66196)
        self.assertFalse(summary["target_audit_in_this_witness"])
        self.assertFalse(summary["natural_area_partner_found"])

    def test_optimized_mode_overwrite_refusal_and_target_audit_separation(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/global_strict_partition.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/global_strict_partition.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertTrue(self.audit["target_file_read"])


if __name__ == "__main__":
    unittest.main()
