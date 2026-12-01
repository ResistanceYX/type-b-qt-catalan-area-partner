#!/usr/bin/env python3
"""第 60 轮（第 61 轮修正）：最长弦反例、边际负回归与删角障碍。"""

from __future__ import annotations

import ast
import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/boundary-correction-obstruction.json"
COMMITTED_HASH = "b1439c4b6a41cf935ef6289dc93e96845d0c41d96f06e6a646a149f788f533c1"
MODULE = ROOT / "src/typeb/rowmotion/boundary_correction_obstruction.py"


class RoundSixtyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = bco.build_analysis(9)
        cls.audit = bco.target_audit(6, ROOT / "data/polynomials.json")

    def test_correction_bounds_high_invariance_and_zero_area_endpoint(self):
        for n in range(1, 9):
            delta = gsp.staircase(n)
            full_even_sum = haa.odd_even_sums(delta)[1]
            self.assertEqual(full_even_sum, n * (n - 1) // 2)
            for partition in gsp.fitted_strict_partitions(n):
                even_sum = haa.odd_even_sums(partition)[1]
                for rule in bco.RULES:
                    c = bco.correction(n, partition, rule)
                    statistic = bco.corrected_statistic(n, partition, rule)
                    self.assertGreaterEqual(c, 0)
                    self.assertLessEqual(c, even_sum)
                    self.assertEqual(statistic, sum(partition) - 2 * (even_sum - c))
                    self.assertEqual(statistic % 2, sum(partition) % 2)
                    if sum(partition) < 2 * n:
                        self.assertEqual(c, 0)
                        self.assertEqual(statistic, haa.alternating_sum(partition))
            for rule in bco.RULES:
                self.assertEqual(bco.correction(n, delta, rule), full_even_sum)
                self.assertEqual(bco.corrected_statistic(n, delta, rule), n * n)
                self.assertEqual(bco.corrected_statistic(n, (), rule), 0)

    def test_near_full_classification_and_exact_penultimate_coefficient(self):
        regression = self.analysis["near_full_regression"]
        self.assertEqual([row["near_full_partitions_checked"]
                          for row in regression["orders"]], list(range(1, 10)))
        self.assertTrue(all(row["closed_corner_family_equals_independent_enumeration"]
                            for row in regression["orders"]))
        for n in range(2, 17):
            near = bco.near_full_partitions(n)
            self.assertEqual(len(near), n)
            self.assertEqual(len({partition for _, partition, _ in near}), n)
            self.assertTrue(all(sum(partition) == n * n - 1
                                for _, partition, _ in near))
            self.assertEqual(bco.conditional_area_one_exponents(n),
                             [n * n - 1 - 2 * j for j in range(n)])
            for rule in bco.RULES:
                certificate = bco.marginal_certificate(n, rule)
                self.assertEqual(certificate["coefficient_at_N"], 1)
                self.assertEqual(certificate["coefficient_at_N_minus_1"], n - 1)
                self.assertEqual(
                    certificate["required_target_coefficient_at_area_1_exponent_N_minus_1"], 1
                )
                self.assertEqual(certificate["is_global_partner_counterexample"], n >= 3)
                self.assertIn("unique longest SL2-string", certificate["obstruction_source"])
                self.assertFalse(certificate["proof_uses_C002"])
                self.assertFalse(certificate["proof_uses_Gaussian_second_exponent_marginal"])
                rows = certificate["near_full_rows"]
                self.assertFalse(rows[0]["saturates_to_N_minus_1"])
                self.assertLessEqual(rows[0]["statistic"], n * n - 3)
                self.assertTrue(all(row["saturates_to_N_minus_1"] for row in rows[1:]))
                self.assertTrue(all(row["statistic"] == n * n - 1 for row in rows[1:]))
                self.assertFalse(certificate["proof_uses_saved_target_coefficients"])

    def test_two_explicit_path_families_replay_the_general_obstruction(self):
        one = bco.longest_string_certificate(1)
        self.assertEqual(one["forced_high_area_terms"], [[1, 0, 1], [0, 1, 1]])
        self.assertEqual(one["forced_low_area_terms_after_symmetry"],
                         [[0, 1, 1], [1, 0, 1]])
        for n in range(3, 21):
            pair = bco.explicit_witness_pair(n)
            A, B = pair["paths"]
            self.assertEqual(A["word"], "NE" * (n - 1) + "NN")
            self.assertEqual(B["word"], "NE" * (n - 2) + "NNEE")
            self.assertNotEqual(A["word"], B["word"])
            for row in (A, B):
                self.assertEqual(row["area"], 1)
                self.assertEqual(row["part_prefix_statistic"], n * n - 1)
                self.assertEqual(row["simple_statistic"], n * n - 1)
                self.assertEqual(gsp.root_filter_partition(n, row["word"]),
                                 tuple(row["partition"]))
            longest = bco.longest_string_certificate(n)
            self.assertEqual(longest["unique_longest_string_length"], n * n + 1)
            self.assertEqual(longest["forced_high_area_terms"][:3],
                             [[n * n - h, h, 1] for h in range(3)])
            self.assertEqual(longest["forced_low_area_terms_after_symmetry"][1],
                             [1, n * n - 1, 1])
            self.assertFalse(longest["uses_Gaussian_second_exponent_marginal"])
            self.assertFalse(longest["uses_C002"])
        three = bco.explicit_witness_pair(3)["paths"]
        self.assertEqual([row["word"] for row in three], ["NENENN", "NENNEE"])
        self.assertEqual([row["partition"] for row in three], [[5, 3], [5, 2, 1]])

    def test_full_marginal_regression_and_round61_N_minus_2_promotion(self):
        rows = self.analysis["marginal_regression"]["orders"]
        self.assertEqual([row["n"] for row in rows], list(range(2, 10)))
        for rule in bco.RULES:
            self.assertEqual([row[rule]["coefficient_at_N"] for row in rows], [1] * 8)
            self.assertEqual([row[rule]["coefficient_at_N_minus_1"] for row in rows],
                             list(range(1, 9)))
            self.assertEqual([row[rule]["coefficient_at_N_minus_2"] for row in rows],
                             [1, 1, 3, 6, 10, 15, 21, 28])
            self.assertTrue(all(row[rule]["coefficient_at_N_minus_2_is_finite_observation_only"]
                                for row in rows))
        self.assertFalse(self.analysis["marginal_regression"]
                         ["N_minus_2_patterns_promoted_to_general_formulas_in_round60"])
        self.assertTrue(self.analysis["marginal_regression"]
                        ["N_minus_2_patterns_promoted_to_general_formulas_in_round61"])
        self.assertFalse(self.analysis["summary"]["finite_N_minus_2_pattern_proved_in_round60"])
        self.assertTrue(self.analysis["summary"]["N_minus_2_pattern_proved_in_round61"])
        self.assertFalse(self.analysis["marginal_regression"]["target_file_read"])

    def test_conditional_nonnegative_additive_cell_weight_obstruction(self):
        for n in range(2, 61):
            row = bco.additive_corner_obstruction(n)
            full = n * (n - 1) // 2
            self.assertEqual(row["full_staircase_correction_forced_by_zero_area_endpoint"], full)
            self.assertEqual(row["conditional_defect_multiset"], list(range(n)))
            self.assertEqual(row["required_corner_weight_sum"], full + n // 2)
            self.assertEqual(row["surplus_over_full_sum"], n // 2)
            self.assertTrue(row["is_contradiction"])
            self.assertTrue(row["assumes_C002_and_qt_symmetry"])
            self.assertTrue(row["excludes_only_fixed_nonnegative_additive_cell_weight_corrections"])
            self.assertTrue(row["does_not_disprove_C002_or_exclude_nonadditive_statistics"])
        three = bco.additive_corner_obstruction(3)
        self.assertEqual(three["conditional_area_one_exponents"], [8, 6, 4])
        self.assertEqual(three["full_staircase_correction_forced_by_zero_area_endpoint"], 3)
        self.assertEqual(three["required_corner_weight_sum"], 4)

    def test_saved_target_audit_is_finite_and_separate(self):
        self.assertTrue(self.audit["target_file_read"])
        self.assertTrue(self.audit["target_used_only_for_finite_candidate_audit"])
        self.assertTrue(self.audit["arbitrary_order_longest_string_obstruction_does_not_use_this_audit"])
        self.assertTrue(self.audit["n2_negative_control_proves_target_t_marginal_is_not_Gaussian"])
        rows = self.audit["orders"]
        two = rows[1]
        self.assertEqual(two["target_second_exponent_marginal"], [1, 2, 1, 1, 1])
        self.assertEqual(two["Gaussian_binomial_coefficients"], [1, 1, 2, 1, 1])
        self.assertFalse(two["target_marginal_equals_Gaussian_binomial"])
        self.assertEqual(two["part_prefix"]["different_positions_from_saved_target"], 0)
        self.assertEqual(two["simple"]["different_positions_from_saved_target"], 0)
        self.assertEqual([row["part_prefix"]["different_positions_from_saved_target"]
                          for row in rows], [0, 0, 4, 27, 90, 213])
        self.assertEqual([row["simple"]["different_positions_from_saved_target"]
                          for row in rows], [0, 0, 4, 27, 87, 208])
        self.assertTrue(self.audit["saved_target_provenance_not_independently_recomputed"])
        self.assertFalse(self.analysis["metadata"]["target_file_read_by_build_or_verify"])
        self.assertFalse(self.analysis["summary"]["target_audit_in_this_witness"])

    def test_invalid_inputs_and_explicit_checks_survive_as_code(self):
        invalid_calls = [
            lambda: bco.correction(2, (2, 1), "unknown"),
            lambda: bco.prefix_correction(2, (4,)),
            lambda: bco.simple_correction(2, (2, 2)),
            lambda: bco.near_full_partitions(0),
            lambda: bco.marginal_certificate(1, "simple"),
            lambda: bco.explicit_witness_pair(2),
            lambda: bco.additive_corner_obstruction(1),
            lambda: bco.build_analysis(10),
        ]
        for call in invalid_calls:
            with self.assertRaises((bco.VerificationError, haa.VerificationError)):
                call()
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))

    def test_deterministic_witness_tampering_hash_and_evidence_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertFalse(metadata["solver_used_by_build_or_verify"])
        self.assertTrue(metadata["former_Gaussian_second_exponent_marginal_argument_withdrawn"])
        self.assertTrue(metadata["current_obstruction_uses_unique_longest_string_and_symmetry"])
        self.assertTrue(metadata["exact_penultimate_coefficient_for_named_candidates_proved"])
        self.assertTrue(metadata["named_candidates_rejected_for_every_n_at_least_3"])
        self.assertFalse(metadata["named_candidate_rejection_assumes_C002"])
        self.assertTrue(metadata["conditional_additive_cell_obstruction_proved"])
        self.assertTrue(metadata["conditional_obstruction_assumes_C002_and_symmetry"])
        self.assertFalse(metadata["other_full_partition_statistics_excluded"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["original_problem_solved"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "boundary.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            summary = bco.verify_witness(path)
            self.assertEqual(summary["general_coefficient_at_N_minus_1"],
                             "n-1 for every n>=2")
            changed = copy.deepcopy(self.analysis)
            changed["marginal_certificates"][0]["coefficient_at_N_minus_1"] = 99
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(bco.VerificationError):
                bco.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = bco.verify_witness(WITNESS)
        self.assertEqual(summary["general_obstruction_begins_at_n"], 3)
        self.assertFalse(summary["natural_area_partner_found"])
        self.assertFalse(summary["original_problem_solved"])

    def test_optimized_mode_overwrite_refusal_and_target_audit_separation(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/boundary_correction_obstruction.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/boundary_correction_obstruction.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")
        self.assertFalse(self.analysis["metadata"]["target_file_read_by_build_or_verify"])
        self.assertTrue(self.audit["target_file_read"])


if __name__ == "__main__":
    unittest.main()
