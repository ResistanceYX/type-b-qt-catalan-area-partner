#!/usr/bin/env python3
"""第 61 轮：双删角精确分类、第二系数与最长弦负回归。"""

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

from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import double_corner_coefficient as dcc
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/double-corner-coefficient.json"
COMMITTED_HASH = "40dabeee969893267e5f0d242d8d9910e29a4a5c08a7add72eaad4e45ebf343c"
MODULE = ROOT / "src/typeb/rowmotion/double_corner_coefficient.py"


class RoundSixtyOneTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = dcc.build_analysis(9)
        cls.audit = dcc.target_audit(6, ROOT / "data/polynomials.json")

    def test_double_corner_classification_and_shifted_cells(self):
        for n in range(2, 31):
            rows = dcc.double_corner_partitions(n)
            self.assertEqual(len(rows), n * (n - 1) // 2)
            self.assertEqual([(r[0], r[1]) for r in rows],
                             [(i, j) for i in range(1, n + 1)
                              for j in range(i + 1, n + 1)])
            self.assertEqual(len({r[2] for r in rows}), len(rows))
            delta_cells = elo.shifted_cells(gsp.staircase(n))
            for first, second, partition, cells in rows:
                self.assertLess(first, second)
                self.assertEqual(sum(partition), n * n - 2)
                self.assertTrue(elo.shifted_cells(partition) <= delta_cells)
                self.assertEqual(delta_cells - elo.shifted_cells(partition), set(cells))
                haa.validate_partition(partition, strict=True)
        regression = self.analysis["double_corner_regression"]
        self.assertEqual([r["size_N_minus_2_partitions_checked"] for r in regression["orders"]],
                         [1, 3, 6, 10, 15, 21, 28, 36])
        self.assertTrue(all(r["closed_double_corner_family_equals_independent_enumeration"]
                            for r in regression["orders"]))
        self.assertFalse(regression["target_file_read"])

    def test_exact_second_coefficient_and_initial_row_cases(self):
        for n in range(2, 31):
            expected = 1 if n == 2 else (n - 1) * (n - 2) // 2
            self.assertEqual(dcc.expected_second_coefficient(n), expected)
            for rule in dcc.RULES:
                certificate = dcc.second_coefficient_certificate(n, rule)
                self.assertEqual(certificate["coefficient_at_N_minus_2"], expected)
                self.assertEqual(certificate["double_corner_partitions"], n * (n - 1) // 2)
                self.assertFalse(certificate["proof_uses_C002"])
                self.assertFalse(certificate["proof_uses_saved_target_coefficients"])
                self.assertFalse(certificate["proof_uses_Gaussian_second_exponent_marginal"])
                for row in certificate["rows"]:
                    first = row["deleted_rows_one_based"][0]
                    if first > 1 or n == 2:
                        self.assertEqual(row["defect"], 0)
                        self.assertEqual(row["statistic"], n * n - 2)
                    else:
                        self.assertEqual(row["defect"], 1)
                        self.assertEqual(row["statistic"], n * n - 4)
        two = dcc.second_coefficient_certificate(2, "simple")
        self.assertEqual(two["rows"][0]["partition"], [2])
        self.assertEqual(two["rows"][0]["correction"], 0)
        self.assertEqual(two["rows"][0]["statistic"], 2)

    def test_longest_string_forces_target_coefficient_without_C002(self):
        for n in range(2, 31):
            longest = bco.longest_string_certificate(n)
            self.assertEqual(longest["forced_high_area_terms"][2], [n * n - 2, 2, 1])
            self.assertEqual(longest["forced_low_area_terms_after_symmetry"][2],
                             [2, n * n - 2, 1])
            self.assertFalse(longest["uses_C002"])
            self.assertFalse(longest["uses_Gaussian_second_exponent_marginal"])
            for rule in dcc.RULES:
                certificate = dcc.second_coefficient_certificate(n, rule)
                self.assertEqual(
                    certificate["required_target_coefficient_at_area_2_exponent_N_minus_2"], 1
                )
                self.assertEqual(certificate["is_independent_second_layer_counterexample"], n >= 4)
                self.assertEqual(certificate["first_layer_obstruction_already_applies"], n >= 3)

    def test_full_marginal_regression_replays_proved_sequence(self):
        expected = [1, 1, 3, 6, 10, 15, 21, 28]
        self.assertEqual(self.analysis["summary"]["candidate_coefficients_n2_through_n9"], expected)
        for rule in dcc.RULES:
            self.assertEqual([r[rule]["coefficient_at_N_minus_2"]
                              for r in self.analysis["double_corner_regression"]["orders"]],
                             expected)
            self.assertTrue(all(r[rule]["matches_arbitrary_order_certificate"]
                                for r in self.analysis["double_corner_regression"]["orders"]))
        self.assertTrue(self.analysis["metadata"]["second_coefficient_formula_proved"])
        self.assertFalse(self.analysis["metadata"]["uses_Gaussian_second_exponent_marginal"])

    def test_saved_target_audit_is_separate_and_has_negative_controls(self):
        self.assertTrue(self.audit["target_file_read"])
        self.assertTrue(self.audit["target_used_only_for_finite_post_proof_audit"])
        self.assertTrue(self.audit["arbitrary_order_proof_does_not_use_this_audit"])
        self.assertTrue(self.audit["saved_target_provenance_not_independently_recomputed"])
        for row in self.audit["orders"]:
            n = row["n"]
            self.assertEqual(row["target_high_area_N_minus_2_exponent_2"], 1)
            self.assertEqual(row["target_area_2_exponent_N_minus_2"], 1)
            for rule in dcc.RULES:
                candidate = row[rule]
                self.assertEqual(candidate["candidate_area_2_exponent_N_minus_2"],
                                 dcc.expected_second_coefficient(n))
                self.assertEqual(candidate["differs_from_saved_target_at_this_position"], n >= 4)
        old_audit = bco.target_audit(2, ROOT / "data/polynomials.json")
        two = old_audit["orders"][1]
        self.assertEqual(two["target_second_exponent_marginal"], [1, 2, 1, 1, 1])
        self.assertEqual(two["Gaussian_binomial_coefficients"], [1, 1, 2, 1, 1])
        self.assertFalse(two["target_marginal_equals_Gaussian_binomial"])
        self.assertEqual(two["part_prefix"]["different_positions_from_saved_target"], 0)
        self.assertEqual(two["simple"]["different_positions_from_saved_target"], 0)
        self.assertFalse(self.analysis["metadata"]["target_file_read_by_build_or_verify"])

    def test_invalid_inputs_and_explicit_checks_survive_as_code(self):
        invalid_calls = [
            lambda: dcc.double_corner_partitions(1),
            lambda: dcc.expected_second_coefficient(1),
            lambda: dcc.second_coefficient_certificate(2, "unknown"),
            lambda: dcc.second_coefficient_certificate(1, "simple"),
            lambda: dcc.double_corner_regression(10),
            lambda: dcc.target_audit(7),
            lambda: dcc.build_analysis(10),
        ]
        for call in invalid_calls:
            with self.assertRaises(bco.VerificationError):
                call()
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))

    def test_deterministic_witness_tampering_hash_and_evidence_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertFalse(metadata["solver_used_by_build_or_verify"])
        self.assertTrue(metadata["double_corner_classification_proved"])
        self.assertTrue(metadata["second_coefficient_formula_proved"])
        self.assertEqual(metadata["independent_second_layer_obstruction_begins_at_n"], 4)
        self.assertFalse(metadata["uses_C002"])
        self.assertFalse(metadata["other_nonlocal_statistics_excluded"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["original_problem_solved"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "double.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            summary = dcc.verify_witness(path)
            self.assertEqual(summary["required_target_coefficient"], 1)
            changed = copy.deepcopy(self.analysis)
            changed["second_coefficient_certificates"][0]["coefficient_at_N_minus_2"] = 99
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(bco.VerificationError):
                dcc.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = dcc.verify_witness(WITNESS)
        self.assertEqual(summary["independent_second_layer_obstruction_begins_at_n"], 4)
        self.assertFalse(summary["former_Gaussian_t_marginal_argument_used"])
        self.assertFalse(summary["original_problem_solved"])

    def test_optimized_mode_overwrite_refusal_and_target_separation(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/double_corner_coefficient.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/double_corner_coefficient.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")
        self.assertFalse(self.analysis["summary"]["target_audit_in_this_witness"])
        self.assertTrue(self.audit["target_file_read"])


if __name__ == "__main__":
    unittest.main()
