#!/usr/bin/env python3
"""第 64 轮：交错和二分类、面积二无条件前置段与 C002 条件上段。"""

from __future__ import annotations

import ast
import collections
import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from typeb.rowmotion import area_two_conditional_spectrum as ats
from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import high_area_alternating as haa

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/area-two-conditional-spectrum.json"
COMMITTED_HASH = "88f633ed0da03ad9f1a4e999d69b165c880f10066d927291dace615a0af5d869"
MODULE = ROOT / "src/typeb/rowmotion/area_two_conditional_spectrum.py"


def independent_strict_partitions(size):
    """Generate increasing strict compositions, then reverse; independent of the module."""
    if size < 0:
        raise ValueError(size)
    out = []

    def visit(remaining, minimum, prefix):
        if remaining == 0:
            out.append(tuple(reversed(prefix)))
            return
        for part in range(minimum, remaining + 1):
            visit(remaining - part, part + 1, prefix + (part,))

    if size == 0:
        return [()]
    visit(size, 1, ())
    return out


def independent_alpha(partition):
    return sum(partition[0::2]) - sum(partition[1::2])


def independent_double_corner_distribution(n, rule):
    """Directly replay the two correction definitions on two-row deletions."""
    delta = tuple(range(2 * n - 1, 0, -2))
    distribution = collections.Counter()
    exponents = collections.Counter()
    for first in range(1, n + 1):
        for second in range(first + 1, n + 1):
            changed = list(delta)
            for row in (first, second):
                changed[row - 1] = 0 if row == n else changed[row - 1] - 1
            partition = tuple(part for part in changed if part)
            if sum(partition) != n * n - 2:
                raise AssertionError((n, first, second, "size"))
            even_sum = sum(partition[1::2])
            if rule == "simple":
                correction = max(0, partition[0] + even_sum - (2 * n - 1))
            else:
                prefix = 0
                correction = 0
                for index, part in enumerate(partition, 1):
                    prefix += part
                    if index % 2 == 0:
                        correction += min(part, max(0, prefix - (2 * n - 1)))
            defect = even_sum - correction
            statistic = independent_alpha(partition) + 2 * correction
            distribution[defect] += 1
            exponents[statistic] += 1
    return distribution, exponents


class RoundSixtyFourTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = ats.build_analysis(40, 12)

    def test_four_families_explicit_lists_and_independent_enumeration(self):
        expected = {
            0: [], 1: [], 2: [(2,)], 3: [], 4: [(3, 1)], 5: [],
            6: [(4, 2), (3, 2, 1)],
            7: [], 8: [(5, 3), (4, 3, 1)], 9: [],
            10: [(6, 4), (5, 4, 1), (4, 3, 2, 1)],
            11: [], 12: [(7, 5), (6, 5, 1), (5, 4, 2, 1)],
        }
        for size, partitions in expected.items():
            self.assertEqual(ats.alpha_two_partitions_of_size(size), partitions)
        checked = 0
        for size in range(37):
            direct = [partition for partition in independent_strict_partitions(size)
                      if independent_alpha(partition) == 2]
            closed = ats.alpha_two_partitions_of_size(size)
            self.assertEqual(len(direct), len(set(direct)))
            self.assertEqual(set(direct), set(closed), size)
            self.assertEqual(len(direct), len(closed), size)
            if size == 0 or size % 2:
                self.assertEqual(closed, [])
            else:
                k = size // 2
                self.assertEqual(len(closed), (k + 1) // 2)
            checked += len(direct)
        self.assertEqual(checked, 90)
        regression = self.analysis["classification_regression"]
        self.assertTrue(regression["finite_checks_are_not_general_proof"])
        self.assertFalse(regression["target_file_read"])

    def test_closed_count_and_parameter_ranges(self):
        sequence = []
        for k in range(1, 41):
            rows = ats.alpha_two_records(k)
            sequence.append(len(rows))
            self.assertEqual(len(rows), (k + 1) // 2)
            four_part = [row for row in rows if row["family"] == "four_part"]
            self.assertEqual(len(four_part), max(0, (k - 3) // 2))
            for row in four_part:
                a, b = row["parameters"]
                self.assertGreaterEqual(a, b + 2)
                self.assertGreaterEqual(b, 1)
                self.assertEqual(a + b, k - 1)
                self.assertLessEqual(b, (k - 3) // 2)
        self.assertEqual(sequence[:12], [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6])
        self.assertEqual(self.analysis["classification_regression"]["alpha_two_partitions_checked"], 110)

    def test_unconditional_prefix_ranges_and_residual_lower_bounds(self):
        for n in range(2, 25):
            row = ats.unconditional_area_two_certificate(n)
            actual = {term["size_defect_on_double_corner"]: term["multiplicity"]
                      for term in row["forced_terms"]}
            if n < 5:
                expected = {0: 1}
                lower = 1
            elif n % 2:
                expected = {0: 1, 1: 1, 2: 2}
                lower = 3
            else:
                expected = {0: 1, 1: 1}
                lower = 2
            self.assertEqual(actual, expected)
            self.assertEqual(row["remaining_term_count"],
                             n * (n - 1) // 2 - sum(expected.values()))
            self.assertEqual(row["remaining_size_defects_if_any_at_least"], lower)
            self.assertFalse(row["uses_C002"])
            self.assertFalse(row["uses_saved_target_coefficients"])
            self.assertTrue(row["negative_area_two_defects_excluded_by_degree_and_unique_max_area_endpoint"])
            self.assertFalse(row["global_nonnegativity_outside_the_near_full_fibers_claimed"])
            self.assertFalse(row["full_area_two_spectrum_for_general_n_claimed"])
            self.assertTrue(row["aggregate_forcing_does_not_assign_individual_double_corners"])
            if n < 5:
                self.assertIsNone(row["high_area_forcing"])
            else:
                prefix = haa.forced_prefix(n)
                high = {(h, s): count for h, s, count in prefix["forced_high_terms"]}
                self.assertEqual(high[(2, 2)], 1)
                self.assertEqual(high[(4, 2)], 1)
                self.assertEqual(high.get((6, 2), 0), 2 if n % 2 else 0)
                self.assertEqual(row["high_area_forcing"]["forced_through_depth"],
                                 7 if n % 2 else 5)
        self.assertEqual(ats.unconditional_area_two_certificate(2)["remaining_term_count"], 0)
        self.assertEqual(ats.unconditional_area_two_certificate(3)["remaining_term_count"], 2)
        self.assertEqual(ats.unconditional_area_two_certificate(4)["remaining_term_count"], 5)

    def test_conditional_upper_spectrum_and_unconditional_initial_segment(self):
        for n in range(2, 21):
            N = n * n
            base = ats.unconditional_area_two_certificate(n)
            row = ats.conditional_area_two_certificate(n)
            self.assertEqual([term["k"] for term in row["forced_terms"]], list(range(1, n)))
            by_k = {term["k"]: term for term in row["forced_terms"]}
            for k, term in by_k.items():
                direct = [partition for partition in independent_strict_partitions(2 * k)
                          if independent_alpha(partition) == 2]
                self.assertEqual(term["high_area"], N - 2 * k)
                self.assertEqual(term["low_area_after_symmetry"], 2)
                self.assertEqual(term["low_exponent_after_symmetry"], N - 2 * k)
                self.assertEqual(term["size_defect_on_double_corner"], k - 1)
                self.assertEqual(term["multiplicity"], (k + 1) // 2)
                self.assertEqual({tuple(p) for p in term["strict_partitions"]}, set(direct))
                self.assertEqual(1 + (k - 1) // 2, (k + 1) // 2)
            for term in base["forced_terms"]:
                extended = by_k[term["k"]]
                for key in ("high_partition_size", "low_exponent_after_symmetry",
                            "size_defect_on_double_corner", "multiplicity", "strict_partitions"):
                    self.assertEqual(term[key], extended[key], (n, term["k"], key))
            self.assertEqual(row["unconditionally_covered_initial_k_values"],
                             [term["k"] for term in base["forced_terms"]])
            self.assertTrue(row["conditional_initial_segment_agrees_with_unconditional_theorems"])
            self.assertTrue(row["aggregate_forcing_does_not_assign_individual_double_corners"])

    def test_conditional_residual_closed_form_and_even_order_sharpness(self):
        for n in range(2, 41):
            row = ats.conditional_area_two_certificate(n)
            self.assertEqual(row["forced_term_count"], n * n // 4)
            self.assertEqual(row["residual_term_count"], (n - 1) * (n - 1) // 4)
            self.assertEqual(row["forced_term_count"] + row["residual_term_count"],
                             n * (n - 1) // 2)
            self.assertEqual(row["residual_exponents_at_most"], n * n - 2 * n)
            self.assertEqual(row["residual_size_defects_at_least"], n - 1)
            self.assertEqual(row["has_residual_not_determined_by_this_C002_argument"], n >= 3)
            self.assertFalse(row["full_area_two_spectrum_claimed"])
        sharpness = self.analysis["even_order_sharpness"]
        self.assertEqual(sharpness, haa.verify_sharpness(8))
        self.assertEqual(sharpness["first_difference_h_s_feasible_candidate"],
                         [[6, 2, 1, 2], [6, 58, 1, 0]])
        self.assertFalse(sharpness["path_level_saturated_chain_realization_claimed"])
        self.assertFalse(sharpness["target_file_read"])
        self.assertFalse(self.analysis["metadata"]["even_order_h6_forced_by_current_specializations"])
        self.assertFalse(self.analysis["metadata"]["even_order_h6_actual_target_refuted"])

    def test_named_candidates_against_independent_double_corner_replay(self):
        for n in range(2, 11):
            expected = (collections.Counter({0: 1}) if n == 2 else
                        collections.Counter({0: (n - 1) * (n - 2) // 2, 1: n - 1}))
            for rule in ats.RULES:
                direct, direct_exponents = independent_double_corner_distribution(n, rule)
                self.assertEqual(direct, expected)
                for first in range(1, n + 1):
                    for second in range(first + 1, n + 1):
                        delta = list(range(2 * n - 1, 0, -2))
                        for deleted in (first, second):
                            delta[deleted - 1] = 0 if deleted == n else delta[deleted - 1] - 1
                        partition = tuple(part for part in delta if part)
                        defect = sum(partition[1::2]) - bco.correction(n, partition, rule)
                        self.assertEqual(defect, 0 if first > 1 or n == 2 else 1)
                row = ats.named_candidate_area_two_certificate(n, rule)
                self.assertEqual(row["actual_defect_distribution"],
                                 {str(key): direct[key] for key in sorted(direct)})
                self.assertEqual(row["actual_exponent_distribution"],
                                 {str(key): direct_exponents[key]
                                  for key in sorted(direct_exponents, reverse=True)})
                self.assertEqual(row["matches_all_these_conditional_area_two_constraints"], n == 2)
                self.assertTrue(row["this_conditional_comparison_is_not_a_new_global_exclusion_claim"])
                self.assertTrue(row["unconditional_global_exclusion_for_n_at_least_3_was_already_proved"])
                if n == 3:
                    self.assertFalse(row["forced_segment_matches"])
                    self.assertFalse(row["residual_count_matches"])
                if n >= 4:
                    self.assertGreater(direct[0], 1)
                    self.assertGreater(direct[1], 1)
        sixty = ats.named_candidate_area_two_certificate(60, "part_prefix")
        self.assertEqual(sixty["actual_defect_distribution"], {"0": 1711, "1": 59})

    def test_separate_saved_target_audit_and_provenance(self):
        audit = ats.target_audit(9)
        residuals = {row["n"]: dict(row["residual_exponents_after_subtracting_forced"])
                     for row in audit["orders"]}
        self.assertEqual(residuals[2], {})
        self.assertEqual(residuals[3], {3: 1})
        self.assertEqual(residuals[4], {8: 1, 6: 1})
        self.assertEqual(residuals[5], {15: 2, 13: 1, 11: 1})
        self.assertEqual(residuals[6], {24: 2, 22: 2, 20: 1, 18: 1})
        for row in audit["orders"]:
            self.assertTrue(row["residual_count_matches_closed_formula"])
            self.assertTrue(row["residual_exponents_satisfy_upper_bound"])
            if row["n"] >= 7:
                self.assertEqual(row["saved_target_status"], "conditional SL2-string completion")
        self.assertTrue(audit["target_file_read"])
        self.assertTrue(audit["target_used_only_for_finite_audit"])
        self.assertTrue(audit["saved_target_provenance_not_independently_recomputed"])
        self.assertTrue(audit["orders_7_through_9_remain_conditional"])
        self.assertNotIn("target_audit", self.analysis)

    def test_build_and_verifier_cannot_call_target_loader(self):
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        for function_name in ("build_analysis", "verify_witness"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == function_name)
            calls = [node for node in ast.walk(function) if isinstance(node, ast.Call)]
            called_names = {node.func.id for node in calls if isinstance(node.func, ast.Name)}
            called_names |= {node.func.attr for node in calls if isinstance(node.func, ast.Attribute)}
            self.assertNotIn("target_audit", called_names)
            self.assertNotIn("load_targets", called_names)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "isolated.json"
            with mock.patch.object(ats.research, "load_targets",
                                   side_effect=AssertionError("main build read a target")):
                isolated = ats.build_analysis(40, 6)
                path.write_text(json.dumps(isolated, ensure_ascii=False, indent=2) + "\n",
                                encoding="utf-8")
                ats.verify_witness(path)
        self.assertFalse(self.analysis["metadata"]["target_file_read_by_build_or_verify"])
        self.assertFalse(self.analysis["metadata"]["solver_used_by_build_or_verify"])
        self.assertFalse(self.analysis["metadata"]["residual_exponents_determined_for_general_n"])
        self.assertFalse(self.analysis["metadata"]["aggregate_terms_assigned_to_individual_double_corners"])
        self.assertFalse(self.analysis["metadata"]["original_problem_solved"])

    def test_invalid_inputs_and_no_assert_statements(self):
        invalid_calls = [
            lambda: ats.validate_order(1),
            lambda: ats.validate_order(2, 3),
            lambda: ats.alpha_two_records(0),
            lambda: ats.alpha_two_partitions_of_size(-1),
            lambda: ats.strict_partitions_of_size(-1),
            lambda: ats.classification_regression(11),
            lambda: ats.classification_regression(81),
            lambda: ats.unconditional_area_two_certificate(1),
            lambda: ats.conditional_area_two_certificate(1),
            lambda: ats.named_candidate_area_two_certificate(1, "simple"),
            lambda: ats.named_candidate_area_two_certificate(2, "unknown"),
            lambda: ats.target_audit(1),
            lambda: ats.target_audit(10),
            lambda: ats.build_analysis(39, 5),
            lambda: ats.build_analysis(40, 4),
        ]
        for call in invalid_calls:
            with self.assertRaises(ats.VerificationError):
                call()
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))

    def test_committed_hash_deterministic_verification_and_tampering(self):
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = ats.verify_witness(WITNESS)
        self.assertEqual(summary["classification_sizes_checked"], [0, 60])
        self.assertEqual(summary["alpha_two_partitions_checked"], 240)
        self.assertEqual(summary["unconditional_orders_checked"], [2, 40])
        self.assertEqual(summary["even_order_sharpness_first_difference"], [6, 2, 1, 2])
        self.assertFalse(summary["target_audit_in_this_witness"])
        mutations = [
            lambda raw: raw["classification_regression"]["sizes"][6].update(alpha_two_partition_count=1),
            lambda raw: raw["unconditional_area_two_certificates"][3]["forced_terms"][1].update(multiplicity=2),
            lambda raw: raw["conditional_area_two_certificates"][2].update(residual_term_count=0),
            lambda raw: raw["even_order_sharpness"].update(path_level_saturated_chain_realization_claimed=True),
        ]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            for mutate in mutations:
                changed = copy.deepcopy(self.analysis)
                mutate(changed)
                path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                                encoding="utf-8")
                with self.assertRaises(ats.VerificationError):
                    ats.verify_witness(path)

    def test_cli_determinism_optimized_mode_and_overwrite_refusal(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "round64.json"
            command = [sys.executable, "src/typeb/rowmotion/area_two_conditional_spectrum.py",
                       "--max-size", "40", "--max-n", "8", "--output", str(output)]
            first = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, check=False)
            self.assertEqual(first.returncode, 0, first.stderr)
            initial = output.read_bytes()
            second = subprocess.run(command + ["--force"], cwd=ROOT, text=True,
                                    capture_output=True, check=False)
            self.assertEqual(second.returncode, 0, second.stderr)
            self.assertEqual(output.read_bytes(), initial)
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, check=False)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/area_two_conditional_spectrum.py",
             "--verify", str(WITNESS)], cwd=ROOT, text=True, capture_output=True, check=False)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)


if __name__ == "__main__":
    unittest.main()
