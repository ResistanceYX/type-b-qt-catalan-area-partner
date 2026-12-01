#!/usr/bin/env python3
"""第 65 轮：固定交错和切片、低面积角区与整数尺寸亏量传播。"""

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

from typeb.rowmotion import fixed_alpha_low_area as fal
from typeb.rowmotion import high_area_alternating as haa

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/fixed-alpha-low-area.json"
COMMITTED_HASH = "3962a21a6f550f935caf8b41859dc52c029c3fa4eb0c0dfebfc36318d45e29d7"
MODULE = ROOT / "src/typeb/rowmotion/fixed_alpha_low_area.py"


def independent_strict_partitions(size):
    """Increasing strict compositions, reversed; independent of both modules."""
    if size == 0:
        return [()]
    out = []

    def visit(remaining, minimum, prefix):
        if remaining == 0:
            out.append(tuple(reversed(prefix)))
            return
        for part in range(minimum, remaining + 1):
            visit(remaining - part, part + 1, prefix + (part,))

    visit(size, 1, ())
    return out


def independent_alpha(partition):
    return sum(partition[0::2]) - sum(partition[1::2])


def independent_bounded_part_count(max_part, size):
    """Direct nonincreasing partitions with every part bounded by max_part."""
    out = [0]

    def visit(remaining, upper):
        if remaining == 0:
            out[0] += 1
            return
        for part in range(min(remaining, upper), 0, -1):
            visit(remaining - part, part)

    if size == 0:
        return 1
    if max_part == 0:
        return 0
    visit(size, max_part)
    return out[0]


def independent_fitting_partitions(n):
    """All strict partitions fitting delta_n, generated without the row DP."""
    delta = tuple(range(2 * n - 1, 0, -2))
    out = []

    def visit(row, previous, prefix):
        out.append(tuple(prefix))
        if row == n:
            return
        upper = min(delta[row], previous - 1)
        for part in range(upper, 0, -1):
            visit(row + 1, part, prefix + (part,))

    visit(0, 2 * n, ())
    return out


def independent_low_area_counts(n):
    counts = collections.Counter()
    for partition in independent_fitting_partitions(n):
        counts[n * n - sum(partition)] += 1
    return counts


def independent_conditional_angle(n):
    """Enumerate strict partitions of size h<2n and symmetrize their terms."""
    N = n * n
    angle = collections.Counter()
    for h in range(2 * n):
        for partition in independent_strict_partitions(h):
            angle[independent_alpha(partition), N - h] += 1
    return angle


def independent_bounded_odd_partitions(size):
    """All odd-part ordinary partitions, with an independent recursive generator."""
    if size == 0:
        return [()]
    out = []

    def visit(remaining, upper, prefix):
        if remaining == 0:
            out.append(prefix)
            return
        largest_odd = min(remaining, upper)
        if largest_odd % 2 == 0:
            largest_odd -= 1
        for part in range(largest_odd, 0, -2):
            visit(remaining - part, part, prefix + (part,))

    visit(size, size, ())
    return out


class RoundSixtyFiveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = fal.build_analysis(24, 8, 6)

    def test_fixed_alpha_product_against_two_independent_enumerators(self):
        observed = collections.Counter()
        for size in range(31):
            for partition in independent_strict_partitions(size):
                alpha = independent_alpha(partition)
                even_sum = sum(partition[1::2])
                self.assertEqual(size, alpha + 2 * even_sum)
                observed[alpha, even_sum] += 1
        for alpha in range(13):
            for even_sum in range(13):
                expected = independent_bounded_part_count(alpha, even_sum)
                self.assertEqual(fal.fixed_alpha_count(alpha, even_sum), expected,
                                 (alpha, even_sum))
                if alpha + 2 * even_sum <= 30:
                    self.assertEqual(observed[alpha, even_sum], expected,
                                     (alpha, even_sum))
        self.assertEqual([fal.fixed_alpha_count(2, r) for r in range(12)],
                         [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6])
        self.assertEqual([fal.fixed_alpha_count(3, r) for r in range(8)],
                         [1, 1, 2, 3, 4, 5, 7, 8])
        self.assertEqual([fal.fixed_alpha_count(0, r) for r in range(5)],
                         [1, 0, 0, 0, 0])
        regression = self.analysis["fixed_alpha_regression"]
        self.assertTrue(regression["alpha_two_recovered"])
        self.assertTrue(regression["finite_checks_are_not_general_proof"])
        self.assertFalse(regression["target_file_read"])

    def test_sylvester_slice_and_active_pair_coordinates(self):
        checked = 0
        for size in range(25):
            for ordinary in independent_bounded_odd_partitions(size):
                image = haa.sylvester_image(ordinary)
                lam, k = haa.active_pair_from_odd(ordinary)
                alpha = independent_alpha(image)
                largest = lam[0] if lam else 0
                self.assertEqual(alpha, len(ordinary))
                self.assertEqual(alpha, largest + k)
                self.assertEqual(sum(lam), sum(image[1::2]))
                self.assertLessEqual(largest, alpha)
                self.assertEqual(k, alpha - largest)
                checked += 1
        self.assertEqual(checked, 762)

    def test_row_dp_against_independent_fitting_partitions(self):
        for n in range(2, 8):
            direct = independent_low_area_counts(n)
            computed = fal.low_area_fiber_counts(n)
            self.assertEqual(len(computed), 2 * n)
            for area in range(2 * n):
                self.assertEqual(computed[area], direct[area], (n, area))
            self.assertEqual(computed[0], 1)
            self.assertEqual(computed[1], n)
            self.assertEqual(computed[2], n * (n - 1) // 2)
        self.assertEqual(fal.low_area_fiber_counts(3)[:5], (1, 3, 3, 3, 3))
        self.assertEqual(fal.low_area_fiber_counts(5)[:6], (1, 5, 10, 14, 18, 19))
        self.assertTrue(self.analysis["path_fiber_regression"]["target_file_read"] is False)

    def test_unconditional_fixed_alpha_prefix_tables(self):
        five = fal.unconditional_low_area_certificate(5)
        self.assertEqual(five["proved_high_depth"], 7)
        expected_five = {
            0: {0: 1},
            1: {0: 1, 1: 1, 2: 1, 3: 1},
            2: {0: 1, 1: 1, 2: 2},
            3: {0: 1, 1: 1, 2: 2},
            4: {0: 1, 1: 1},
            5: {0: 1, 1: 1},
            6: {0: 1},
            7: {0: 1},
        }
        for row in five["areas"]:
            actual = {term["r"]: term["multiplicity"] for term in row["forced_terms"]}
            self.assertEqual(actual, expected_five[row["area"]])
            for term in row["forced_terms"]:
                self.assertEqual(term["high_partition_size"], row["area"] + 2 * term["r"])
                self.assertEqual(term["low_exponent_after_symmetry"],
                                 25 - row["area"] - 2 * term["r"])
        six = fal.unconditional_low_area_certificate(6)
        self.assertEqual(six["proved_high_depth"], 5)
        self.assertEqual([len(row["forced_terms"]) for row in six["areas"]],
                         [1, 3, 2, 2, 1, 1])
        for n in range(2, 5):
            row = fal.unconditional_low_area_certificate(n)
            self.assertEqual(row["proved_high_depth"], 2)
            self.assertEqual([len(area["forced_terms"]) for area in row["areas"]],
                             [1, 1, 1])
        for n in range(2, 31):
            self.assertEqual(fal.proved_high_depth(n),
                             2 if n < 5 else (7 if n % 2 else 5))
            self.assertFalse(fal.unconditional_low_area_certificate(n)["uses_C002"])

    def test_unconditional_defect_propagation_and_residual_bounds(self):
        expected_nonnegative = {2: 4, 3: 4, 4: 4, 5: 9, 6: 7, 7: 9, 8: 7}
        for n, bound in expected_nonnegative.items():
            row = fal.unconditional_low_area_certificate(n)
            self.assertEqual(row["integer_size_defect_nonnegative_proved_through_area"], bound)
            self.assertTrue(row["nonnegativity_not_claimed_beyond_that_area"])
        five = fal.unconditional_low_area_certificate(5)
        self.assertEqual([row["residual_term_count"] for row in five["areas"]],
                         [0, 1, 6, 10, 16, 17, 19, 19])
        self.assertEqual([row["residual_size_defects_at_least"] for row in five["areas"]],
                         [4, 4, 3, 3, 2, 2, 1, 1])
        six = fal.unconditional_low_area_certificate(6)
        self.assertEqual([row["residual_term_count"] for row in six["areas"]],
                         [0, 3, 13, 23, 35, 43])
        for n in range(2, 21):
            row = fal.unconditional_low_area_certificate(n)
            H = row["proved_high_depth"]
            totals = independent_low_area_counts(n) if n <= 7 else fal.low_area_fiber_counts(n)
            for area_row in row["areas"]:
                area = area_row["area"]
                forced = sum(independent_bounded_part_count(area, r)
                             for r in range((H - area) // 2 + 1))
                self.assertEqual(area_row["forced_term_count"], forced)
                self.assertEqual(area_row["residual_term_count"], totals[area] - forced)
                self.assertEqual(area_row["residual_size_defects_at_least"],
                                 (H - area) // 2 + 1)
                self.assertEqual(area_row["residual_exponents_at_most"],
                                 n * n - area - 2 * ((H - area) // 2 + 1))
                self.assertFalse(area_row["residual_exponents_determined"])

    def test_conditional_angle_against_independent_high_partitions(self):
        for n in range(2, 11):
            row = fal.conditional_low_area_certificate(n)
            actual = collections.Counter()
            for area_row in row["areas"]:
                for term in area_row["forced_terms"]:
                    actual[area_row["area"],
                           term["low_exponent_after_symmetry"]] += term["multiplicity"]
            self.assertEqual(actual, independent_conditional_angle(n), n)
            self.assertEqual(row["area_one_residual_term_count"], 0)
            self.assertEqual(row["area_two_residual_term_count"], (n - 1) ** 2 // 4)
            self.assertEqual(row["integer_size_defect_nonnegative_proved_through_area"],
                             min(n * n, 2 * n + 1))
            self.assertTrue(row["uses_C002"])
            self.assertFalse(row["uses_saved_target_coefficients"])
            self.assertFalse(row["full_low_area_band_determined"])
            self.assertFalse(row["residual_exponents_determined"])
            self.assertTrue(row["aggregate_terms_do_not_assign_individual_paths"])


    def test_conditional_residual_counts_and_parity_bounds(self):
        for n in range(2, 21):
            N = n * n
            row = fal.conditional_low_area_certificate(n)
            totals = independent_low_area_counts(n) if n <= 7 else fal.low_area_fiber_counts(n)
            for area_row in row["areas"]:
                area = area_row["area"]
                maximum_r = n - 1 - area // 2
                forced = sum(independent_bounded_part_count(area, r)
                             for r in range(maximum_r + 1))
                self.assertEqual(area_row["maximum_r_in_angle"], maximum_r)
                self.assertEqual(area_row["forced_term_count"], forced)
                self.assertEqual(area_row["residual_term_count"], totals[area] - forced)
                self.assertEqual(area_row["residual_size_defects_at_least"],
                                 n - area // 2)
                self.assertEqual(area_row["residual_exponents_at_most"],
                                 N - 2 * n - area % 2)
            base = fal.unconditional_low_area_certificate(n)
            for base_area in base["areas"]:
                extended = row["areas"][base_area["area"]]
                extended_map = {
                    (term["r"], term["low_exponent_after_symmetry"]): term["multiplicity"]
                    for term in extended["forced_terms"]
                }
                for term in base_area["forced_terms"]:
                    key = term["r"], term["low_exponent_after_symmetry"]
                    self.assertEqual(extended_map[key], term["multiplicity"])
        sharpness = self.analysis["even_order_sharpness"]
        self.assertEqual(sharpness["first_difference_depth"], 6)
        self.assertIn([6, 2, 1, 2], sharpness["first_difference_h_s_feasible_candidate"])
        self.assertFalse(sharpness["path_level_saturated_chain_realization_claimed"])
        self.assertFalse(self.analysis["metadata"]["C002_proved"])

    def test_separate_saved_target_audit_and_provenance(self):
        audit = fal.target_audit(9)
        self.assertEqual([row["angle_terms_checked"] for row in audit["orders"]],
                         [5, 10, 19, 33, 55, 88, 137, 207])
        self.assertEqual([row["residual_terms_checked_across_angle_areas"]
                          for row in audit["orders"]],
                         [0, 5, 27, 110, 398, 1356, 4503, 14800])
        for row in audit["orders"]:
            self.assertTrue(row["all_saved_angle_terms_match_fixed_alpha_product"])
            self.assertTrue(row["row_dp_area_totals_match_saved_target"])
            if row["n"] >= 7:
                self.assertEqual(row["saved_target_status"],
                                 "conditional SL2-string completion")
        self.assertTrue(audit["target_file_read"])
        self.assertTrue(audit["target_used_only_for_finite_audit"])
        self.assertTrue(audit["saved_target_provenance_not_independently_recomputed"])
        self.assertTrue(audit["C002_not_proved_by_this_audit"])
        self.assertNotIn("target_audit", self.analysis)

    def test_build_and_verifier_cannot_call_target_loader(self):
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        for function_name in ("build_analysis", "verify_witness"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == function_name)
            called_names = {
                node.func.id if isinstance(node.func, ast.Name) else node.func.attr
                for node in ast.walk(function)
                if isinstance(node, ast.Call) and isinstance(node.func, (ast.Name, ast.Attribute))
            }
            self.assertNotIn("target_audit", called_names)
            self.assertNotIn("load_targets", called_names)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "isolated.json"
            with mock.patch.object(fal.research, "load_targets",
                                   side_effect=AssertionError("main build read a target")):
                isolated = fal.build_analysis(24, 6, 6)
                path.write_text(json.dumps(isolated, ensure_ascii=False, indent=2) + "\n",
                                encoding="utf-8")
                fal.verify_witness(path)
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertFalse(metadata["solver_used_by_build_or_verify"])
        self.assertFalse(metadata["residual_exponents_determined"])
        self.assertFalse(metadata["pointwise_symmetry_involution_constructed"])
        self.assertFalse(metadata["aggregate_terms_assigned_to_individual_paths"])
        self.assertFalse(metadata["original_problem_solved"])

    def test_invalid_inputs_and_no_assert_statements(self):
        invalid_calls = [
            lambda: fal.validate_order(1),
            lambda: fal.fixed_alpha_count(-1, 0),
            lambda: fal.fixed_alpha_count(2, -1),
            lambda: fal.bounded_part_count_table(-1, 2),
            lambda: fal.fixed_alpha_regression(23),
            lambda: fal.fixed_alpha_regression(61),
            lambda: fal.low_area_fiber_counts(1),
            lambda: fal.path_fiber_regression(5),
            lambda: fal.path_fiber_regression(10),
            lambda: fal.unconditional_low_area_certificate(1),
            lambda: fal.conditional_low_area_certificate(1),
            lambda: fal.target_audit(1),
            lambda: fal.target_audit(10),
            lambda: fal.build_analysis(23, 5, 6),
            lambda: fal.build_analysis(24, 4, 6),
            lambda: fal.build_analysis(24, 5, 5),
        ]
        for call in invalid_calls:
            with self.assertRaises(fal.VerificationError):
                call()
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))

    def test_committed_hash_deterministic_verification_and_tampering(self):
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = fal.verify_witness(WITNESS)
        self.assertEqual(summary["strict_partition_sizes_checked"], [0, 40])
        self.assertEqual(summary["orders_checked"], [2, 40])
        self.assertEqual(summary["conditional_forced_terms_checked"], 22178)
        self.assertEqual(summary["direct_paths_checked"], 17574)
        self.assertFalse(summary["target_audit_in_this_witness"])
        mutations = [
            lambda raw: raw["fixed_alpha_regression"].update(slice_positions_checked=0),
            lambda raw: raw["unconditional_low_area_certificates"][3]["areas"][2]
                         ["forced_terms"][0].update(multiplicity=2),
            lambda raw: raw["conditional_low_area_certificates"][2]["areas"][2]
                         .update(residual_term_count=0),
            lambda raw: raw["metadata"].update(C002_proved=True),
        ]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            for mutate in mutations:
                changed = copy.deepcopy(self.analysis)
                mutate(changed)
                path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                                encoding="utf-8")
                with self.assertRaises(fal.VerificationError):
                    fal.verify_witness(path)

    def test_cli_determinism_optimized_mode_and_overwrite_refusal(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "round65.json"
            command = [sys.executable, "src/typeb/rowmotion/fixed_alpha_low_area.py",
                       "--max-size", "24", "--max-n", "6", "--path-max-n", "6",
                       "--output", str(output)]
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
            [sys.executable, "-O", "src/typeb/rowmotion/fixed_alpha_low_area.py",
             "--verify", str(WITNESS)], cwd=ROOT, text=True, capture_output=True, check=False)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)


if __name__ == "__main__":
    unittest.main()
