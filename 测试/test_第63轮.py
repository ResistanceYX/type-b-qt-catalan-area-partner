#!/usr/bin/env python3
"""第 63 轮：前缀信用、近满零亏量选择与最长弦两端刚性。"""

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

from typeb.chains import principal_chains as pc
from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import double_corner_coefficient as dcc
from typeb.rowmotion import explicit_chain_statistics as ecs
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import half_poset_extension as hpe
from typeb.rowmotion import prefix_credit_selection as pcs

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/prefix-credit-selection.json"
COMMITTED_HASH = "b712d0219a5143d06972c4f50bfae170a19a026e5111cbb9afcbf4b2a9fd1941"
MODULE = ROOT / "src/typeb/rowmotion/prefix_credit_selection.py"


def independent_credit(n, partition):
    """Direct definitions only; do not call either candidate implementation."""
    threshold = 2 * n - 1
    largest = partition[0] if partition else 0
    u = threshold - largest
    r = sum(partition[1::2])
    prefix = 0
    c_pp = 0
    for index, part in enumerate(partition, 1):
        prefix += part
        if index % 2 == 0:
            c_pp += min(part, max(0, prefix - threshold))
    c_sim = max(0, largest + r - threshold)
    m = len(partition) // 2
    residuals = [u]
    min_defects = []
    losses = []
    for j in range(1, m + 1):
        e = partition[2 * j - 1]
        o = partition[2 * j] if 2 * j < len(partition) else 0
        current = residuals[-1]
        direct_defect = e - min(e, max(0, sum(partition[:2 * j]) - threshold))
        if direct_defect != min(e, current):
            raise AssertionError((n, partition, j, "independent residual identity"))
        min_defects.append(min(e, current))
        losses.append(max(0, current - e) - max(0, current - e - o))
        residuals.append(max(0, current - e - o))
    defect = sum(min_defects)
    balance = u - residuals[-1] - sum(losses)
    if defect != r - c_pp or defect != balance:
        raise AssertionError((n, partition, defect, r - c_pp, balance))
    if not 0 <= defect <= min(r, u):
        raise AssertionError((n, partition, "independent bounds"))
    if r <= u:
        equality = c_pp == 0
    else:
        equality = residuals[-1] == 0 and sum(losses) == 0
    if (c_pp == c_sim) != equality:
        raise AssertionError((n, partition, "independent equality regime"))
    if r >= u and c_pp - c_sim != residuals[-1] + sum(losses):
        raise AssertionError((n, partition, "independent difference formula"))
    alpha = sum(part * (1 if index % 2 else -1)
                for index, part in enumerate(partition, 1))
    return {
        "u": u, "r": r, "c_pp": c_pp, "c_sim": c_sim,
        "defect": defect, "residuals": residuals, "W": sum(losses),
        "s_pp": alpha + 2 * c_pp, "s_sim": alpha + 2 * c_sim,
    }


def single_corner(n, row):
    delta = list(gsp.staircase(n))
    if row == n:
        return tuple(delta[:-1])
    delta[row - 1] -= 1
    return tuple(delta)


def double_corner(n, first, second):
    delta = list(gsp.staircase(n))
    for row in (first, second):
        delta[row - 1] = 0 if row == n else delta[row - 1] - 1
    return tuple(part for part in delta if part)


class RoundSixtyThreeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = pcs.build_analysis(9)

    def test_independent_credit_recurrence_and_equality_through_order_eight(self):
        checked = 0
        for n in range(1, 9):
            for partition in gsp.fitted_strict_partitions(n):
                expected = independent_credit(n, partition)
                actual = pcs.prefix_credit_certificate(n, partition)
                self.assertEqual(actual["part_prefix_correction"], expected["c_pp"])
                self.assertEqual(actual["simple_correction"], expected["c_sim"])
                self.assertEqual(actual["part_prefix_defect"], expected["defect"])
                self.assertEqual(actual["residual_credits"], expected["residuals"])
                self.assertEqual(actual["total_odd_credit_loss_W"], expected["W"])
                self.assertEqual(actual["part_prefix_statistic"], expected["s_pp"])
                self.assertEqual(actual["simple_statistic"], expected["s_sim"])
                checked += 1
        self.assertEqual(checked, 17576)
        regression = self.analysis["credit_regression"]
        self.assertEqual(regression["orders"][-1]["fitted_partitions_checked"], 48620)
        self.assertTrue(regression["maximum_difference_sequence_is_not_a_general_formula"])

    def test_empty_single_odd_even_and_full_first_row_boundaries(self):
        rows = self.analysis["boundary_credit_certificates"]
        self.assertEqual([row["partition"] for row in rows[:2]], [[], [1]])
        for row in rows:
            self.assertGreaterEqual(row["part_prefix_correction"], row["simple_correction"])
            self.assertLessEqual(row["part_prefix_correction"], row["even_position_sum_r"])
        empty = rows[2]
        self.assertEqual(empty["partition"], [])
        self.assertEqual(empty["residual_credits"], [7])
        self.assertEqual(empty["part_prefix_defect"], 0)
        odd = next(row for row in rows if row["partition"] == [5, 2, 1])
        even = next(row for row in rows if row["partition"] == [6, 3, 2, 1])
        self.assertEqual(len(odd["even_parts"]), 1)
        self.assertEqual(odd["odd_after_even_parts_with_missing_zero"], [1])
        self.assertEqual(len(even["even_parts"]), 2)
        self.assertEqual(even["odd_after_even_parts_with_missing_zero"][-1], 0)
        full = rows[-1]
        self.assertEqual(full["first_row_deficit_u"], 0)
        self.assertEqual(full["part_prefix_defect"], 0)
        self.assertTrue(full["candidates_equal"])
        for n in range(1, 10):
            for partition in gsp.fitted_strict_partitions(n):
                if partition and partition[0] == 2 * n - 1:
                    direct = independent_credit(n, partition)
                    self.assertEqual(direct["u"], 0)
                    self.assertEqual(direct["c_pp"], direct["r"])
                    self.assertEqual(direct["c_sim"], direct["r"])

    def test_first_divergence_and_three_uniform_families(self):
        regression = self.analysis["credit_regression"]
        self.assertEqual(regression["first_order_with_strict_divergence"], 5)
        for row in regression["orders"][:4]:
            self.assertEqual(row["correction_difference_distribution"], {"0": row["fitted_partitions_checked"]})
        five = regression["orders"][4]
        self.assertEqual(five["correction_difference_distribution"], {"0": 250, "1": 2})
        divergent = []
        for partition in gsp.fitted_strict_partitions(5):
            value = independent_credit(5, partition)
            if value["c_pp"] != value["c_sim"]:
                divergent.append(partition)
        self.assertEqual(divergent, [(5, 3, 2, 1), (4, 3, 2, 1)])
        for n in range(5, 31):
            for family, expected in (
                ("r_equals_u", (4, 4, 1, 0)),
                ("r_below_u", (5, 4, 1, 0)),
            ):
                partition = pcs.uniform_divergence_partition(n, family)
                direct = independent_credit(n, partition)
                self.assertEqual((direct["u"], direct["r"],
                                  direct["c_pp"], direct["c_sim"]), expected)
                self.assertEqual(direct["s_pp"] - direct["s_sim"], 2)
        for n in range(6, 31):
            partition = pcs.uniform_divergence_partition(n, "r_above_u")
            direct = independent_credit(n, partition)
            self.assertEqual((direct["u"], direct["r"],
                              direct["c_pp"], direct["c_sim"]), (5, 6, 2, 1))
            self.assertEqual(direct["s_pp"] - direct["s_sim"], 2)

    def test_zero_defect_selection_counts_all_and_only_fiber_contributors(self):
        for n in range(2, 8):
            N = n * n
            for rule in pcs.RULES:
                expected_single = []
                expected_double = []
                for row in range(1, n + 1):
                    partition = single_corner(n, row)
                    direct = independent_credit(n, partition)
                    defect = direct["r"] - direct["c_pp" if rule == "part_prefix" else "c_sim"]
                    if defect == 0:
                        expected_single.append(row)
                for first in range(1, n + 1):
                    for second in range(first + 1, n + 1):
                        partition = double_corner(n, first, second)
                        direct = independent_credit(n, partition)
                        defect = direct["r"] - direct["c_pp" if rule == "part_prefix" else "c_sim"]
                        if defect == 0:
                            expected_double.append([first, second])
                certificate = pcs.candidate_zero_defect_certificate(n, rule)
                self.assertEqual(certificate["single_zero_defect_rows"], expected_single)
                self.assertEqual(certificate["double_zero_defect_pairs"], expected_double)
                actual_first = 0
                actual_second = 0
                for partition in gsp.fitted_strict_partitions(n):
                    area = N - sum(partition)
                    statistic = bco.corrected_statistic(n, partition, rule)
                    actual_first += int(area == 1 and statistic == N - 1)
                    actual_second += int(area == 2 and statistic == N - 2)
                self.assertEqual(actual_first, len(expected_single))
                self.assertEqual(actual_second, len(expected_double))
                self.assertEqual(actual_first, n - 1)
                self.assertEqual(actual_second, dcc.expected_second_coefficient(n))

    def test_arbitrary_integer_defect_scope_and_necessity_not_sufficiency(self):
        regression = self.analysis["zero_defect_regression"]
        self.assertTrue(regression["general_theorem_applies_to_arbitrary_integer_d_not_only_these_two_rules"])
        self.assertTrue(regression["bounds_on_d_are_not_needed_in_the_near_full_fibers"])
        n = 4
        # A different rule with untouched-first-row saturation; it is not either named rule.
        custom_zero_single = []
        custom_zero_double = []
        for row in range(1, n + 1):
            partition = single_corner(n, row)
            defect = 0 if partition and partition[0] == 2 * n - 1 else sum(partition[1::2])
            if defect == 0:
                custom_zero_single.append(row)
        for first in range(1, n + 1):
            for second in range(first + 1, n + 1):
                partition = double_corner(n, first, second)
                defect = 0 if partition and partition[0] == 2 * n - 1 else sum(partition[1::2])
                if defect == 0:
                    custom_zero_double.append([first, second])
        self.assertEqual(custom_zero_single, [2, 3, 4])
        self.assertEqual(custom_zero_double, [[2, 3], [2, 4], [3, 4]])
        # Passing the two local counts, even with unbounded d elsewhere, is not a global construction.
        chosen_single = 4
        chosen_double = (3, 4)
        defects = {}
        for row in range(1, n + 1):
            defects[single_corner(n, row)] = 0 if row == chosen_single else 7
        for first in range(1, n + 1):
            for second in range(first + 1, n + 1):
                defects[double_corner(n, first, second)] = 0 if (first, second) == chosen_double else -9
        self.assertEqual(sum(value == 0 for key, value in defects.items()
                             if sum(key) == n * n - 1), 1)
        self.assertEqual(sum(value == 0 for key, value in defects.items()
                             if sum(key) == n * n - 2), 1)
        self.assertFalse(self.analysis["metadata"]["natural_area_partner_found"])

    def test_P_and_H_force_distinct_sparse_corner_selections(self):
        for n in range(3, 16):
            P = pc.principal_chain(n)
            H = hpe.half_poset_chain(n)
            self.assertEqual(gsp.root_filter_partition(n, P[1]), single_corner(n, n))
            self.assertEqual(gsp.root_filter_partition(n, P[2]), double_corner(n, n - 1, n))
            self.assertEqual(gsp.root_filter_partition(n, H[1]), single_corner(n, n - 1))
            self.assertEqual(gsp.root_filter_partition(n, H[2]), double_corner(n, n - 2, n - 1))
            self.assertNotEqual(P[1], H[1])
            for word in (P[1], P[2], H[1]):
                direct = independent_credit(n, gsp.root_filter_partition(n, word))
                self.assertEqual(direct["defect"], 0)
            h_second = independent_credit(n, gsp.root_filter_partition(n, H[2]))
            self.assertEqual(h_second["defect"], int(n == 3))
        for certificate in self.analysis["chain_rigidity_certificates"]:
            self.assertEqual(certificate["P_n_selection"]["conditional_zero_defect_single_rows"],
                             [certificate["n"]])
            self.assertEqual(certificate["H_n_selection"]["conditional_zero_defect_single_rows"],
                             [certificate["n"] - 1])
            self.assertTrue(certificate["P_n_selection"]["existence_of_such_a_global_rule_not_proved"])

    def test_two_sided_depth_two_rigidity_and_P_H_incompatibility(self):
        for certificate in self.analysis["chain_rigidity_certificates"]:
            n = certificate["n"]
            N = n * n
            endpoint = certificate["endpoint_rigidity"]
            self.assertEqual(endpoint["forced_low_area_area_exponent_coefficient"],
                             [[0, N, 1], [1, N - 1, 1], [2, N - 2, 1]])
            self.assertEqual(endpoint["forced_high_area_area_exponent_coefficient"],
                             [[N, 0, 1], [N - 1, 1, 1], [N - 2, 2, 1]])
            self.assertEqual(endpoint["all_longest_string_chain_realizations_share_low_vertices_through_area"], 2)
            self.assertFalse(endpoint["rigidity_beyond_depth_two_proved"])
            self.assertTrue(endpoint["applies_to_arbitrary_correct_partner_not_only_size_defect_rules"])
            self.assertEqual(certificate["if_both_realized_longest_string_their_area_one_contribution_would_be"], 2)
            self.assertEqual(certificate["forced_target_coefficient_at_that_position"], 1)
            self.assertTrue(certificate["one_correct_partner_cannot_realize_both_P_and_H_as_longest_strings"])
            self.assertTrue(certificate["this_does_not_deny_that_both_are_geometric_longest_chains"])
            self.assertFalse(certificate["rigidity_beyond_depth_two_claimed"])

    def test_global_exclusions_and_evidence_boundaries_remain(self):
        metadata = self.analysis["metadata"]
        self.assertTrue(metadata["candidate_comparison_for_every_order_proved"])
        self.assertTrue(metadata["untouched_first_row_saturation_subclass_excluded"])
        self.assertFalse(metadata["all_nonlocal_statistics_excluded"])
        self.assertFalse(metadata["uses_C002"])
        self.assertFalse(metadata["uses_Gaussian_second_exponent_marginal"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["original_problem_solved"])
        for n in (3, 4, 9):
            for rule in pcs.RULES:
                first = bco.marginal_certificate(n, rule)
                second = dcc.second_coefficient_certificate(n, rule)
                self.assertEqual(first["coefficient_at_N_minus_1"], n - 1)
                self.assertEqual(second["coefficient_at_N_minus_2"],
                                 dcc.expected_second_coefficient(n))
        self.assertEqual(ecs.chain_choice_control(3)["H_area_one_partition"], [5, 2, 1])

    def test_invalid_inputs_source_separation_and_no_assert(self):
        invalid_calls = [
            lambda: pcs.prefix_credit_certificate(0, ()),
            lambda: pcs.prefix_credit_certificate(2, (4,)),
            lambda: pcs.uniform_divergence_partition(4, "r_equals_u"),
            lambda: pcs.uniform_divergence_partition(5, "r_above_u"),
            lambda: pcs.uniform_divergence_partition(6, "unknown"),
            lambda: pcs.candidate_zero_defect_certificate(1, "simple"),
            lambda: pcs.chain_corner_selection(2, "P_n"),
            lambda: pcs.chain_corner_selection(3, "unknown"),
            lambda: pcs.credit_regression(10),
            lambda: pcs.build_analysis(4),
        ]
        for call in invalid_calls:
            with self.assertRaises(pcs.VerificationError):
                call()
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        self.assertNotIn("load_targets", source)
        self.assertNotIn("polynomials.json", source)
        self.assertFalse(self.analysis["metadata"]["solver_used_by_build_or_verify"])

    def test_deterministic_witness_hash_verification_and_tampering(self):
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = pcs.verify_witness(WITNESS)
        self.assertEqual(summary["fitted_partitions_checked_for_credit"], 66196)
        self.assertEqual(summary["first_strict_divergence_order"], 5)
        self.assertFalse(summary["P_H_simultaneous_realization_possible_for_correct_partner"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "round63.json"
            changed = copy.deepcopy(self.analysis)
            changed["chain_rigidity_certificates"][0]["forced_target_coefficient_at_that_position"] = 2
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(pcs.VerificationError):
                pcs.verify_witness(path)
            changed = copy.deepcopy(self.analysis)
            changed["credit_regression"]["orders"][4]["correction_difference_distribution"] = {"0": 252}
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(pcs.VerificationError):
                pcs.verify_witness(path)

    def test_optimized_mode_and_overwrite_refusal(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/prefix_credit_selection.py",
             "--verify", str(WITNESS)], cwd=ROOT, text=True, capture_output=True, check=False)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/prefix_credit_selection.py",
                 "--output", str(output)], cwd=ROOT, text=True, capture_output=True, check=False)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")


if __name__ == "__main__":
    unittest.main()
