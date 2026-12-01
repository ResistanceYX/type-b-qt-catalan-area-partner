#!/usr/bin/env python3
"""第 54 轮：高斯差分归纳、扩增族容量与证据边界。"""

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

from typeb.rowmotion import external_integral_augmentation as eia
from typeb.rowmotion import gaussian_capacity_induction as gci
from typeb.rowmotion import optimal_cover_strings as ocs


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/gaussian-capacity-induction.json"
COMMITTED_HASH = "201fca9b803ad3ebade50827b3b0f66a91b302dc448f8196b3267dca60a24f6d"


class RoundFiftyFourTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = gci.build_analysis(30)
        cls.cases = {row["n"]: row for row in cls.analysis["exact_cases"]}

    def test_independent_binary_words_and_both_pascal_factorizations(self):
        row = self.analysis["combinatorial_pascal_regression"]
        self.assertEqual(row["orders_checked"], [2, 6])
        self.assertEqual(row["polynomial_identity_coefficients_checked"], 340)
        self.assertEqual(row["rectangle_coefficients_checked"], 285)
        for a in range(0, 5):
            for b in range(0, 5):
                if a + b <= 8:
                    self.assertEqual(gci.rectangle_coefficients(a, b),
                                     gci.binary_rectangle_coefficients(a, b))
        recurrence = self.analysis["difference_recurrence_regression"]
        self.assertEqual(recurrence["orders_checked"], [2, 30])
        self.assertEqual(recurrence["difference_identities_checked"],
                         sum(n * n + 1 for n in range(2, 31)))
        for n in range(5, 16):
            for k in range(n * n + 1):
                self.assertEqual(
                    gci.difference(n, n, k),
                    gci.difference(n, n - 1, k)
                    + gci.difference(n - 1, n - 1, k - n)
                    + gci.difference(n, n - 2, k - 2 * n),
                )

    def test_main_rank_induction_cutoff_ranks_and_linear_harvest(self):
        for n in range(15, 501):
            row = gci.induction_certificate(n, include_actual=False)
            m = row["cutoff_m"]
            self.assertEqual(m, gci.cutoff(n))
            self.assertGreaterEqual(row["triangular_cutoff_lhs"],
                                    row["triangular_cutoff_rhs"])
            self.assertGreaterEqual(row["proved_harvested_lower_bound"], n - 3)
            self.assertEqual(row["iteration_steps"], n - m + 1)
            self.assertGreaterEqual(row["remainder_rank"], 0)
            self.assertLessEqual(row["remainder_rank"], (m - 1) * (m - 2) // 2)
            for step in row["steps_records"]:
                r = step["r"]
                self.assertEqual(step["H_rank"], gci.triangular(r) - n)
                self.assertEqual(step["B_rank"], gci.triangular(r - 2) - 1 - n)
                self.assertGreaterEqual(step["H_rank"], 2)
                self.assertGreaterEqual(step["B_rank"], 2)
                self.assertLessEqual(step["H_rank"], r * (r - 1) // 2)
                self.assertLessEqual(step["B_rank"], r * (r - 2) // 2)
        for n in (15, 20, 30, 40):
            row = gci.induction_certificate(n, include_actual=True)
            self.assertGreaterEqual(row["actual_d_beta"],
                                    row["proved_harvested_lower_bound"])

    def test_exact_base_table_and_only_two_residual_obstructions(self):
        expected_main = [2, 3, 9, 25, 56, 136, 401, 1182, 3388, 10080, 31124]
        expected_alpha = [2, 4, 13, 35, 86, 235, 704, 2102, 6282, 19324, 60835]
        expected_upper_min = [1, 0, 3, 4, 11, 32, 72, 253, 515, 2053, 4080]
        for n in range(5, 16):
            row = self.cases[n]
            self.assertEqual(row["d_beta"], expected_main[n - 5])
            self.assertEqual(row["d_alpha"], expected_alpha[n - 5])
            self.assertEqual(row["minimum_upper_capacity"], expected_upper_min[n - 5])
            self.assertGreaterEqual(row["d_beta"], n - 3)
            self.assertGreaterEqual(row["d_alpha"], 1)
            self.assertEqual(row["residual_diagonal_compatible"], n >= 7)
        self.assertEqual(self.cases[5]["excess"], [
            {"kappa": 11, "labels": ["P-", "Q-"], "demand": 2,
             "capacity": 1, "excess": 1},
        ])
        self.assertEqual(self.cases[6]["excess"], [
            {"kappa": 17, "labels": ["C4", "C5"], "demand": 2,
             "capacity": 0, "excess": 2},
        ])

    def test_demand_two_theorem_covers_alpha_and_every_upper_rank(self):
        for row in self.analysis["demand_two_theorem_regression"]:
            n = row["n"]
            self.assertGreaterEqual(n, 16)
            self.assertIn(gci.alpha(n), row["checked_nonmain_ranks"])
            self.assertIn(gci.beta(n) + 1, row["checked_nonmain_ranks"])
            self.assertEqual(row["strict_dhand_d"], 2)
        for n in range(16, 2001):
            b = gci.beta(n)
            ranks = [gci.alpha(n)] + [b + u for u in range(1, (n - 1) // 2 + 1)]
            self.assertTrue(all(4 <= k <= n * n // 2 for k in ranks))
        for n in range(16, 31):
            self.assertTrue(all(row["compatible"] for row in self.cases[n]["rank_records"]
                                if row["kappa"] not in (0, gci.beta(n))))

    def test_application_to_actual_frozen_round53_paths(self):
        for n in range(5, 16):
            labels = ocs.cover_labels(n)
            parameters = eia.path_parameters(n, labels, eia.augmented_cover(n))
            actual = collections.defaultdict(list)
            for row in parameters:
                actual[row["kappa"]].append(row["label"])
            expected = {row["kappa"]: row["labels"] for row in self.cases[n]["rank_records"]}
            self.assertEqual(dict(actual), expected)
            by_rank = {row["kappa"]: row for row in self.cases[n]["rank_records"]}
            self.assertEqual(by_rank[gci.beta(n)]["demand"], n - 3)
            self.assertEqual(by_rank[gci.alpha(n)]["labels"], ["A*C3"])
            self.assertEqual(by_rank[0]["labels"], ["H"])
        self.assertEqual(self.analysis["summary"]["residual_obstruction_orders"], [5, 6])
        self.assertTrue(self.analysis["summary"]["all_orders_from_7_through_max_n_pass"])

    def test_deterministic_witness_tampering_hash_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["matching_enumeration_used"])
        self.assertTrue(metadata["external_theorem_dhand_2014_theorem_1_1"])
        self.assertEqual(metadata["exact_residual_obstruction_orders"], [5, 6])
        self.assertEqual(metadata["arbitrary_order_augmented_cover_capacity_proved_for_n_at_least"], 7)
        self.assertFalse(metadata["gaussian_capacity_implies_full_target_compatibility"])
        self.assertFalse(metadata["postconstruction_saved_target_audit_in_this_witness"])
        self.assertFalse(metadata["complete_E_n_cover"])
        self.assertEqual(metadata["new_official_chains_added"], 0)
        self.assertFalse(metadata["natural_area_partner_found"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "capacity.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(gci.verify_witness(path)["orders_checked"], [5, 30])
            changed = copy.deepcopy(self.analysis)
            changed["exact_cases"][0]["d_beta"] += 1
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(gci.VerificationError):
                gci.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = gci.verify_witness(WITNESS)
        self.assertEqual(summary["orders_checked"], [5, 60])
        self.assertEqual(summary["capacity_groups_checked"], 1036)
        self.assertEqual(summary["residual_obstruction_orders"], [5, 6])

    def test_optimized_mode_and_overwrite_refusal(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/gaussian_capacity_induction.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/gaussian_capacity_induction.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")


if __name__ == "__main__":
    unittest.main()
