#!/usr/bin/env python3
"""第 55 轮：高位根滤子、端点—长度线性证书与证据边界。"""

from __future__ import annotations

import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import external_integral_augmentation as eia
from typeb.rowmotion import optimal_cover_strings as ocs


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/endpoint-length-obstruction.json"
COMMITTED_HASH = "4860b606df5efd9339a215371f53440cb4b690ca56d1db08ca2c42f9ffc89cfe"


class RoundFiftyFiveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = elo.build_analysis(30)
        cls.cases = {row["n"]: row for row in cls.analysis["cases"]}

    def test_strict_partitions_shifted_diagrams_and_root_filter_bijection(self):
        row = self.analysis["strict_partition_regression"]
        self.assertEqual(row["distinct_counts"],
                         [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15])
        self.assertEqual(row["strict_partitions_checked"], 70)
        self.assertEqual(row["shifted_cells_checked"], 623)
        for size in range(13):
            partitions = elo.strict_partitions(size)
            self.assertEqual(len(partitions), elo.distinct_partition_counts(12)[size])
            for partition in partitions:
                cells = elo.shifted_cells(partition)
                self.assertEqual(sum(partition), len(cells))
        paths = self.analysis["high_area_path_regression"]
        self.assertEqual(paths["orders_checked"], [5, 8])
        self.assertEqual(paths["paths_checked"], 17478)
        self.assertEqual(paths["high_area_coefficients_checked"], 40)
        self.assertEqual(paths["root_filter_diagrams_checked"], 132)
        self.assertTrue(paths["filter_to_strict_partition_bijection_checked"])
        for n in range(5, 9):
            N = n * n
            for depth in range(10):
                self.assertEqual(elo.high_area_coefficient(n, depth),
                                 elo.distinct_partition_counts(depth)[depth])
                self.assertEqual(N - depth + 1 > 0, True)

    def test_small_gaussian_prefix_and_both_zero_balances(self):
        for n in range(5, 31):
            self.assertEqual(elo.small_gaussian_prefix(n), (1, 1, 2, 3))
            if n <= 12:
                coefficients = research.central_gaussian_coefficients(n)
                self.assertEqual(coefficients[:4], (1, 1, 2, 3))
            row = self.cases[n]["counts"]
            self.assertEqual((row["area_0"], row["area_N_minus_3"],
                              row["area_N_minus_5"]), (1, 2, 3))
            self.assertEqual((row["length_N_plus_1"], row["length_N_minus_3"],
                              row["length_N_minus_5"]), (1, 1, 1))
            self.assertEqual(row["Q_balance"], 0)
            self.assertEqual(row["P_balance"], 0)
        for n in (31, 60, 100, 250, 1000):
            row = elo.special_counts(n)
            self.assertEqual((row["Q_balance"], row["P_balance"]), (0, 0))

    def test_general_weight_case_split_and_exhaustive_regression(self):
        for n in range(5, 31):
            split = self.cases[n]["general_weight_split"]
            self.assertTrue(split["all_per_string_weights_nonnegative_by_general_split"])
            N = n * n
            for kind in ("P", "Q"):
                self.assertEqual(elo.weight(n, 0, N + 1, kind), 0)
                for m in range(5):
                    self.assertGreaterEqual(elo.weight(n, m, N - 3, kind), 0)
                for m in range(7):
                    self.assertGreaterEqual(elo.weight(n, m, N - 5, kind), 0)
            for label in ("P-", "Q-"):
                row = elo.endpoint_record(n, label)
                self.assertEqual(row["weight"], 1)
                self.assertTrue(row["unchanged_by_round53_augmentation"])
        scan = self.analysis["exhaustive_weight_regression"]
        self.assertEqual(scan["orders_checked"], [5, 10])
        self.assertEqual(scan["real_variables_checked"], 26056)
        self.assertTrue(scan["all_weights_nonnegative"])
        self.assertTrue(scan["all_P_and_Q_weights_equal_one"])

    def test_each_certificate_forces_one_coefficient_to_vanish(self):
        for n in range(5, 31):
            row = self.cases[n]
            self.assertTrue(row["P_forced_coefficient_zero_in_real_relaxation"])
            self.assertTrue(row["Q_forced_coefficient_zero_in_real_relaxation"])
            self.assertFalse(row["augmented_family_can_match_target_strings"])
            endpoints = {item["label"]: item for item in row["endpoints"]}
            N = n * n
            self.assertEqual((endpoints["P-"]["m"], endpoints["P-"]["top_area"],
                              endpoints["P-"]["L"]), (N - n - 3, N - 5, n - 1))
            self.assertEqual((endpoints["Q-"]["m"], endpoints["Q-"]["top_area"],
                              endpoints["Q-"]["L"]), (N - n - 1, N - 3, n - 1))
            self.assertEqual(endpoints["P-"]["r_req"], 4 - n * (n - 1) // 2)
            self.assertEqual(endpoints["Q-"]["r_req"], 2 - n * (n - 1) // 2)
            self.assertEqual(endpoints["P-"]["weight"], 1)
            self.assertEqual(endpoints["Q-"]["weight"], 1)
            # The general proof uses the weight, not the sign of r_req.
            self.assertLess(endpoints["P-"]["r_req"], 0)
            self.assertLess(endpoints["Q-"]["r_req"], 0)

    def test_application_to_actual_frozen_augmented_paths(self):
        for n in range(5, 11):
            labels = ocs.cover_labels(n)
            cover, additions = eia.augmentation(n)
            added_labels = {row["label"] for row in additions}
            self.assertNotIn("P-", added_labels)
            self.assertNotIn("Q-", added_labels)
            parameters = {row["label"]: row for row in eia.path_parameters(n, labels, cover)}
            for label in ("P-", "Q-"):
                actual = parameters[label]
                expected = elo.endpoint_record(n, label)
                self.assertEqual((actual["m"], actual["top_area"], actual["L"],
                                  actual["kappa"], actual["r_req"]),
                                 (expected["m"], expected["top_area"], expected["L"],
                                  expected["kappa"], expected["r_req"]))

    def test_deterministic_witness_tampering_hash_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertEqual(metadata["solver_scope"],
                         "formal certificate and deterministic witness construction only")
        self.assertTrue(metadata["exploratory_lp_milp_used_for_discovery_only"])
        self.assertTrue(metadata["exploratory_solver_output_is_not_proof_input"])
        self.assertFalse(metadata["integer_programming_used"])
        self.assertEqual(metadata["integer_programming_scope"],
                         "formal certificate and deterministic witness construction only")
        self.assertTrue(metadata["real_nonnegative_relaxation_suffices"])
        self.assertFalse(metadata["negative_r_req_used_as_obstruction"])
        self.assertFalse(metadata["total_degree_upper_bound_assumed"])
        self.assertFalse(metadata["gaussian_capacity_implies_full_target_compatibility"])
        self.assertFalse(metadata["complete_E_n_cover"])
        self.assertEqual(metadata["new_official_chains_added"], 0)
        self.assertFalse(metadata["natural_area_partner_found"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "endpoint.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(elo.verify_witness(path)["orders_checked"], [5, 30])
            changed = copy.deepcopy(self.analysis)
            changed["cases"][0]["endpoints"][0]["weight"] = 0
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(elo.VerificationError):
                elo.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = elo.verify_witness(WITNESS)
        self.assertEqual(summary["orders_checked"], [5, 60])
        self.assertEqual(summary["individual_obstruction_certificates"], 112)
        self.assertEqual(summary["general_proof_range"], "all n>=5")
        self.assertFalse(summary["integrality_required"])

    def test_optimized_mode_and_overwrite_refusal(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/endpoint_length_obstruction.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/endpoint_length_obstruction.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")


if __name__ == "__main__":
    unittest.main()
