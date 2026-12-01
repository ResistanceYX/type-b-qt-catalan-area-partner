#!/usr/bin/env python3
"""第 51 轮：最优诱导覆盖的端点参数与目标弦障碍。"""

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
from typeb.rowmotion import optimal_cover_strings as ocs


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/optimal-cover-string-obstruction.json"
COMMITTED_HASH = "f9859337b35a87d554f10240a46db0db82f0e432c686d63ec0f095d2554a40b4"


class RoundFiftyOneTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = ocs.build_analysis(10, 40)

    def test_closed_endpoints_and_general_parity_classification(self):
        for n in range(5, 18):
            row = ocs.verify_order(n)
            self.assertEqual(row["cover_paths"], 2 * n - 3)
            self.assertEqual(row["integral_candidate_paths"], (n - 1) // 2 + 2)
            self.assertEqual(row["parity_obstruction_paths"], 2 * n - 5 - (n - 1) // 2)
            self.assertFalse(row["whole_cover_string_compatible"])
            self.assertIn("A*C3", row["parity_obstruction_labels"])
            expected = (["H"] + [f"C{2 * u}" for u in range(2, (n - 1) // 2 + 1)]
                        + ["P-", "Q-"])
            self.assertEqual(row["integral_candidate_labels"], expected)
            for record in row["endpoint_records"]:
                self.assertEqual(record["top_area"], record["m"] + record["L"] - 1)
                self.assertEqual(record["two_kappa"] - 2 * record["m"],
                                 record["two_r_req"])

    def test_exact_low_order_gaussian_obstructions_and_order_seven_boundary(self):
        five = ocs.verify_order(5)
        self.assertEqual(five["zero_length_multiplicity_labels"], [])
        self.assertEqual(five["residual_length_excess"], [
            {"kappa": 11, "labels": ["P-", "Q-"], "excess": 1},
        ])
        self.assertEqual([(x["g_previous"], x["g"], x["capacity"])
                          for x in five["multiplicity_records"]],
                         [(0, 1, 1), (18, 19, 1), (19, 20, 1)])

        six = ocs.verify_order(6)
        self.assertEqual(six["zero_length_multiplicity_labels"], ["C4"])
        self.assertEqual(six["residual_length_excess"], [
            {"kappa": 17, "labels": ["C4"], "excess": 1},
        ])
        self.assertEqual([(x["g_previous"], x["g"], x["capacity"])
                          for x in six["multiplicity_records"]],
                         [(0, 1, 1), (51, 55, 4), (55, 55, 0)])

        seven = ocs.verify_order(7)
        self.assertTrue(seven["residual_diagonal_compatible"])
        self.assertEqual([(x["kappa"], x["demand"], x["capacity"])
                          for x in seven["multiplicity_records"]],
                         [(0, 1, 1), (22, 2, 7), (23, 1, 4), (24, 1, 3)])
        for n in range(7, 41):
            self.assertTrue(ocs.verify_order(n)["residual_diagonal_compatible"])
        # This range statement is only a finite regression, not a general
        # strict-unimodality theorem for Gaussian coefficients.

    def test_negative_required_r_is_not_misused_as_an_obstruction(self):
        for n, label in ((5, "C4"), (7, "C6"), (8, "P-"), (9, "Q-")):
            record = ocs.closed_parameters(n, label)
            self.assertEqual(record["two_kappa"] % 2, 0)
            self.assertLess(record["two_r_req"], 0)
            row = ocs.verify_order(n)
            enriched = next(x for x in row["endpoint_records"] if x["label"] == label)
            self.assertEqual(enriched["integrality"], "integral")
            self.assertLess(enriched["r_req"], 0)
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["negative_r_req_alone_used_as_obstruction"])
        self.assertTrue(metadata["r_req_is_only_a_model_forced_parameter"])

    def test_postconstruction_saved_target_audit(self):
        rows = ocs.audit_saved_targets(ROOT / "data/polynomials.json", 9)
        self.assertEqual([row["n"] for row in rows], [5, 6, 7, 8, 9])
        for row in rows:
            self.assertEqual([item["label"] for item in row["matches"]], ["H"])
            self.assertEqual(row["non_H_matching_paths"], 0)
            self.assertFalse(row["whole_cover_pair_multiset_subset"])
            self.assertEqual(row["target_status"],
                             "committed_direct_record" if row["n"] <= 6
                             else "conditional_completion")
        # Order seven separates diagonal capacity from actual saved (m,L) pairs.
        self.assertTrue(ocs.verify_order(7)["residual_diagonal_compatible"])
        self.assertEqual(rows[2]["non_H_matching_paths"], 0)
        # Independent target string decomposition still reconstructs each input.
        targets = research.load_targets(ROOT / "data/polynomials.json")
        for n in range(5, 10):
            strings = research.sl2_decompose(targets[n])
            self.assertEqual(research.polynomial_from_strings(strings), targets[n])

    def test_deterministic_witness_tampering_hash_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_official_family_modified"])
        self.assertFalse(metadata["optimal_cover_string_compatible_for_n_at_least_5"])
        self.assertFalse(metadata["gaussian_length_capacity_implies_full_target_compatibility"])
        self.assertFalse(metadata["postconstruction_saved_target_audit_in_this_witness"])
        self.assertEqual(metadata["new_official_chains_added"], 0)
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        self.assertEqual(self.analysis["closed_formula_regression"]
                         ["residual_diagonal_obstruction_orders"], [])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "strings.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(ocs.verify_witness(path)["orders_checked"], [11, 40])
            changed = copy.deepcopy(self.analysis)
            changed["case_regression"][0]["endpoint_records"][0]["L"] += 1
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(ocs.VerificationError):
                ocs.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(ocs.verify_witness(WITNESS), self.analysis["closed_formula_regression"])

    def test_optimized_mode_and_overwrite_refusal(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/optimal_cover_strings.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/optimal_cover_strings.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")


if __name__ == "__main__":
    unittest.main()
