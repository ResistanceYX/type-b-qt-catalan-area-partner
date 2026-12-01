#!/usr/bin/env python3
"""第 52 轮：所有最小诱导覆盖的长度奇偶性禁阻。"""

from __future__ import annotations

import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.rowmotion import minimum_cover_parity as mcp
from typeb.rowmotion import optimal_cover_strings as ocs


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/minimum-cover-parity.json"
COMMITTED_HASH = "ba9cda8becdbedcbd3323a65d344989758829effbe5b6508abc2736003821171"


class RoundFiftyTwoTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = mcp.build_analysis(10, 40)
        cls.cases = {row["n"]: row for row in cls.analysis["case_regression"]}

    def test_global_total_parity_modulo_four(self):
        for n in range(5, 81):
            row = mcp.global_minimum_parity(n)
            self.assertEqual(row["vertices"], (5 * n * n - n - 6) // 2)
            self.assertEqual(row["minimum_paths"], 2 * n - 3)
            self.assertEqual(row["global_total_parity_compatible"], n % 4 in (0, 3))
            self.assertEqual(row["forced_total_residue_if_all_paths_pass"], (n + 1) % 2)
        self.assertEqual(mcp.global_minimum_parity(5)["vertex_residue"], 1)
        self.assertEqual(mcp.global_minimum_parity(5)["forced_total_residue_if_all_paths_pass"], 0)
        self.assertTrue(mcp.global_minimum_parity(7)["global_total_parity_compatible"])
        self.assertTrue(mcp.global_minimum_parity(8)["global_total_parity_compatible"])

    def test_isolated_c5_forced_path_and_general_parity(self):
        for n in range(6, 15):
            row = mcp.verify_order(n, full_induced_edges=n <= 10)
            c5 = row["isolated_C5"]
            self.assertEqual(c5["vertices"], n - 4)
            self.assertEqual(c5["external_incident_edges"], 0)
            self.assertEqual(c5["two_kappa"], n * n - n + 5)
            self.assertTrue(c5["two_kappa_is_odd"])
            self.assertTrue(c5["forced_whole_path_in_every_minimum_cover"])
            self.assertTrue(c5["minimum_cover_length_parity_obstruction"])
            self.assertEqual(c5["odd_order_vertex_total_obstructs_every_cover"], n % 2 == 1)
        self.assertEqual(self.cases[6]["isolated_C5"]["vertices"], 2)
        self.assertEqual(self.cases[7]["isolated_C5"]["vertices"], 3)

    def test_all_minimum_covers_and_odd_order_any_cover_obstruction(self):
        for n, row in self.cases.items():
            self.assertFalse(row["fully_length_integral_minimum_cover_exists"])
            self.assertEqual(row["minimum_obstruction_certificate"],
                             "order_five_total_vertex_parity" if n == 5
                             else "isolated_C5_forced_path")
            if n % 2:
                self.assertFalse(row["fully_length_integral_cover_of_any_size_exists_for_odd_n"])
            else:
                self.assertIsNone(row["fully_length_integral_cover_of_any_size_exists_for_odd_n"])
                self.assertTrue(row["singleton_length_parity_example_exists_for_even_n"])
                self.assertEqual(row["singleton_kappa_for_even_n"], n * n // 2)
        summary = self.analysis["closed_formula_regression"]
        self.assertFalse(summary["fully_length_integral_minimum_cover_exists_at_any_order"])
        self.assertEqual(summary["odd_orders_without_fully_length_integral_cover_of_any_size"],
                         list(range(11, 41, 2)))
        self.assertEqual(summary["even_orders_with_singleton_length_parity_example"],
                         list(range(12, 41, 2)))

    def test_strengthens_round51_without_using_matching_as_proof(self):
        # C5 is already a failed path in the fixed Round-50 cover.  Round 52
        # strengthens this to every minimum cover, without a matching search.
        for n in (6, 7, 8):
            fixed = ocs.verify_order(n)
            self.assertIn("C5", fixed["parity_obstruction_labels"])
            self.assertFalse(fixed["whole_cover_string_compatible"])
            self.assertFalse(self.cases[n]["fully_length_integral_minimum_cover_exists"])
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["matching_enumeration_used_in_proof_or_witness"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["target_file_read"])

    def test_deterministic_witness_tampering_hash_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["old_official_family_modified"])
        self.assertFalse(metadata["fully_length_integral_minimum_cover_exists_for_n_at_least_5"])
        self.assertFalse(metadata["odd_order_fully_length_integral_cover_of_any_size_exists"])
        self.assertFalse(metadata["singleton_example_target_compatibility_claimed"])
        self.assertEqual(metadata["new_official_chains_added"], 0)
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "parity.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(mcp.verify_witness(path)["orders_checked"], [11, 40])
            changed = copy.deepcopy(self.analysis)
            changed["case_regression"][1]["isolated_C5"]["external_incident_edges"] = 1
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(mcp.VerificationError):
                mcp.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(mcp.verify_witness(WITNESS), self.analysis["closed_formula_regression"])

    def test_optimized_mode_and_overwrite_refusal(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/minimum_cover_parity.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/minimum_cover_parity.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")


if __name__ == "__main__":
    unittest.main()
