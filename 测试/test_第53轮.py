#!/usr/bin/env python3
"""第 53 轮：图外单顶点延拓、全长度整性与后续容量审计。"""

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
from typeb.rowmotion import external_integral_augmentation as eia
from typeb.rowmotion import induced_path_cover as ipc
from typeb.rowmotion import optimal_cover_strings as ocs
from typeb.rowmotion import orbit_transport as ot
from typeb.rowmotion import terminal_shadow as ts


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/external-integral-augmentation.json"
COMMITTED_HASH = "bf82cd7460e08f0f759ddb49efe95652c6d270af5cae585b88c1d9a354154db3"


class RoundFiftyThreeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = eia.build_analysis(10, 40)
        cls.cases = {row["n"]: row for row in cls.analysis["case_regression"]}

    def test_inverse_rules_and_explicit_external_endpoints(self):
        inverse = self.analysis["inverse_rule_regression"]
        self.assertTrue(inverse["block_inverse_equals_independent_string_inverse"])
        self.assertTrue(inverse["positive_area_predecessor_existence_checked"])
        self.assertEqual(inverse["orders_checked"], [1, 6])
        for n in range(5, 13):
            old_vertices = set(ipc.extended_vertices(n))
            components = ts.transport_components(n)
            for t in range(4, 2 * n - 3):
                bottom = components[f"C{t}"][0]
                self.assertEqual(eia.block_predecessors(bottom),
                                 eia.string_predecessors(bottom))
            z = eia.external_successor(n)
            self.assertEqual(ot.blocks_of_word(z), (4,) + (1,) * (n - 4) + (0, 2))
            self.assertIn(z, research.local_covers(components["C3"][-1]))
            self.assertNotIn(z, old_vertices)
            self.assertEqual(research.area(z), 3 * n - 3)
            if n >= 6:
                y = eia.c5_external_predecessor(n)
                self.assertEqual(ot.blocks_of_word(y), (4, 2) + (1,) * (n - 4) + (0,))
                self.assertIn(components["C5"][0], research.local_covers(y))
                self.assertNotIn(y, old_vertices)
        self.assertEqual(len(self.cases[5]["external_successor_certificate"]
                             ["old_induced_successors"]), 1)
        for n in range(6, 11):
            self.assertEqual(self.cases[n]["external_successor_certificate"]
                             ["old_induced_successors"], [])

    def test_bottom_area_separation_and_corrected_boundary_gaps(self):
        for n in range(5, 201):
            records = [eia.middle_bottom_record(n, t) for t in range(4, 2 * n - 3)]
            areas = [record["m"] for record in records]
            self.assertEqual(len(areas), len(set(areas)))
            q0 = n - 2
            first_previous = eia.f_area(n, q0 - 1)
            first_last = eia.f_area(n, q0)
            second_first = first_last - eia.delta(q0)
            second_next = eia.f_area(n, q0 + 1) - eia.delta(q0 + 1)
            self.assertEqual(second_first - first_previous, 3)
            self.assertEqual(second_next - first_last, 2)
            self.assertLess(first_previous, second_first)
            self.assertLess(second_first, first_last)
            self.assertLess(first_last, second_next)
            c4 = eia.middle_bottom_record(n, 4)["m"]
            self.assertEqual(c4, 3 * n - 2)
            self.assertEqual(sum(area == 3 * n - 2 for area in areas), 1)
        for n, row in self.cases.items():
            certificate = row["bottom_area_certificate"]
            self.assertEqual(certificate["middle_paths"], 2 * n - 7)
            self.assertEqual(certificate["middle_paths"],
                             certificate["distinct_bottom_areas"])
            self.assertTrue(certificate["boundary_interlacing"])

    def test_external_augmentation_is_a_full_length_integral_cover(self):
        expected_bad = 0
        for n, row in self.cases.items():
            expected = 2 * n - 5 - (n - 1) // 2
            expected_bad += expected
            self.assertEqual(row["paths"], 2 * n - 3)
            self.assertEqual(row["added_vertices"], expected)
            self.assertEqual(row["total_vertices"], row["old_vertices"] + expected)
            self.assertTrue(row["all_paths_fully_length_integral"])
            self.assertFalse(row["complete_E_n_cover"])
            self.assertFalse(row["minimum_path_cover_on_enlarged_graph_claimed"])
            self.assertFalse(row["minimum_external_additions_claimed"])
            added = [record["word"] for record in row["additions"]]
            self.assertEqual(len(added), len(set(added)))
            for record in row["path_parameters"]:
                self.assertEqual(record["top_area"], record["m"] + record["L"] - 1)
                self.assertEqual((record["L"] - (n * n + 1)) % 2, 0)
                self.assertEqual(2 * record["kappa"], n * n + 1 - record["L"])
        self.assertEqual(expected_bad, 42)
        summary = self.analysis["closed_formula_regression"]
        self.assertEqual(summary["orders_checked"], [11, 40])
        self.assertTrue(summary["all_orders_fully_length_integral"])
        self.assertTrue(summary["all_added_vertices_distinct_and_external"])
        self.assertEqual(summary["external_vertices_added"], 1020)
        self.assertEqual(summary["middle_bottom_areas_checked"], 1320)

    def test_rank_sharing_exact_low_order_capacities_and_negative_r_boundary(self):
        five = self.cases[5]
        self.assertEqual(five["residual_length_excess"], [
            {"kappa": 11, "labels": ["P-", "Q-"], "demand": 2,
             "capacity": 1, "excess": 1},
        ])
        six = self.cases[6]
        self.assertEqual(six["residual_length_excess"], [
            {"kappa": 17, "labels": ["C4", "C5"], "demand": 2,
             "capacity": 0, "excess": 2},
        ])
        self.assertEqual(six["zero_length_multiplicity_labels"], ["C4", "C5"])
        self.assertEqual(six["C5_repair"]["r_req"], -2)
        self.assertTrue(six["all_paths_fully_length_integral"])
        for n in range(7, 11):
            self.assertTrue(self.cases[n]["residual_diagonal_compatible"])
        summary = self.analysis["closed_formula_regression"]
        self.assertEqual(summary["residual_diagonal_obstruction_orders"], [])
        self.assertEqual(summary["residual_diagonal_passing_orders"], list(range(11, 41)))
        for n in range(5, 18):
            row = eia.verify_order(n, full_induced_edges=False)
            beta = (n * n - n) // 2
            owners = {record["kappa"]: record["labels"] for record in row["rank_records"]}
            self.assertEqual(owners[0], ["H"])
            self.assertEqual(owners[beta - n + 2], ["A*C3"])
            self.assertEqual(owners[beta], [f"C{t}" for t in range(n, 2 * n - 3)])
            self.assertEqual(owners[beta + 1], ["P-", "Q-"])
            for u in range(2, (n - 1) // 2 + 1):
                expected = [f"C{2 * u}"]
                if 2 * u + 1 <= n - 1:
                    expected.append(f"C{2 * u + 1}")
                self.assertEqual(owners[beta + u], expected)
        self.assertFalse(self.analysis["metadata"]["arbitrary_order_gaussian_capacity_proved"])
        self.assertFalse(self.analysis["metadata"]["negative_r_req_alone_used_as_obstruction"])

    def test_postconstruction_saved_target_audit(self):
        rows = eia.audit_saved_targets(ROOT / "data/polynomials.json", 9)
        self.assertEqual([row["n"] for row in rows], [5, 6, 7, 8, 9])
        for row in rows:
            self.assertEqual([item["label"] for item in row["matches"]], ["H"])
            self.assertEqual(row["non_H_matching_paths"], 0)
            self.assertEqual(row["missing_path_pair_multiplicity"], 2 * row["n"] - 4)
            self.assertFalse(row["whole_augmented_cover_pair_multiset_subset"])
            self.assertTrue(row["all_paths_fully_length_integral"])
            self.assertTrue(row["construction_frozen_before_target_read"])
            self.assertEqual(row["target_status"],
                             "committed_direct_record" if row["n"] <= 6
                             else "conditional_completion")
        self.assertFalse(rows[0]["residual_diagonal_compatible"])
        self.assertFalse(rows[1]["residual_diagonal_compatible"])
        self.assertTrue(rows[2]["residual_diagonal_compatible"])
        self.assertEqual(rows[2]["non_H_matching_paths"], 0)
        targets = research.load_targets(ROOT / "data/polynomials.json")
        for n in range(5, 10):
            strings = research.sl2_decompose(targets[n])
            self.assertEqual(research.polynomial_from_strings(strings), targets[n])
        self.assertFalse(self.analysis["metadata"]
                         ["postconstruction_saved_target_audit_in_this_witness"])

    def test_deterministic_witness_tampering_hash_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["matching_enumeration_used"])
        self.assertFalse(metadata["old_official_family_modified"])
        self.assertTrue(metadata["arbitrary_order_external_augmentation"])
        self.assertTrue(metadata["arbitrary_order_all_paths_length_integral"])
        self.assertFalse(metadata["minimum_external_additions_proved"])
        self.assertFalse(metadata["complete_E_n_cover"])
        self.assertEqual(metadata["new_official_chains_added"], 0)
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "augmentation.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(eia.verify_witness(path)["orders_checked"], [11, 40])
            changed = copy.deepcopy(self.analysis)
            changed["case_regression"][0]["added_vertices"] += 1
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(eia.VerificationError):
                eia.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(eia.verify_witness(WITNESS),
                         self.analysis["closed_formula_regression"])

    def test_optimized_mode_and_overwrite_refusal(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/external_integral_augmentation.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/external_integral_augmentation.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")


if __name__ == "__main__":
    unittest.main()
