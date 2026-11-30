#!/usr/bin/env python3
"""第 50 轮：完整诱导覆盖、入口亏格与最小路径覆盖。"""

from __future__ import annotations

import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.rowmotion import half_poset_extension as hpe
from typeb.rowmotion import induced_path_cover as ipc
from typeb.core import research
from typeb.rowmotion import terminal_shadow as ts


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/induced-path-cover.json"
COMMITTED_HASH = "4c64e92202bceb7e23ccdf5e912613b343e91518a4c6bd81c1520b95bf226a2c"


class RoundFiftyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = ipc.build_analysis(10, 40)

    def test_complete_induced_edge_classification(self):
        for n in range(5, 11):
            row = ipc.verify_edge_classification(n)
            families = ipc.expected_edge_families(n)
            self.assertEqual(row["vertices"], (5 * n * n - n - 6) // 2)
            self.assertEqual(len(families["old_additional"]), n)
            self.assertEqual(len(families["additional_cross"]), 3)
            self.assertEqual(row["order_five_additional_edges"], 2 if n == 5 else 0)
            expected_count = (5 * n * n + 3 * n + 2) // 2 + (2 if n == 5 else 0)
            self.assertEqual(row["edges"], expected_count)
            self.assertEqual(ipc.induced_cover_edges(n), ipc.expected_induced_edges(n))
        for n in range(5, 9):
            components = ts.transport_components(n)
            A, C3 = components["A"], components["C3"]
            self.assertIn(C3[0], research.local_covers(A[-1]))
            R, P = components[f"C{2*n-4}"], components[f"C{2*n-3}"]
            for i in range(1, n):
                self.assertIn(P[i - 1], research.local_covers(R[i]))

    def test_sources_and_uniform_entry_certificate(self):
        for n in range(5, 17):
            row = ipc.verify_sources_and_entry_certificate(n)
            self.assertEqual(row["sources"], 2 * n - 6)
            self.assertEqual(row["certificate_vertices"], 2 * n + 2)
            self.assertEqual(row["certificate_predecessors"], 5)
            self.assertEqual(row["entry_deficiency"], 2 * n - 3)
            X, predecessors = ipc.entry_certificate(n)
            self.assertEqual(len(X), 2 * n + 2)
            self.assertEqual(len(predecessors), 5)

    def test_optimal_cover_contains_the_round49_longest_chain(self):
        for n in range(5, 13):
            cover = ipc.optimal_path_cover(n)
            row = ipc.verify_optimal_path_cover(n)
            self.assertEqual(len(cover), 2 * n - 3)
            self.assertEqual(cover[0], hpe.half_poset_chain(n))
            self.assertEqual(len(cover[0]), n * n + 1)
            self.assertEqual(row["minimum_saturated_path_cover"], 2 * n - 3)
            self.assertTrue(row["round49_2n_minus_2_cover_is_nonminimal"])
            self.assertEqual(len(hpe.extended_path_cover(n)), 2 * n - 2)
            flat = [word for path in cover for word in path]
            self.assertEqual(len(flat), len(set(flat)))
            self.assertEqual(set(flat), set(ipc.extended_vertices(n)))
            for path in cover:
                for left, right in zip(path, path[1:]):
                    self.assertIn(right, research.local_covers(left))

    def test_independent_finite_matching_cross_check(self):
        # This is only a finite cross-check.  The theorem uses the entry
        # deficiency certificate and the explicit cover, not this computation.
        for n in range(5, 10):
            adjacency = {word: [] for word in ipc.extended_vertices(n)}
            for left, right in ipc.induced_cover_edges(n):
                adjacency[left].append(right)
            matched_right = {}

            def augment(left, seen):
                for right in adjacency[left]:
                    if right in seen:
                        continue
                    seen.add(right)
                    if right not in matched_right or augment(matched_right[right], seen):
                        matched_right[right] = left
                        return True
                return False

            matching = 0
            for left in sorted(adjacency):
                matching += int(augment(left, set()))
            finite_minimum = len(adjacency) - matching
            self.assertEqual(finite_minimum, 2 * n - 3)
            self.assertEqual(finite_minimum, len(ipc.optimal_path_cover(n)))

    def test_deterministic_witness_tampering_hash_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_official_family_modified"])
        self.assertEqual(metadata["minimum_path_cover_for_n_at_least_5"], "2n-3")
        self.assertTrue(metadata["round49_2n_minus_2_cover_nonminimal"])
        self.assertEqual(metadata["new_official_chains_added"], 0)
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "cover.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(ipc.verify_witness(path)["orders_checked"], [11, 40])
            changed = copy.deepcopy(self.analysis)
            changed["case_regression"][1]["optimal_cover"]["paths"] += 1
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(ipc.VerificationError):
                ipc.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(ipc.verify_witness(WITNESS), self.analysis["closed_formula_regression"])

    def test_optimized_mode_and_overwrite_refusal(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/induced_path_cover.py", "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/induced_path_cover.py", "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")


if __name__ == "__main__":
    unittest.main()
