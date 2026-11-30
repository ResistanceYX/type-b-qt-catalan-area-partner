#!/usr/bin/env python3
"""第 48 轮：完整 N 块覆盖、末步影子与增广图路径覆盖障碍。"""

from __future__ import annotations

import copy
import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from typeb.rowmotion import orbit_transport as ot
from typeb.core import research
from typeb.rowmotion import terminal_shadow as ts


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/terminal-shadow.json"
COMMITTED_HASH = "7dbb315ad916a03130dcc97443f72df6a71940ec4873a3fcc28f657e9087cf14"


class RoundFortyEightTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = ts.build_analysis(10, 40)

    def test_complete_block_cover_coordinates(self):
        row = self.analysis["block_cover_regression"]
        self.assertEqual(row["paths_checked"], 1274)
        self.assertEqual(row["covers_checked"], 3579)
        self.assertEqual(row["terminal_covers_checked"], 637)
        for n in range(1, 6):
            for word in research.enumerate_paths(n):
                self.assertEqual(set(ts.all_block_covers(word)), set(research.local_covers(word)))
                if word.endswith("E"):
                    blocks = ot.blocks_of_word(word)
                    image = ts.terminal_block_cover(blocks)
                    self.assertEqual(image[-1], blocks[-2] + 1)
                    self.assertEqual(research.area(ts.terminal_cover(word)), research.area(word) + 1)

    def test_exact_terminal_shadow_classification(self):
        for n in range(3, 13):
            graph = ts.build_augmented_graph(n)
            self.assertEqual(len(graph["terminal_records"]), 3 * n - 3)
            self.assertEqual(len(graph["all_edges"]), 2 * (n * n - 1))
            self.assertEqual(graph["terminal_records"], ts.expected_terminal_records(n))
            A, B = graph["components"]["A"], graph["components"]["B"]
            for i in range(2 * n - 2):
                self.assertEqual(ts.terminal_cover(B[i]), A[i])
            P = graph["components"][f"C{2*n-3}"]
            Q = graph["components"][f"C{2*n-2}"]
            for i in range(1, n):
                self.assertEqual(ts.terminal_cover(P[i]), Q[i - 1])

    def test_path_cover_lower_bound_and_terminal_switches(self):
        for n in range(3, 9):
            graph = ts.build_augmented_graph(n)
            components = graph["components"]
            A, B = components["A"], components["B"]
            P = components[f"C{2*n-3}"]
            Q = components[f"C{2*n-2}"]
            other = [chain for label, chain in components.items()
                     if label not in {"A", "B", f"C{2*n-3}", f"C{2*n-2}"}]
            ts.verify_path_cover(graph, [[B[0]] + A, B[1:], P, Q] + other)
            ts.verify_path_cover(graph, [A, B, P[:2] + Q, P[2:]] + other)
            ts.verify_path_cover(graph, [[B[0]] + A, B[1:], P[:2] + Q, P[2:]] + other)

    def test_zero_area_anchor_and_corrected_obstruction(self):
        for n in range(3, 41):
            bound = max(n * (n - 1) // 2 + 1, 2 * n - 1)
            self.assertLess(bound, n * n + 1)
            zero = ot.transport_endpoints(n, 2 * n - 1)[0]
            self.assertEqual(zero, "NE" * n)
            self.assertEqual(research.area(zero), 0)
        for row in self.analysis["case_regression"]:
            n = row["n"]
            self.assertEqual(row["zero_area_path_vertex_upper_bound"],
                             max(n * (n - 1) // 2 + 1, 2 * n - 1))
        # A general string has c=2m+L-1=n^2-2r, not necessarily c=n^2.
        n, m, L, r = 2, 1, 1, 1
        self.assertEqual(2 * m + L - 1, n * n - 2 * r)
        self.assertNotEqual(2 * m + L - 1, n * n)
        self.assertTrue(self.analysis["metadata"]["round_47_center_obstruction_corrected"])

    def test_deterministic_witness_tampering_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["zero_area_longest_string_realizable_inside_augmented_graph"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "shadow.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(ts.verify_witness(path)["orders_checked"], [11, 40])
            changed = copy.deepcopy(self.analysis)
            changed["case_regression"][0]["internal_terminal_edges"] += 1
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(ts.VerificationError):
                ts.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(ts.verify_witness(WITNESS), self.analysis["closed_formula_regression"])


if __name__ == "__main__":
    unittest.main()
