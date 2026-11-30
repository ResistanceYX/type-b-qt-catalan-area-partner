#!/usr/bin/env python3
"""第 47 轮：主轨道与单格根轨道之间的饱和 N 块运输。"""

from __future__ import annotations

import copy
import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from typeb.rowmotion import band_refinement as br
from typeb.rowmotion import orbit_transport as ot
from typeb.core import research
from typeb.rowmotion import singleton_orbit as so


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/orbit-transport.json"
COMMITTED_HASH = "779bb871b834b47c8625c5217c7b50b5141eaa31159345f7123c1d0e6899651e"


class RoundFortySevenTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = ot.build_analysis(10, 60)

    def test_EN_covers_are_exactly_positive_block_shifts(self):
        for n in range(1, 6):
            for word in research.enumerate_paths(n):
                blocks = ot.blocks_of_word(word)
                covers = research.local_covers(word)
                same_E = [image for image in covers if image.count("E") == word.count("E")]
                shifted = [so.word_from_blocks(ot.shift_block(blocks, k))
                           for k in range(1, len(blocks)) if blocks[k] > 0]
                self.assertEqual(set(same_E), set(shifted))
                self.assertEqual(len(same_E), len(shifted))
                for image in same_E:
                    self.assertEqual(research.area(image), research.area(word) + 1)

    def test_transport_endpoints_lengths_and_areas(self):
        for n in range(1, 31):
            row = ot.verify_chain_formulas(n)
            self.assertEqual(row["edges_with_multiplicity"], 2 * n * (n - 1))
            self.assertEqual(row["vertices_with_multiplicity"], 2 * n * n)
            for t in range(2 * n):
                chain = ot.transport_chain(n, t)
                lower, upper = ot.transport_endpoints(n, t)
                self.assertEqual((chain[0], chain[-1]), (lower, upper))
                self.assertEqual(len(chain) - 1, ot.transport_length(n, t))
                self.assertEqual(research.area(upper) - research.area(lower), len(chain) - 1)
                for left, right in zip(chain, chain[1:]):
                    self.assertIn(right, research.local_covers(left))

    def test_exact_overlap_classification_and_disjoint_components(self):
        for n in range(3, 13):
            row = ot.verify_transport_case(n)
            self.assertEqual(row["unique_edges"], (n - 1) * (2 * n - 1))
            self.assertEqual(row["unique_vertices"], (n - 1) * (2 * n + 1))
            self.assertEqual(row["repeated_edges"], n - 1)
            self.assertEqual(row["shared_vertex_excess"], n + 1)
            chains = ot.disjoint_transport_chains(n)
            self.assertEqual(len(chains), 2 * n - 2)
            vertices = [word for chain in chains for word in chain]
            self.assertEqual(len(vertices), len(set(vertices)))
            self.assertEqual(len(vertices), (n - 1) * (2 * n + 1))
            self.assertEqual(sum(len(chain) - 1 for chain in chains), (n - 1) * (2 * n - 1))

    def test_order_two_exception_and_zero_area_anchor(self):
        chains = [ot.transport_chain(2, t) for t in range(4)]
        self.assertEqual(chains[0], chains[2])
        self.assertEqual(chains[1], chains[3])
        self.assertEqual(ot.verify_transport_case(2)["unique_vertices"], 4)
        for n in range(2, 31):
            last = ot.transport_chain(n, 2 * n - 1)
            self.assertEqual(last[0], "NE" * n)
            self.assertEqual(research.area(last[0]), 0)
            self.assertEqual(len(last), n * (n - 1) // 2 + 1)
            self.assertLess(len(last), n * n + 1)
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["rank_symmetric_target_string_family"])
        self.assertFalse(metadata["old_official_family_modified"])
        self.assertFalse(metadata["official_coverage_changed"])

    def test_deterministic_witness_tampering_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        self.assertTrue(metadata["finite_regressions_are_not_general_proofs"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "transport.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(ot.verify_witness(path)["orders_checked"], [11, 60])
            changed = copy.deepcopy(self.analysis)
            changed["case_regression"][3]["unique_vertices"] += 1
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            with self.assertRaises(ot.VerificationError):
                ot.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(ot.verify_witness(WITNESS), self.analysis["closed_formula_regression"])


if __name__ == "__main__":
    unittest.main()
