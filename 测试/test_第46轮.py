#!/usr/bin/env python3
"""第 46 轮：单格根行运动轨道的显式字、生成元、面积与周期。"""

from __future__ import annotations

import copy
import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from typeb.rowmotion import central_dynamics as cd
from typeb.core import research
from typeb.rowmotion import singleton_orbit as so


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/singleton-orbit.json"
COMMITTED_HASH = "e4d2fb6de855d0a09e2dc49742ed45c3cf2b99d90cf4e78a89f70a31b48560e1"


class RoundFortySixTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = so.build_analysis(10, 60)

    def test_closed_words_E_counts_and_areas(self):
        summary = self.analysis["closed_formula_regression"]
        self.assertEqual(summary["words_checked"], 3660)
        self.assertEqual(summary["distinct_words_checked"], 3658)
        for n in range(1, 31):
            for t in range(2 * n):
                word = so.singleton_word(n, t)
                blocks = so.singleton_blocks(n, t)
                e = len(blocks) - 1
                so.validate_path_word(n, word)
                self.assertEqual(word, so.word_from_blocks(blocks))
                self.assertEqual(e, so.singleton_e_count(n, t))
                block_area = n * n - e * (e + 1) // 2 - sum(
                    i * a for i, a in enumerate(blocks)
                )
                self.assertEqual(block_area, research.area(word))
                self.assertEqual(block_area, so.singleton_area(n, t))
                if 1 <= t <= 2 * n - 2:
                    self.assertEqual(e, n - t // 2)

    def test_root_ideals_generators_and_independent_rowmotion(self):
        rows = self.analysis["transition_regression"]
        self.assertEqual([row["n"] for row in rows], list(range(1, 11)))
        self.assertEqual(sum(row["transitions"] for row in rows), 110)
        for n in range(1, 11):
            words = so.singleton_orbit(n)
            poset = research.root_poset_cells(n)
            below, _ = cd.relation_data(poset)
            for t, word in enumerate(words):
                ideal = research.path_cells(word)
                following = research.path_cells(words[(t + 1) % (2 * n)])
                self.assertEqual(ideal, so.closed_ideal(n, t))
                outside = poset - ideal
                minimal = frozenset(p for p in outside if not (below[p] & outside))
                self.assertEqual(minimal, so.expected_generators(n, t))
                self.assertEqual(so.generated_ideal(n, minimal), following)
                self.assertEqual(cd.rowmotion(ideal, poset, below), following)

    def test_prefix_sweep_is_the_root_order_downset(self):
        for n in range(1, 11):
            poset = research.root_poset_cells(n)
            for t in range(2 * n):
                generators = so.expected_generators(n, t)
                direct = frozenset(
                    q for q in poset
                    if any(q[0] >= a and q[1] <= b for a, b in generators)
                )
                self.assertEqual(so.generated_ideal(n, generators), direct)

    def test_period_and_order_two_exception(self):
        for n in range(1, 61):
            words = so.singleton_orbit(n)
            self.assertEqual(len(set(words)), so.singleton_period(n))
            self.assertEqual(so.singleton_period(n), 2 if n == 2 else 2 * n)
        words = so.singleton_orbit(2)
        self.assertEqual(words, ["NENN", "NNEE", "NENN", "NNEE"])
        self.assertEqual(research.path_cells(words[0]), frozenset({(1, 2)}))
        for n in range(3, 16):
            self.assertNotIn(so.singleton_word(n, 0), set(__import__("typeb.rowmotion.band_refinement", fromlist=["principal_orbit"]).principal_orbit(n)))

    def test_deterministic_witness_tampering_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_official_family_modified"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        self.assertTrue(metadata["finite_regressions_are_not_general_proofs"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "singleton.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(so.verify_witness(path)["words_checked"], 3660)
            changed = copy.deepcopy(self.analysis)
            changed["transition_regression"][2]["period"] = 5
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            with self.assertRaises(so.VerificationError):
                so.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(so.verify_witness(WITNESS), self.analysis["closed_formula_regression"])


if __name__ == "__main__":
    unittest.main()
