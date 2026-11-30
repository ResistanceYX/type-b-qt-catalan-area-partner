#!/usr/bin/env python3
"""第 49 轮：半 poset 列延拓、精确交点与顶部秩级截口。"""

from __future__ import annotations

import copy
import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from typeb.rowmotion import band_refinement as br
from typeb.rowmotion import half_poset_extension as he
from typeb.rowmotion import orbit_transport as ot
from typeb.chains import principal_chains as pc
from typeb.core import research
from typeb.rowmotion import singleton_orbit as so


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/half-poset-extension.json"
COMMITTED_HASH = "ed3e4f54404558e7f8b7ace0cb531b1d9b375779f51603fca5eabc3faa58efc7"


class RoundFortyNineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = he.build_analysis(10, 40)

    def test_column_tail_and_all_area_ranks(self):
        for n in range(3, 9):
            chain = he.half_poset_chain(n)
            B = ot.transport_chain(n, 2 * n - 1)
            tail = he.column_tail(n)
            self.assertEqual(chain[:len(B)], B)
            self.assertEqual(chain[len(B):], tail)
            self.assertEqual(len(chain), n * n + 1)
            self.assertEqual(len(set(chain)), n * n + 1)
            self.assertEqual([research.area(word) for word in chain], list(range(n * n + 1)))
            self.assertEqual(len(tail), n * (n + 1) // 2)
            self.assertEqual(research.area(tail[0]), n * (n - 1) // 2 + 1)
            self.assertEqual(research.area(tail[-1]), n * n)
            for left, right in zip(chain, chain[1:]):
                self.assertIn(right, research.local_covers(left))
            roots = set(he.column_root_order(n))
            self.assertEqual(roots, set(research.root_poset_cells(n) - he.lower_half_ideal(n)))

    def test_not_old_principal_or_pure_band_refinement(self):
        for n in range(3, 11):
            chain = he.half_poset_chain(n)
            W1 = br.principal_word(n, 1)
            self.assertNotIn(W1, chain)
            self.assertIn(W1, br.refined_word_chain(n))
            self.assertNotEqual(chain[1], pc.principal_chain(n)[1])
            self.assertNotEqual(chain, pc.principal_chain(n))
            self.assertNotEqual(chain, br.refined_word_chain(n))

    def test_exact_intersections_and_small_order_exceptions(self):
        for n in range(3, 16):
            tail = he.column_tail(n)
            owner = he.transport_owner(n)
            actual = [word for word in tail if word in owner]
            self.assertEqual(actual, he.expected_tail_intersections(n))
            if n in (3, 4):
                self.assertEqual(len(actual), 3)
            else:
                self.assertEqual(len(actual), 2)
                self.assertEqual(actual, [he.top_cut_words(n)["X"], he.top_cut_words(n)["Z"]])
            B = set(ot.transport_chain(n, 2 * n - 1))
            full_intersection = set(he.half_poset_chain(n)) & set(owner)
            self.assertEqual(full_intersection, B | set(actual))

    def test_top_filter_cut_and_optimal_two_intersections(self):
        for n in range(3, 8):
            paths = research.enumerate_paths(n)
            words = he.top_cut_words(n)
            rank_four = {word for word in paths if research.area(word) == n * n - 4}
            rank_two = {word for word in paths if research.area(word) == n * n - 2}
            self.assertEqual(rank_four, {words["X"], words["Y"]})
            self.assertEqual(rank_two, {words["Z"]})
            owner = he.transport_owner(n)
            self.assertTrue({words["X"], words["Y"], words["Z"]} <= set(owner))
        for row in self.analysis["case_regression"] + []:
            n = row["n"]
            if n >= 5:
                self.assertEqual(row["intersections"]["tail_intersection_count"], 2)
                self.assertTrue(row["intersections"]["optimal_for_n_at_least_5"])
        for n in range(5, 9):
            cover = he.extended_path_cover(n)
            report = he.verify_extended_path_cover(n)
            self.assertEqual(report["paths"], 2 * n - 2)
            self.assertEqual(report["new_tail_vertices"], n * (n + 1) // 2 - 2)
            self.assertEqual(len(cover[0]), n * n + 1)
            self.assertFalse(report["minimum_path_count_claimed"])
        self.assertEqual(self.analysis["closed_formula_regression"]
                         ["minimum_tail_intersection_formula_for_n_at_least_5"], 2)
        self.assertEqual(self.analysis["closed_formula_regression"]
                         ["extended_union_path_cover_formula_for_n_at_least_5"], "2n-2")

    def test_deterministic_witness_tampering_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_official_family_modified"])
        self.assertFalse(metadata["disjoint_extension_avoiding_other_transport_components_exists"])
        self.assertEqual(metadata["new_official_chains_added"], 0)
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "extension.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(he.verify_witness(path)["orders_checked"], [11, 40])
            changed = copy.deepcopy(self.analysis)
            changed["case_regression"][2]["intersections"]["tail_intersection_count"] += 1
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(he.VerificationError):
                he.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(he.verify_witness(WITNESS), self.analysis["closed_formula_regression"])


if __name__ == "__main__":
    unittest.main()
