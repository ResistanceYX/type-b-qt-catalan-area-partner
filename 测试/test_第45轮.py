#!/usr/bin/env python3
"""第 45 轮：主轨道精确占用分类与绕行链的最优保真度。"""

from __future__ import annotations

import copy
import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from typeb.chains import affine_disjointness as ad
from typeb.rowmotion import band_detour as bd
from typeb.rowmotion import band_refinement as br
from typeb.chains import companion_sequence as companion
from typeb.rowmotion import orbit_fidelity as of
from typeb.core import research


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/orbit-fidelity.json"
COMMITTED_HASH = "5fc08714b66512a9c4c1c3ef81aa878c81076ee9823472be43485789df86c446"


class RoundFortyFiveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = of.build_analysis(12, 80)

    def test_orbit_E_and_area_formulas(self):
        for n in range(1, 51):
            self.assertEqual(len(br.principal_orbit(n)), 2 * n)
            for r in range(2 * n):
                word = br.principal_word(n, r)
                e = of.orbit_e_count(n, r)
                area = of.orbit_area_from_e(n, r)
                self.assertEqual(word.count("E"), e)
                self.assertEqual(research.area(word), area)
                self.assertEqual(area, n * n - e * e - (e if r % 2 else 0))
                self.assertIn((r, area), of.orbit_area_pairs(n, e))
            self.assertEqual(sum(len(of.orbit_area_pairs(n, e)) for e in range(n + 1)), 2 * n)

    def test_canonical_high_E_exclusion_and_two_word_checks(self):
        for n in range(9, 81):
            self.assertEqual(of.canonical_orbit_area_matches(n), [2 * n - 6, 2 * n - 5])
            records = of.verify_canonical_orbit_exclusion(n)
            self.assertFalse(records[0]["canonical_word_equal"])
            self.assertTrue(records[1]["canonical_word_equal"])
            layers = bd.canonical_e_layers(n)
            for e in range(4, n):
                lo, _ = layers[e]
                orbit_upper_area = n * n - e * e
                self.assertEqual(lo - orbit_upper_area, e * (e - 3) // 2)
                self.assertGreater(lo, orbit_upper_area)
        for n in range(9, 13):
            base = companion.canonical_base(n)
            self.assertNotEqual(br.principal_word(n, 2 * n - 6), base[n * n - 9 - 2])
            self.assertEqual(br.principal_word(n, 2 * n - 5), base[-1])

    def test_exact_old_tail_classification(self):
        certificates = self.analysis["old_tail_certificates"]
        self.assertEqual(certificates["same_E_pairs"], 174)
        self.assertEqual(certificates["pair_records_sha256"],
                         "41407a870a2d7a25fa0c851a707f39e60fbb8ebed2f2bf8f6d9b9c577921e96e")
        self.assertEqual(certificates["pairs_not_proved_infeasible"], {
            "W_2n-7": ["102:W"], "W_2n-6": ["102:W"],
            "W_2n-5": [], "W_2n-4": [],
        })
        segment = bd.orbit_segments()[0]
        self.assertFalse(ad.prove_segment_pair(segment, segment, 10)["real_infeasible"])

    def test_optimal_detour_fidelity_and_order_nine_exception(self):
        rows = self.analysis["case_regression"]
        self.assertEqual([row["n"] for row in rows], [9, 10, 11, 12])
        self.assertEqual(rows[0]["occupied_count"], 1)
        self.assertEqual(rows[0]["detour_kept_count"], 15)
        self.assertEqual(rows[0]["compatibility_upper_bound"], 17)
        self.assertFalse(rows[0]["detour_attains_upper_bound"])
        for n, row in zip(range(10, 13), rows[1:]):
            self.assertEqual([x["r"] for x in row["occupied_by_nonprincipal_chains"]],
                             [2 * n - 7, 2 * n - 6, 2 * n - 5])
            self.assertEqual(row["detour_kept_count"], 2 * n - 3)
            self.assertEqual(row["compatibility_upper_bound"], 2 * n - 3)
            self.assertTrue(row["detour_attains_upper_bound"])

    def test_deterministic_witness_tampering_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_official_family_modified"])
        self.assertFalse(metadata["order_nine_detour_attains_upper_bound"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "fidelity.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(of.verify_witness(path)["same_E_pairs"], 174)
            changed = copy.deepcopy(self.analysis)
            changed["case_regression"][1]["detour_kept_count"] += 1
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            with self.assertRaises(of.VerificationError):
                of.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(of.verify_witness(WITNESS), self.analysis["old_tail_certificates"])


if __name__ == "__main__":
    unittest.main()
