#!/usr/bin/env python3
"""第 44 轮：非纯斜带主链绕行、E 层排除与任意阶不相交证书。"""

from __future__ import annotations

import copy
import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from typeb.chains import affine_disjointness as ad
from typeb.rowmotion import band_detour as bd
from typeb.chains import companion_sequence as companion
from typeb.chains import m3_chains
from typeb.core import research


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/band-detour.json"
COMMITTED_HASH = "048aaadc2787a9d8797307b72cdafd681f8e330218c358764c0ecfc9ab3fd3c9"


class RoundFortyFourTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = bd.build_analysis(12, 80)

    def test_root_order_saturation_and_closed_E_layers(self):
        for n in range(9, 21):
            roots = bd.detour_root_order(n)
            bd.validate_linear_extension(n, roots)
            chain = bd.detour_word_chain(n)
            self.assertEqual(len(chain), n * n + 1)
            self.assertEqual([research.area(word) for word in chain], list(range(n * n + 1)))
            for e, (lo, hi) in bd.detour_e_layers(n).items():
                self.assertEqual([word.count("E") for word in chain[lo:hi + 1]], [e] * (hi - lo + 1))
        formulas = self.analysis["closed_formula_regression"]
        self.assertEqual(formulas["orders_checked"], [9, 80])
        self.assertTrue(formulas["all_detour_E_layer_formulas_checked"])
        self.assertTrue(formulas["canonical_E_layer_formulas_checked"])

    def test_canonical_interval_intersection_and_four_words(self):
        for n in range(9, 81):
            records = bd.canonical_alignment(n)
            self.assertEqual([row["area_minus_n_squared"] for row in records], [-14, -9, -8, -6])
            self.assertEqual([row["E_count"] for row in records], [4, 3, 3, 2])
            for row in records:
                self.assertNotEqual(row["candidate_first_N_block"], row["canonical_first_N_block"])
        for n in range(9, 13):
            canonical = companion.canonical_base(n)
            candidate = bd.detour_word_chain(n)
            for row in bd.canonical_alignment(n):
                area = n * n + row["area_minus_n_squared"]
                self.assertEqual(canonical[area - 2], row["canonical_word"])
                self.assertEqual(candidate[area], row["candidate_word"])

    def test_exact_affine_certificates_and_orbit_occupation(self):
        certificates = self.analysis["affine_certificates"]
        self.assertEqual(certificates["candidate_low_E_segments"], 11)
        self.assertEqual(certificates["old_and_changed_tail_segments"], 87)
        self.assertEqual(certificates["candidate_same_E_pairs"], 493)
        self.assertTrue(certificates["candidate_all_real_infeasible"])
        self.assertEqual(certificates["candidate_pair_records_sha256"],
                         "6d7a376cbf1d59d9130474ad60a08070f04d7338654e30dc76e25b83ad9b8c55")
        self.assertEqual(certificates["orbit_same_E_pairs"], 174)
        self.assertEqual(certificates["orbit_pairs_not_proved_infeasible"], {
            "W_2n-7": ["102:W"], "W_2n-6": ["102:W"],
            "W_2n-5": [], "W_2n-4": [],
        })
        # A same-coordinate control must remain feasible; the test cannot pass by
        # an elimination routine that indiscriminately reports infeasibility.
        segment = bd.candidate_segments()[0]
        self.assertFalse(ad.prove_segment_pair(segment, segment, 10)["real_infeasible"])

    def test_alternative_family_preserves_old_chains_parameters_and_coverage(self):
        for n, row in zip(range(9, 13), self.analysis["case_regression"]):
            parameters, alternative = bd.alternative_family(n)
            old = m3_chains.extended_chains(n)
            self.assertEqual(alternative[1:], old[1:])
            self.assertEqual(alternative[0][:2], old[0][:2])
            self.assertTrue(all(word.startswith("NN") for word in alternative[0][2:]))
            self.assertNotEqual(alternative[0], old[0])
            self.assertEqual(len(alternative), n + 12)
            self.assertEqual(row["combined_vertices"], n ** 3 + 11 * n * n - 28 * n + 4)
            self.assertEqual(row["canonical_key_words_checked_against_root_construction"], 4)
            self.assertTrue(row["candidate_pairwise_disjoint_from_all_nonprincipal_chains"])
            self.assertEqual(parameters, m3_chains.expected_parameters(n))

    def test_deterministic_witness_replay_tampering_and_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_official_family_modified"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        self.assertEqual(metadata["canonical_same_area_same_E_offsets"], [-14, -9, -8, -6])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "detour.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(bd.verify_witness(path)["candidate_same_E_pairs"], 493)
            changed = copy.deepcopy(self.analysis)
            changed["closed_formula_regression"]["canonical_same_area_same_E_area_offsets"] = [-14]
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            with self.assertRaises(bd.VerificationError):
                bd.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(bd.verify_witness(WITNESS), self.analysis["affine_certificates"])


if __name__ == "__main__":
    unittest.main()
