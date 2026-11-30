#!/usr/bin/env python3
"""第27轮构造、精确消元和证据边界的回归测试。"""

from __future__ import annotations

import unittest

from typeb.chains import affine_disjointness as affine
from typeb.chains import m3_chains as current


class RoundTwentySevenTest(unittest.TestCase):
    def test_counts_and_disjointness(self):
        expected = {
            6: (18, 448, 153),
            7: (18, 648, 153),
            8: (19, 939, 171),
            9: (21, 1372, 210),
            10: (22, 1824, 231),
        }
        for n, counts in expected.items():
            with self.subTest(n=n):
                case = current.extended_case(n, enumerate_legal=False)
                self.assertEqual(
                    (len(case["chains"]), case["combined_vertices"],
                     len(case["pairwise_intersections"])),
                    counts,
                )
                self.assertFalse(case["complete_decomposition"])
                self.assertFalse(case["complete_stable_zone"])

    def test_root_coordinate_and_closed_forms(self):
        rows = current.verify_extensions(8)
        self.assertEqual(len(rows), 8)
        self.assertTrue(all(row["closed_form_matches"] for row in rows))
        self.assertTrue(all(row["coordinate_and_root_algorithms_match"] for row in rows))

    def test_m3_parameters_and_order_six_status(self):
        rows = current.verify_m3_parameters(8)
        self.assertEqual(len(rows), 6)
        six = [row for row in rows if row["n"] == 6]
        self.assertEqual([row["partition"] for row in six], [[3, 1], [3]])
        stable = current.order_six_stable_status()
        self.assertEqual(stable["stable_strings_realized"], 12)
        self.assertEqual(stable["remaining_multiset"], [])
        self.assertFalse(stable["stable_partition_formula_proved"])

    def test_affine_certificate_counts(self):
        certificate = affine.prove_all_disjoint()
        self.assertEqual(certificate["same_E_segment_pairs"], 1008)
        self.assertEqual(certificate["new_new_same_E_pairs"], 157)
        self.assertEqual(certificate["new_unchanged_same_E_pairs"], 851)
        self.assertEqual(sum(row["E"] == 3 for row in certificate["pair_certificates"]), 833)
        self.assertEqual(sum(row["E"] == 2 for row in certificate["pair_certificates"]), 175)
        self.assertTrue(all(row["real_infeasible"] for row in certificate["pair_certificates"]))

    def test_fourier_motzkin_never_reverses_inequality(self):
        # x>=1 and -x>=0 are inconsistent.  A sign-flipping normalization bug
        # once hid this contradiction, so keep a minimal non-path regression.
        constraints = [
            {None: affine.Fraction(-1), "x": affine.Fraction(1)},
            {"x": affine.Fraction(-1)},
        ]
        self.assertTrue(affine._fm_infeasible(constraints, ["x"]))
        normalized = dict(affine._canonical_constraint({None: -1, "x": -2}))
        self.assertLess(normalized[None], 0)
        self.assertLess(normalized["x"], 0)

    def test_affine_segments_match_actual_tails_at_order_ten(self):
        rows = current.verify_segment_transcription(10)
        self.assertEqual(rows[0]["segments_expanded"], 87)
        self.assertEqual(rows[0]["words_compared"], 340)

    def test_discovery_diagnostics_are_not_nonexistence_claims(self):
        diagnostics = current.fixed_family_diagnostics()
        self.assertTrue(diagnostics["discovery_only_not_general_proof"])
        self.assertEqual(
            diagnostics["final_order_six_joint_allocation"]["status"], "feasible"
        )
        self.assertEqual(
            diagnostics["final_order_six_joint_allocation"]["variables"], 3952
        )


if __name__ == "__main__":
    unittest.main()
