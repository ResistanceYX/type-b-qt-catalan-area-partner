from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import oblomkov_raney_orbit_initial_zerocut as initial


class OrbitInitialZeroCutTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = initial.build_analysis()
        cls.raw = initial.DEFAULT_WITNESS.read_bytes()

    def test_01_witness_is_canonical_and_scope_is_exact(self):
        self.assertEqual(self.raw, initial.canonical_bytes(self.analysis))
        self.assertEqual(json.loads(self.raw), self.analysis)
        self.assertEqual(self.analysis["metadata"]["round"], 238)
        self.assertTrue(self.analysis["metadata"]["initial_single_block_weight_law_proved"])
        self.assertTrue(self.analysis["metadata"]["marked_zero_cut_prefix_factorization_proved"])
        self.assertFalse(self.analysis["metadata"]["suffix_generating_function_closed"])
        self.assertFalse(self.analysis["metadata"]["arbitrary_k_kernel_formula_proved"])

    def test_02_depth_boundary_t_equals_d_is_not_truncated(self):
        expected = (-4, ())
        self.assertEqual(initial.orbit_H_form(2, 1, "1010", 1, {}), expected)
        self.assertEqual(initial.single_block_initial_form(2, 1, "1010", {}), expected)
        self.assertEqual(initial.initial_coordinate_form(2, 1, "1010", {}), expected)

    def test_03_single_block_and_coordinateForms_agree_with_environment(self):
        k, d, D = 3, 6, "11001010"
        environment = {-2: "10", 2: "1100"}
        actual = initial.orbit_H_form(k, d, D, 1, environment)
        self.assertEqual(initial.single_block_initial_form(k, d, D, environment), actual)
        self.assertEqual(initial.initial_coordinate_form(k, d, D, environment), actual)
        R, A, T = initial.split_initial(D)
        self.assertEqual((R, A, T), ("1010", "10", "101010"))
        vectors = []
        for j in range(4):
            cut_D = initial.marked_zero_cut_word(T, j)
            vectors.append(initial.single_block_initial_form(k, d, cut_D, environment)[1])
        self.assertEqual(vectors, [actual[1]] * 4)

    def test_04_zero_cut_round_trip_and_component_counts(self):
        for T in ("", "10", "1010", "101100"):
            components = initial.dyck_components(T)
            for j in range(len(components) + 1):
                D = initial.marked_zero_cut_word(T, j)
                R, A, reconstructed = initial.split_initial(D)
                self.assertEqual(reconstructed, T)
                self.assertEqual(len(initial.dyck_components(D)), j + 1)
                self.assertEqual(len(initial.dyck_components(A)), len(components) - j)
                self.assertEqual(R, "".join(components[:j]))

    def test_05_prefix_orbit_and_full_signed_residual(self):
        k, d, T, j = 3, 6, "101100", 2
        environment = {-2: "1010", 2: "10"}
        D, predicted = initial.zero_cut_orbit_forms(k, d, T, j, environment)
        direct = [initial.orbit_H_form(k, d, D, r, environment) for r in range(1, j + 2)]
        self.assertEqual(predicted, direct)
        self.assertEqual(initial.direct_orbit_residual(predicted),
                         initial.summation_by_parts_orbit_residual(predicted))
        R, A, _ = initial.split_initial(D)
        self.assertEqual(initial.suffix_separated_residual_form(k, d, R, A, environment),
                         initial.direct_orbit_residual(direct))

    def test_06_saved_regression_counts(self):
        summary = self.analysis["evidence_summary"]
        self.assertEqual(summary["systematic_initial_weight_matches"], 1008)
        self.assertEqual(summary["larger_initial_weight_matches"], 260)
        self.assertEqual(summary["marked_zero_cut_round_trips"], 196)
        self.assertEqual(summary["prefix_state_weight_matches"], 410)
        self.assertEqual(summary["full_residual_polynomial_matches"], 220)
        self.assertTrue(summary["finite_computation_is_not_arbitrary_k_proof"])

    def test_07_naive_rotation_counterexamples_are_exact(self):
        rows = self.analysis["naive_rotation_obstructions"]["rows"]
        self.assertEqual([row["D"] for row in rows], ["110010", "101100"])
        self.assertEqual(rows[0]["actual_H"], [-3, []])
        self.assertEqual(rows[0]["naive_rotated_initial_H"],
                         [-5, [["L", 4, 1], ["R", 3, 1]]])
        self.assertEqual(rows[1]["actual_H"], [-4, []])
        self.assertEqual(rows[1]["naive_rotated_initial_H"], [-3, []])

    def test_08_scalar_suffix_obstruction_is_exact(self):
        obstruction = self.analysis["scalar_suffix_obstruction"]
        rows = obstruction["rows"]
        self.assertTrue(obstruction["same_n_area_U"])
        self.assertFalse(obstruction["n_area_U_scalar_suffix_reduction_sufficient"])
        self.assertEqual([(row["semilength"], row["area"], row["U"]) for row in rows],
                         [(5, 5, 3), (5, 5, 3)])
        self.assertEqual([row["concatenation_cross_kappa"] for row in rows], [3, 4])
        self.assertEqual([row["single_block_weight_at_k6_d12"][0] for row in rows], [-10, -9])

    def test_09_independent_end_matches_main_end(self):
        command = [sys.executable, "-W", "error",
                   str(ROOT / "测试" / "只读OblomkovRaney轨道初值与零切口验证.py")]
        result = subprocess.run(command, cwd=ROOT, check=True, capture_output=True).stdout
        self.assertEqual(result, self.raw)

    def test_10_refuse_overwrite_detect_tampering_and_preserve_old_witnesses(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            path.write_bytes(self.raw)
            with self.assertRaises(initial.VerificationError):
                initial.write_new({}, path)
            initial.verify_witness(path)
            path.write_bytes(self.raw + b" ")
            with self.assertRaises(initial.VerificationError):
                initial.verify_witness(path)
        expected = {
            "src/typeb/transport/oblomkov_raney_orbit_coordinate_jump.py":
                "131cf1fdf5201ff4372459be7a7f79ee760fe518fc8ff02df5af93479e25759f",
            "测试/只读OblomkovRaney轨道坐标跳跃验证.py":
                "612ada09cd4ef247fe411e8204a505c850f440e5cecb0e4e3cbaa490bcab8117",
            "见证/运输/oblomkov-raney-orbit-coordinate-jump.json":
                "5a4c8cbe129ff82b6238bb204bac4ae4b9037a5592d41362c5a1c2eab4d09e2b",
            "src/typeb/transport/oblomkov_raney_kernel_recursion.py":
                "2fdbd6775e4696e83bd5ec496ea813a3e1552e28c0f69577222d6c4eddaaa3b4",
            "测试/只读OblomkovRaney核递归验证.py":
                "77bbd5b1a1c6d0d20619393cc81e577c77056110ceb0a095296a1a0972ffc2b5",
            "见证/运输/oblomkov-raney-kernel-recursion.json":
                "a8b5303d933f9fcf8ae104f5b19d48864eb37f4ab310c6e1951dbe35fbffdb61",
        }
        for name, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        self.assertFalse(self.analysis["metadata"]["next_round_started"])
        self.assertIn("six central cycles plus two cross repairs", self.analysis["scope_boundary"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
