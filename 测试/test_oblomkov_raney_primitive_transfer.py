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

from typeb.transport import oblomkov_raney_primitive_transfer as transfer


class PrimitiveTransferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = transfer.build_analysis()
        cls.raw = transfer.DEFAULT_WITNESS.read_bytes()

    def test_01_witness_is_canonical_and_scope_is_exact(self):
        self.assertEqual(self.raw, transfer.canonical_bytes(self.analysis))
        self.assertEqual(json.loads(self.raw), self.analysis)
        metadata = self.analysis["metadata"]
        self.assertEqual(metadata["round"], 239)
        self.assertTrue(metadata["primitive_transfer_law_proved"])
        self.assertTrue(metadata["same_block_orbit_product_law_proved"])
        self.assertTrue(metadata["normalized_double_context_recursion_proved"])
        self.assertTrue(metadata["corrected_partial_and_full_prefix_transport_proved"])
        self.assertFalse(metadata["suffix_generating_function_closed"])
        self.assertFalse(metadata["all_component_discrete_derivative_sum_closed"])
        self.assertFalse(metadata["residual_telescoping_proved"])
        self.assertFalse(metadata["arbitrary_k_kernel_formula_proved"])

    def test_02_primitive_transfer_low_depth_and_external_vector(self):
        low = transfer.primitive_transfer_forms(2, 1, "1100", "10", {})
        self.assertEqual(low, ((0, ()), (0, ())))
        normalized = transfer.normalized_primitive_transfer_forms(2, 1, "1100", "10", {})
        self.assertEqual(normalized, ((-3, ()), (-3, ())))
        environment = {-2: "10", 2: "1100"}
        left, right = transfer.primitive_transfer_forms(3, 6, "1100", "1010", environment)
        self.assertEqual(left, right)
        self.assertEqual(left, (40, (("L", 5, 1), ("R", 4, 1))))
        normalized = transfer.normalized_primitive_transfer_forms(
            3, 6, "1100", "1010", environment)
        self.assertEqual(normalized[0], normalized[1])
        self.assertEqual(normalized[0][0], -4)
        self.assertEqual(normalized[0][1], (("L", 5, 1), ("R", 4, 1)))

    def test_03_same_block_orbit_initial_and_full_residual(self):
        k, d, D = 3, 6, "11001010"
        environment = {-2: "1010", 2: "10"}
        expected = [(33, ()), (31, ()), (29, ())]
        predicted = transfer.same_block_orbit_forms(k, d, D, environment)
        direct = [transfer.orbit_H_form(k, d, D, r, environment) for r in range(1, 4)]
        self.assertEqual(predicted, expected)
        self.assertEqual(predicted, direct)
        self.assertEqual(predicted[0], transfer.single_block_initial_form(k, d, D, environment))
        self.assertEqual(transfer.direct_orbit_residual(predicted),
                         transfer.direct_orbit_residual(direct))

    def test_04_corrected_exponent_and_minimal_component_boundary(self):
        left, right = transfer.partial_prefix_transport_forms(2, 1, "110010", "", 2, {})
        self.assertEqual(left, right)
        self.assertEqual(left, (-3, ()))
        self.assertEqual(transfer.prefix_transport_alpha(transfer.dyck_components("110010"), 2), 1)
        left, right = transfer.partial_prefix_transport_forms(2, 1, "1100", "", 1, {})
        self.assertEqual(left, right)
        self.assertEqual(left, (-5, ()))
        self.assertEqual(transfer.prefix_transport_alpha(transfer.dyck_components("1100"), 1), -1)
        failure = self.analysis["prefix_transport_regression"]["first_old_exponent_failure"]
        self.assertEqual(failure["R"], "110010")
        self.assertEqual(failure["old_exponent"], 0)
        self.assertEqual(failure["corrected_exponent"], 1)
        self.assertEqual(failure["left"], [-3, []])
        self.assertEqual(failure["unshifted_right"], [-4, []])

    def test_05_double_context_and_prefix_series_q_shifts(self):
        environment = {-2: "1010", 2: "1100"}
        left, right = transfer.primitive_context_recursion_truncated(
            3, 6, "1100", "10", "1100", environment, 3)
        self.assertEqual(left, right)
        self.assertTrue(left)
        for R in ("", "1100", "110010"):
            for p in range(transfer.component_count(R) + 1):
                left, right = transfer.prefix_transport_series_truncated(
                    3, 6, R, p, environment, 2)
                self.assertEqual(left, right)

    def test_06_first_return_system_preserves_new_right_contexts(self):
        environment = {-2: "1010", 2: "1100"}
        for X in ("", "10", "1100", "1010"):
            direct = transfer.context_series_truncated(3, 6, "", X, environment, 3)
            rhs = transfer.first_return_series_truncated(3, 6, X, environment, 3)
            self.assertEqual(direct, rhs)
            self.assertTrue(any(key[0] > 0 for key in rhs))
        regression = self.analysis["first_return_regression"]
        self.assertTrue(regression["new_right_contexts_XQ_are_not_collapsed"])
        self.assertEqual(regression["first_return_system_matches"], 15)

    def test_07_full_prefix_common_factor_shortcut_is_refuted(self):
        obstruction = self.analysis["residual_factor_obstruction"]
        self.assertFalse(obstruction["general_common_factor_claim_valid"])
        self.assertEqual(obstruction["orbit_residual_factor"], "F_R=x^2*(J_E(1100)-1)")
        self.assertEqual(obstruction["J_E_of_unique_component"],
                         [1, [["L", 4, -1], ["R", 3, -1]]])
        self.assertEqual(obstruction["full_residual_terms"], [
            {"constant": 2, "external_vector": [], "coefficient": -1},
            {"constant": 3,
             "external_vector": [["L", 4, -1], ["R", 3, -1]],
             "coefficient": 1},
        ])
        self.assertIn("does not prove", obstruction["scope"])

    def test_08_saved_regression_counts_and_correction_boundary(self):
        summary = self.analysis["evidence_summary"]
        self.assertEqual(summary["systematic_direct_and_normalized_transfer_cases"], 2016)
        self.assertEqual(summary["larger_direct_transfer_cases"], 1620)
        self.assertEqual(summary["same_block_orbits"], 220)
        self.assertEqual(summary["same_block_state_weights"], 410)
        self.assertEqual(summary["partial_prefix_transport_terms"], 352)
        self.assertEqual(summary["primitive_double_context_systems"], 72)
        self.assertEqual(summary["prefix_transport_series_systems"], 66)
        self.assertEqual(summary["first_return_truncated_systems"], 15)
        self.assertEqual(summary["rejected_old_exponent_failures"], 32)
        self.assertTrue(summary["finite_computation_is_not_arbitrary_k_proof"])

    def test_09_independent_end_matches_main_end(self):
        command = [sys.executable, "-W", "error",
                   str(ROOT / "测试" / "只读OblomkovRaney本原转移验证.py")]
        result = subprocess.run(command, cwd=ROOT, check=True, capture_output=True).stdout
        self.assertEqual(result, self.raw)

    def test_10_refuse_overwrite_detect_tampering_and_preserve_old_witnesses(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            path.write_bytes(self.raw)
            with self.assertRaises(transfer.VerificationError):
                transfer.write_new({}, path)
            transfer.verify_witness(path)
            path.write_bytes(self.raw + b" ")
            with self.assertRaises(transfer.VerificationError):
                transfer.verify_witness(path)
        expected = {
            "src/typeb/transport/oblomkov_raney_kernel_recursion.py":
                "2fdbd6775e4696e83bd5ec496ea813a3e1552e28c0f69577222d6c4eddaaa3b4",
            "测试/只读OblomkovRaney核递归验证.py":
                "77bbd5b1a1c6d0d20619393cc81e577c77056110ceb0a095296a1a0972ffc2b5",
            "见证/运输/oblomkov-raney-kernel-recursion.json":
                "a8b5303d933f9fcf8ae104f5b19d48864eb37f4ab310c6e1951dbe35fbffdb61",
            "src/typeb/transport/oblomkov_raney_orbit_coordinate_jump.py":
                "131cf1fdf5201ff4372459be7a7f79ee760fe518fc8ff02df5af93479e25759f",
            "测试/只读OblomkovRaney轨道坐标跳跃验证.py":
                "612ada09cd4ef247fe411e8204a505c850f440e5cecb0e4e3cbaa490bcab8117",
            "见证/运输/oblomkov-raney-orbit-coordinate-jump.json":
                "5a4c8cbe129ff82b6238bb204bac4ae4b9037a5592d41362c5a1c2eab4d09e2b",
            "src/typeb/transport/oblomkov_raney_orbit_initial_zerocut.py":
                "2018279a85dcab677dea752170aaa2cfa8b2ecd474f658adccbd3cd3a282b55a",
            "测试/只读OblomkovRaney轨道初值与零切口验证.py":
                "1aaef03e2653b409c043082bba6861dd9a26b2cc931e4e44e59f51e428bfb904",
            "见证/运输/oblomkov-raney-orbit-initial-zerocut.json":
                "6b852cf3bdd5567d54b071697f020a07aa2c59170f47420806a0d50da41a0c6e",
        }
        for name, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        self.assertFalse(self.analysis["metadata"]["next_round_started"])
        self.assertIn("six central cycles plus two cross repairs",
                      self.analysis["scope_boundary"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
