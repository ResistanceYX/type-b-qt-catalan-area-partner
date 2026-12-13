from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_raney_profile_transport.py"
INDEPENDENT_PATH = ROOT / "测试/只读OblomkovRaney剖面运输验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-raney-profile-transport.json"
EXPECTED_WITNESS_SHA256 = "c1c243639cbd438c9425040376cf0cb9d4d246eea0ee47716bddb228e1cb559f"
EXPECTED_MAIN_SHA256 = "0015f86733796f86c7be054043f7ebcf61b5db521bb66765869d8394f597cb16"
EXPECTED_INDEPENDENT_SHA256 = "e536c425cd7c33dfbe7b559cafea49e99548391269d4709383c82d8e058e7729"


def load_module():
    spec = importlib.util.spec_from_file_location("round240_profile_transport", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class ProfileTransportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = load_module()
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_witness_is_canonical_and_scope_is_exact(self):
        self.assertEqual(len(self.raw), 24944)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual(self.saved["round"], 240)
        self.assertEqual(self.saved["section"], 246)
        boundary = self.saved["scope_boundary"]
        self.assertIn("does not evaluate", boundary)
        self.assertIn("does not exclude every non-coordinate basis", boundary)
        self.assertIn("arbitrary-k kernel formula", boundary)
        self.assertIn("round 241", boundary)

    def test_02_bilateral_profile_factorization_with_external_forms(self):
        environment = self.m.filtered_environment(3, 6, {-2: "1010", 2: "1100"})
        for Y, X in (("", ""), ("1100", "10"), ("101100", "1100")):
            direct, predicted = self.m.profile_factorization_truncated(
                3, 6, Y, X, environment, 3)
            self.assertEqual(direct, predicted)
            self.assertTrue(any(key[3] for key in direct))

    def test_03_transport_profile_invariance_at_every_cut(self):
        for k, d, R in ((2, 1, "110010"), (2, 4, "1110001010"),
                        (3, 6, "1101001100"), (4, 3, "101100")):
            baseline, transported = self.m.profile_invariance_truncated(k, d, R, {}, 3)
            self.assertTrue(transported)
            for series in transported:
                self.assertEqual(series, baseline)

    def test_04_common_prefix_basis_matches_direct_jump_transport(self):
        environment = self.m.filtered_environment(3, 6, {-2: "1010", 2: "1100"})
        for R in ("", "1100", "110010", "1110001010"):
            for p in range(len(self.m.dyck_components(R)) + 1):
                left, right = self.m.common_prefix_transport_truncated(
                    3, 6, R, p, environment, 3)
                self.assertEqual(left, right)

    def test_05_double_index_geometric_and_common_basis_forms(self):
        environment = self.m.filtered_environment(4, 3, {-3: "10", 3: "10"})
        for R in ("10", "1100", "110010", "1110001010"):
            direct_forms, geometric_forms = self.m.double_index_geometric_forms(
                4, 3, R, environment)
            self.assertEqual(direct_forms, geometric_forms)
            direct, common = self.m.double_index_common_series_truncated(
                4, 3, R, environment, 2)
            self.assertEqual(direct, common)

    def test_06_complete_coefficient_truncation_obstruction(self):
        for k, m in ((2, 1), (3, 2), (5, 4), (7, 6)):
            row = self.m.truncation_obstruction_case(k, m)
            self.assertEqual(row["common_low_coordinates"], list(range(1, m + 1)))
            self.assertEqual(row["left_coefficient_minimum_x_degree"], -2 * k)
            self.assertEqual(row["right_coefficient_minimum_x_degree"], -2 * k + 1)
            self.assertEqual(row["left_minimum_coefficient"], 1)
            self.assertTrue(row["complete_coefficients_differ"])

    def test_07_zero_u_uniqueness_and_coordinate_lower_bound(self):
        for n in range(1, 8):
            zero = [word for word in self.m.dyck_words(n)
                    if self.m.statistics(word)["U"] == 0]
            self.assertEqual(zero, ["1" * n + "0" * n])
        for m in range(1, 5):
            stair, left, right = self.m.wrapped_contexts(m)
            n = m + 1
            for A in self.m.primitive_words(n):
                self.assertGreaterEqual(self.m.concatenation_cross(A, left), 2 * n - 1)
                self.assertGreaterEqual(self.m.concatenation_cross(A, right), 2 * n - 1)

    def test_08_saved_regression_counts_and_independent_end(self):
        summary = self.saved["verification_summary"]
        self.assertEqual(summary["profile_factorization_systems"], 92)
        self.assertEqual(summary["profile_factorization_terms"], 1220)
        self.assertEqual(summary["transport_R_systems"], 44)
        self.assertEqual(summary["transport_cuts"], 114)
        self.assertEqual(summary["double_index_systems"], 36)
        self.assertEqual(summary["ordered_r_s_pairs"], 76)
        self.assertEqual(summary["complete_truncation_counterexamples"], 16)
        for optimization in (False, True):
            command = [sys.executable]
            if optimization:
                command.append("-O")
            command.append(str(INDEPENDENT_PATH))
            output = subprocess.check_output(command, cwd=ROOT)
            self.assertEqual(output, self.raw)

    def test_09_refuse_overwrite_and_detect_tampering(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 241
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)

    def test_10_preserve_rounds_236_through_239_and_strict_boundary(self):
        expected = {
            "src/typeb/transport/oblomkov_raney_kernel_recursion.py": "2fdbd6775e4696e83bd5ec496ea813a3e1552e28c0f69577222d6c4eddaaa3b4",
            "测试/只读OblomkovRaney核递归验证.py": "77bbd5b1a1c6d0d20619393cc81e577c77056110ceb0a095296a1a0972ffc2b5",
            "见证/运输/oblomkov-raney-kernel-recursion.json": "a8b5303d933f9fcf8ae104f5b19d48864eb37f4ab310c6e1951dbe35fbffdb61",
            "src/typeb/transport/oblomkov_raney_orbit_coordinate_jump.py": "131cf1fdf5201ff4372459be7a7f79ee760fe518fc8ff02df5af93479e25759f",
            "测试/只读OblomkovRaney轨道坐标跳跃验证.py": "612ada09cd4ef247fe411e8204a505c850f440e5cecb0e4e3cbaa490bcab8117",
            "见证/运输/oblomkov-raney-orbit-coordinate-jump.json": "5a4c8cbe129ff82b6238bb204bac4ae4b9037a5592d41362c5a1c2eab4d09e2b",
            "src/typeb/transport/oblomkov_raney_orbit_initial_zerocut.py": "2018279a85dcab677dea752170aaa2cfa8b2ecd474f658adccbd3cd3a282b55a",
            "测试/只读OblomkovRaney轨道初值与零切口验证.py": "1aaef03e2653b409c043082bba6861dd9a26b2cc931e4e44e59f51e428bfb904",
            "见证/运输/oblomkov-raney-orbit-initial-zerocut.json": "6b852cf3bdd5567d54b071697f020a07aa2c59170f47420806a0d50da41a0c6e",
            "src/typeb/transport/oblomkov_raney_primitive_transfer.py": "d1442a05a8f3b6f7ab99b2bff2782e223dc9b01acb683314a798a1b781636c86",
            "测试/只读OblomkovRaney本原转移验证.py": "73aa5c6d1d84f8f93319472f361b9ac73be8022fc2177d4a9e9eafff18d1dd2f",
            "见证/运输/oblomkov-raney-primitive-transfer.json": "fe2e3433e4c85a3afe2dbfc6cd50169e52b0485469292bf961d5ceea459cd80c",
        }
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)
        self.assertTrue(self.saved["verification_summary"]["finite_computation_is_not_arbitrary_order_proof"])
        self.assertNotIn("original_problem_solved = true", self.saved["scope_boundary"])


if __name__ == "__main__":
    unittest.main()
