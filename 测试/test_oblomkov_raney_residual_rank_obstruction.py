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
MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_raney_residual_rank_obstruction.py"
INDEPENDENT_PATH = ROOT / "测试/只读OblomkovRaney残项秩障碍验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-raney-residual-rank-obstruction.json"
EXPECTED_WITNESS_SHA256 = "38927d65f30f23cfb79f877e512b9f98bf5ea60d7ead0af138af36865eb1b0f3"
EXPECTED_MAIN_SHA256 = "3f0c27d961940e9161fdb6e539c931784eba37a3ec6920ba0693ef728129cfc5"
EXPECTED_INDEPENDENT_SHA256 = "5f271d6a214a2b83da604bf837f6fbf51b1b7ecf9c688058e74b9fa2b2af7efd"


def load_module():
    spec = importlib.util.spec_from_file_location("round241_residual_rank", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class ResidualRankObstructionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = load_module()
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_witness_is_canonical_and_scope_is_exact(self):
        self.assertEqual(len(self.raw), 35772)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual(self.saved["round"], 241)
        self.assertEqual(self.saved["section"], 247)
        boundary = self.saved["scope_boundary"]
        self.assertIn("word/profile-resolved", boundary)
        self.assertIn("collapsed Q(x)-rank remains undecided", boundary)
        self.assertIn("infinitely Q-independent", boundary)
        self.assertIn("do not sum", boundary)
        self.assertIn("arbitrary-k kernel formula", boundary)
        self.assertIn("round 242", boundary)

    def test_02_depth_two_weights_and_wrapped_primitive_family(self):
        for k in (3, 4, 7):
            for n in range(5):
                for A in self.m.dyck_words(n):
                    self.assertEqual(self.m.depth_two_omega_exponent(k, A),
                                     self.m.depth_two_omega_exponent_direct(k, A))
            for m in (2, 3, 5, 8):
                row = self.m.wrapped_primitive_exponents(k, m)
                self.assertEqual(row["omega_G_exponent"], -4 * k - 3 * m - 4)
                self.assertEqual(row["omega_G10_exponent"], -4 * k - 3 * m - 2)
                self.assertEqual(row["jump_exponent"], 2)

    def test_03_lifted_stair_measurements_and_unique_maximum_determinant(self):
        for n in range(2, 10):
            self.assertTrue(self.m.stair_coordinate_uniqueness(n))
        for m in (2, 3, 5, 8):
            for n in range(2, m + 5):
                direct = self.m.depth_two_omega_exponent_direct(
                    3, self.m.wrapped_primitive(m) + self.m.stair_word(n))
                self.assertEqual(self.m.stair_coefficient_exponent(3, m, n), direct)
        for rows in ((2, 5), (2, 5, 8), (2, 5, 8, 11), (2, 5, 8, 11, 14)):
            certificate = self.m.monomial_determinant_certificate(3, rows)
            self.assertTrue(certificate["determinant_nonzero"])
            self.assertEqual(certificate["determinant_maximum_coefficient"], 1)
            self.assertEqual(certificate["unique_maximizing_permutation"],
                             list(range(len(rows))))

    def test_04_collapsed_coefficient_is_not_replaced_by_stair_summand(self):
        guard = self.saved["collapsed_coefficient_guard_example"]
        complete = self.m.primitive_coefficient_direct(3, 2, 3)
        self.assertEqual(complete, { -20: 1, -19: 1 })
        self.assertEqual(self.m.stair_coefficient_exponent(3, 2, 3), -20)
        self.assertEqual(len(complete), 2)
        self.assertTrue(guard["complete_coefficient_is_not_a_monomial"])
        self.assertTrue(self.saved["regressions"]["generic_lifted_rank"][
            "collapsed_generic_Qx_rank_not_decided_here"])

    def test_05_specialized_g_and_three_coordinate_range_classes(self):
        for m in (2, 3, 5):
            for n in range(m + 4):
                for A in self.m.dyck_words(n):
                    self.assertEqual(self.m.specialized_g(m, A),
                                     self.m.specialized_g_direct(m, A))
                    self.assertEqual(self.m.specialized_exponent(3, m, A),
                                     self.m.specialized_exponent_direct(3, m, A))
        row = self.m.specialized_classification_case(4, 3, 7)
        stair = self.m.stair_word(4)
        self.assertEqual(row["unique_minimum_source"], [stair, 1])
        self.assertEqual(self.m.specialized_g(3, stair), 12)
        self.assertEqual(self.m.specialized_g(4, stair), 11)
        self.assertEqual(set(row["class_counts"]),
                         {"M_at_most_m", "M_equals_m_plus_1", "M_at_least_m_plus_2"})

    def test_06_complete_adjacent_differences_and_triangular_pivots(self):
        for k, m, maximum in ((3, 2, 6), (4, 3, 7), (7, 6, 8)):
            direct = self.m.adjacent_difference_truncated(k, m, maximum, True)
            predicted = self.m.adjacent_difference_truncated(k, m, maximum, False)
            self.assertEqual(direct, predicted)
            lead = -4 * k + 2 * m + 9
            self.assertEqual(min(direct), lead)
            self.assertEqual(direct[lead], 1)
            residual = self.m.adjacent_residual_difference_truncated(k, m, maximum, True)
            residual_lead = -4 * k + 2 * m + 11
            self.assertEqual(min(residual), residual_lead)
            self.assertEqual(residual[residual_lead], -1)
        base = self.m.specialized_series_truncated(3, 2, 4, True)
        self.assertEqual(min(base), -8)
        self.assertEqual(base[-8], 1)
        residual_base = self.m.primitive_residual_truncated(3, 2, 4, True)
        self.assertEqual(min(residual_base), -6)
        self.assertEqual(residual_base[-6], -1)

    def test_07_saved_regression_counts_and_four_end_outputs(self):
        summary = self.saved["verification_summary"]
        expected = {
            "depth_two_weight_word_checks": 69,
            "wrapped_primitive_rows": 12,
            "isolated_stair_exponent_checks": 88,
            "stair_coordinate_uniqueness_checks": 8,
            "lifted_determinant_systems": 6,
            "maximum_determinant_size": 5,
            "specialized_classification_words": 4935,
            "direct_specialized_g_checks": 9870,
            "adjacent_difference_systems": 4,
        }
        for key, value in expected.items():
            self.assertEqual(summary[key], value, key)
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_raney_residual_rank_obstruction"])
                else:
                    command.append(str(path))
                environment = None
                if use_module:
                    import os
                    environment = dict(os.environ)
                    environment["PYTHONPATH"] = str(ROOT / "src")
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, self.raw)

    def test_08_refuse_overwrite_detect_tampering_and_keep_one_witness(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 242
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-raney-residual-rank-obstruction*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_rounds_236_through_240_and_strict_boundary(self):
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
            "src/typeb/transport/oblomkov_raney_profile_transport.py": "0015f86733796f86c7be054043f7ebcf61b5db521bb66765869d8394f597cb16",
            "测试/只读OblomkovRaney剖面运输验证.py": "e536c425cd7c33dfbe7b559cafea49e99548391269d4709383c82d8e058e7729",
            "见证/运输/oblomkov-raney-profile-transport.json": "c1c243639cbd438c9425040376cf0cb9d4d246eea0ee47716bddb228e1cb559f",
        }
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)
        self.assertTrue(self.saved["verification_summary"][
            "finite_computation_is_not_arbitrary_order_proof"])
        self.assertNotIn("original_problem_solved = true", self.saved["scope_boundary"])


if __name__ == "__main__":
    unittest.main()
