from __future__ import annotations

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_one_component_triangle.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度一分量三角验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-one-component-triangle.json"
EXPECTED_WITNESS_SHA256 = "b901166a7de8b496c09adeb945877af3fa5c87687254786463e0c222ecf4fe7f"
EXPECTED_MAIN_SHA256 = "317124c6e91a9fe1d5832460c4cdf4d29bf1b1f9036186e7caa2581d3d58d27e"
EXPECTED_INDEPENDENT_SHA256 = "b1ec2049df161a714458d9ada100a695ea1041d5f73a20d5c5008f1e343e1c07"


def load_module():
    spec = importlib.util.spec_from_file_location("round246_component_triangle", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class DepthOneComponentTriangleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = load_module()
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 101412)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["section"]), (246, 252))
        boundary = self.saved["scope_boundary"]
        self.assertIn("does not prove that the common value", boundary)
        self.assertIn("Fixed-source", boundary)
        self.assertIn("empty-P", boundary)
        self.assertIn("No round 247", boundary)
        self.assertFalse(self.saved["exact_formula"]["common_target_value_proved"])
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)

    def test_02_cycle_inverse_weights_and_return_counts(self):
        checked = mismatches = 0
        for m in range(1, 8):
            for D in self.m.dyck_words(m):
                c = self.m.components(D)
                for j in range(1, c + 1):
                    row = self.m.cycle_certificate(D, j)
                    self.assertEqual(self.m.primitive_cycle_inverse(row["z"]), (D, j))
                    self.assertEqual(row["z_U"], row["D_U"] + j)
                    self.assertEqual(row["alpha"], j)
                    self.assertEqual(row["return_M"] - 1, j - 1)
                    self.assertEqual(row["return_components"], c - j)
                    self.assertEqual(self.m.components(row["L"]), j - 1)
                    self.assertEqual(self.m.components(row["R"]), c - j)
                    mismatches += int(not row["source_polynomials_equal"])
                    checked += 1
        self.assertEqual((checked, mismatches), (1429, 1232))

    def test_03_component_shear_bijection_inverse_and_q_identity(self):
        terms = 0
        for c in range(1, 41):
            row = self.m.shear_certificate(c)
            self.assertTrue(row["bijection_verified"])
            self.assertTrue(row["inverse_verified"])
            expected = c * (c + 1) // 2
            self.assertEqual((row["A_domain_size"], row["B_domain_size"]), (expected, expected))
            terms += expected
        self.assertEqual(terms, 11480)

    def test_04_per_dyck_closure_is_not_per_source_closure(self):
        checked = mismatches = terms = 0
        for m in range(1, 7):
            for D in self.m.dyck_words(m):
                A, B = self.m.collections.Counter(), self.m.collections.Counter()
                for j in range(1, self.m.components(D) + 1):
                    row = self.m.cycle_certificate(D, j)
                    A.update(self.m.from_sparse(row["A_polynomial"]))
                    B.update(self.m.from_sparse(row["B_polynomial"]))
                    mismatches += int(not row["source_polynomials_equal"])
                    checked += 1
                triangle = self.m.triangle_polynomial(D)
                self.assertEqual(A, triangle, D)
                self.assertEqual(B, triangle, D)
                terms += sum(triangle.values())
        self.assertEqual((checked, mismatches, terms), (428, 363, 804))

    def test_05_saved_counts_and_target_value_boundary(self):
        expected = {
            "orders": 9, "balanced_words": 66196, "dyck_words": 6917,
            "depth_one_source_words": 16795, "cycle_records": 16795,
            "triangle_terms": 35072, "per_source_mismatch_records": 14739,
            "per_dyck_defects": 0, "cross_branch_rows": 8,
            "component_shear_rows": 30,
        }
        for key, value in expected.items():
            self.assertEqual(self.saved["verification_summary"][key], value, key)
        summary = self.saved["verification_summary"]
        self.assertTrue(summary["all_finite_marked_defects_vanish"])
        self.assertTrue(summary["all_finite_cross_branch_defects_vanish"])
        self.assertTrue(summary["all_finite_common_target_defects_vanish"])
        self.assertTrue(summary["finite_target_comparison_is_not_arbitrary_order_target_proof"])
        for row in self.saved["finite_depth_one_census"]:
            self.assertEqual(row["direct_A_defect"], [])
            self.assertEqual(row["direct_B_defect"], [])
            self.assertEqual(row["common_target_value_defect"], [])
            self.assertTrue(row["direct_definitions_replayed"])

    def test_06_explicit_examples_and_cross_branch_polynomials(self):
        examples = self.saved["explicit_examples"]
        self.assertEqual(examples["empty_P_slice"]["signed_defect"], [[2, -1], [3, 1]])
        self.assertFalse(examples["empty_P_slice"]["independent_CQ_slice_closed"])
        rows = examples["fixed_D_1010_source_rows"]
        self.assertEqual([(row["z"], row["A_polynomial"], row["B_polynomial"]) for row in rows], [
            ("1001", [[2, 1]], [[2, 1], [3, 1]]),
            ("0101", [[3, 1], [4, 1]], [[4, 1]]),
        ])
        self.assertEqual(examples["fixed_D_1010_triangle"], [[2, 1], [3, 1], [4, 1]])
        self.assertEqual(examples["m2_common_polynomial"], [[1, 1], [2, 1], [3, 1], [4, 1]])
        for row in self.saved["finite_cross_branch_census"]:
            self.assertEqual(row["A2_minus_x_B1"], [])
            self.assertEqual(row["A2_minus_three_shifted_common"], [])
            self.assertEqual(row["B1_minus_two_shifted_common"], [])

    def test_07_four_end_canonical_outputs(self):
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_one_component_triangle"])
                else:
                    command.append(str(path))
                environment = dict(os.environ) if use_module else None
                if use_module:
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
            changed["round"] = 247
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob("oblomkov-depth-one-component-triangle*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_rounds_236_through_245(self):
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
            "src/typeb/transport/oblomkov_raney_residual_rank_obstruction.py": "3f0c27d961940e9161fdb6e539c931784eba37a3ec6920ba0693ef728129cfc5",
            "测试/只读OblomkovRaney残项秩障碍验证.py": "5f271d6a214a2b83da604bf837f6fbf51b1b7ecf9c688058e74b9fa2b2af7efd",
            "见证/运输/oblomkov-raney-residual-rank-obstruction.json": "38927d65f30f23cfb79f877e512b9f98bf5ea60d7ead0af138af36865eb1b0f3",
            "src/typeb/transport/oblomkov_raney_slot_expansion.py": "21db20535865082f48357ce04f4dfc578802fb29065092f946ebc09aa36b55f1",
            "测试/只读OblomkovRaney槽位展开验证.py": "c42232f875f65cae937096ab7121f63aff9da26e85f0b9b811d6c690a60778d7",
            "见证/运输/oblomkov-raney-slot-expansion.json": "c8b9c02d44c53a30f873aefe9abcfcf3fb6f630a9938dbbd6f8e3bb9beaad066",
            "src/typeb/transport/oblomkov_raney_cycle_transport_defect.py": "72add40d8994a0e1721c4da6a15349f2206c94d18e2220459c96bf99175aaa71",
            "测试/只读OblomkovRaney循环运输缺陷验证.py": "f645f48a8a018b51850b19211500166fc709f9094b58e5a5dc81744525260f61",
            "见证/运输/oblomkov-raney-cycle-transport-defect.json": "0440023a3fb108ad138c0ed188448594a184eb1b2635c2ddc7d6da6d3cc27243",
            "src/typeb/transport/oblomkov_raney_return_transport_defect.py": "8f32355cfbbd93b5945acca9d2f50171a9bda5a9185c18e1aed888db0e099e4b",
            "测试/只读OblomkovRaney返回运输缺陷验证.py": "07c6e806f7e0b59cce960ff96ed5818462316a57f3d9209acaba8fb49ea0185d",
            "见证/运输/oblomkov-raney-return-transport-defect.json": "6ae2dda7add7fddf5ffbdbb85d4863b4f5ed94e3dab420b22300b04a44063f6c",
            "src/typeb/transport/oblomkov_marked_catalan_spine.py": "d3071dbd148a8a3354761ddd15ca05288cd7fc0a800502e50f8a61d8921d063c",
            "测试/只读Oblomkov标记Catalan脊椎验证.py": "d22d9d5c006d38caad539bd6f7e0cbe9a1a3c930311a329da5b49a1b0873c12c",
            "见证/运输/oblomkov-marked-catalan-spine.json": "fdfefa3592f8c512143f5f0978894e8c8c8acad1294db710485d8efc2dea9fed",
        }
        self.assertEqual(len(expected), 30)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
