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
MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_marked_catalan_spine.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov标记Catalan脊椎验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-marked-catalan-spine.json"
EXPECTED_WITNESS_SHA256 = "fdfefa3592f8c512143f5f0978894e8c8c8acad1294db710485d8efc2dea9fed"
EXPECTED_MAIN_SHA256 = "d3071dbd148a8a3354761ddd15ca05288cd7fc0a800502e50f8a61d8921d063c"
EXPECTED_INDEPENDENT_SHA256 = "d22d9d5c006d38caad539bd6f7e0cbe9a1a3c930311a329da5b49a1b0873c12c"


def load_module():
    spec = importlib.util.spec_from_file_location("round245_marked_catalan_spine", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class MarkedCatalanSpineTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = load_module()
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 204889)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["section"]), (245, 251))
        boundary = self.saved["scope_boundary"]
        self.assertIn("common-spine signed sum is not proved", boundary)
        self.assertIn("does not refute aggregate equality", boundary)
        self.assertIn("Pure rotations cannot change", boundary)
        self.assertIn("No candidate 234.A-B", boundary)
        self.assertIn("No round 246", boundary)
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)

    def test_02_spine_bijection_inverse_and_B_coverage(self):
        checked = 0
        for m in range(1, 6):
            for d in range(1, m + 1):
                seen_B = set()
                for A in self.m.words(m):
                    if self.m.depth(A) != d:
                        continue
                    for mark in range(len(self.m.minimum_cuts(A))):
                        row = self.m.a_mark_to_spine(A, mark)
                        restored = self.m.b_mark_to_spine(row["B"], row["B_cut"])
                        for key in ("C", "X", "Y", "Q", "A", "A_mark", "B", "B_cut", "B_mark"):
                            self.assertEqual(restored[key], row[key], (key, row, restored))
                        self.assertEqual(row["A_mark"], self.m.components(row["Q"]))
                        self.assertEqual(row["B_mark"], row["r"] - 1)
                        seen_B.add((row["B"], row["B_cut"]))
                        checked += 1
                expected = {(B, cut) for B in self.m.words(m) if self.m.depth(B) == d
                            for cut in self.m.return_decomposition(B)["cuts"]}
                self.assertEqual(seen_B, expected)
        self.assertEqual(checked, 441)

    def test_03_single_zero_coordinate_kernel_and_component_counts(self):
        checked = nonzero = 0
        for m in range(1, 6):
            for A in self.m.words(m):
                if self.m.depth(A) < 1:
                    continue
                for mark in range(len(self.m.minimum_cuts(A))):
                    row = self.m.a_mark_to_spine(A, mark)
                    C, X, Y, Q = (row[key] for key in ("C", "X", "Y", "Q"))
                    row2 = self.m.coordinate_certificate(C, X, Y, Q)
                    self.assertEqual(row2["delta_U_A_minus_B"],
                                     self.m.statistics(A)["U"] - self.m.statistics(row["B"])["U"])
                    self.assertEqual(row2["A_exponent"], row["A_exponent"])
                    self.assertEqual(row2["B_exponent"], row["B_exponent"])
                    self.assertEqual(row2["N1_Q"], self.m.components(Q))
                    self.assertEqual(row2["N1_C"], self.m.components(C))
                    self.assertEqual(row2["N1_suffix_P"], row["r"] - 1)
                    nonzero += int(row2["residual_B_minus_A"] != 0)
                    checked += 1
        self.assertEqual((checked, nonzero), (441, 315))

    def test_04_unique_multiple_minimum_branches_and_rotation_obstacle(self):
        cross = 0
        for n in range(1, 7):
            for word in self.m.words(n):
                r = self.m.depth(word)
                if r < 1:
                    continue
                parent = self.m.first_valley_parent(word)
                multiplicity = len(self.m.minimum_cuts(word))
                expected_parent_depth = r - 1 if multiplicity == 1 else r
                self.assertEqual(self.m.depth(parent), expected_parent_depth, (word, parent))
            for r in range(2, n + 1):
                unique = {w: self.m.statistics(w)["U"] for w in self.m.words(n)
                          if self.m.depth(w) == r and len(self.m.minimum_cuts(w)) == 1}
                shifted = {}
                for w in self.m.words(n):
                    if self.m.depth(w) == r - 1 and len(self.m.minimum_cuts(w)) >= 2:
                        shifted[w] = self.m.statistics(w)["U"] + 1
                self.assertEqual(sorted(unique.values()), sorted(shifted.values()), (n, r))
                cross += 1
            for word in self.m.words(n):
                cyclic = len(self.m.minimum_cuts(word)) - int(self.m.depth(word) == 0)
                for cut in range(len(word) + 1):
                    image = self.m.rotate(word, cut)
                    image_cyclic = len(self.m.minimum_cuts(image)) - int(self.m.depth(image) == 0)
                    self.assertEqual(image_cyclic, cyclic, (word, cut, image))
        self.assertEqual(cross, 15)

    def test_05_arbitrary_order_signature_family_and_finite_absence(self):
        for m in range(2, 31):
            row = self.m.signature_certificate(m)
            self.assertEqual(row["A_signature"], [m - 1, m * (m + 1) // 2])
            self.assertEqual(row["B_signature"], [m - 1, m * (m - 1) // 2 + 1])
            self.assertEqual(row["second_coordinate_gap"], m - 1)
        for row in self.saved["finite_signature_census"]:
            self.assertGreater(row["signature_L1_difference"], 0)
            self.assertTrue(row["maximum_component_A_signature_absent_from_B"])

    def test_06_explicit_examples_and_saved_counts(self):
        examples = self.saved["explicit_examples"]
        first = examples["same_source_A_and_B_but_different_exponents"]
        second = examples["cross_source_A_and_B"]
        identity = examples["pointwise_identity_example"]
        self.assertEqual((first["A"], first["B"], first["A_exponent"], first["B_exponent"]),
                         ("1001", "1001", 2, 3))
        self.assertEqual((second["A"], second["B"], second["A_exponent"], second["B_exponent"]),
                         ("0101", "1001", 4, 2))
        self.assertEqual((identity["A_exponent"], identity["B_exponent"]), (1, 1))
        expected = {
            "spine_layers": 36, "spine_records": 26181,
            "coordinate_kernel_records": 26181, "B_inverse_roundtrip_records": 26181,
            "nonzero_pointwise_residual_records": 20222,
            "cross_branch_layers": 28, "signature_obstruction_orders": 19,
            "finite_signature_layers": 6,
        }
        for key, value in expected.items():
            self.assertEqual(self.saved["verification_summary"][key], value, key)
        self.assertTrue(self.saved["verification_summary"]["all_finite_spine_defects_vanish"])
        self.assertTrue(self.saved["verification_summary"]["all_finite_cross_branch_defects_vanish"])
        self.assertTrue(self.saved["verification_summary"]
                        ["finite_computation_is_not_arbitrary_order_weighted_proof"])

    def test_07_four_end_canonical_outputs(self):
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_marked_catalan_spine"])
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
            changed["round"] = 246
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob("oblomkov-marked-catalan-spine*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_rounds_236_through_244(self):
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
        }
        self.assertEqual(len(expected), 27)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
