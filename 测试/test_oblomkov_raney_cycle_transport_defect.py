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
MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_raney_cycle_transport_defect.py"
INDEPENDENT_PATH = ROOT / "测试/只读OblomkovRaney循环运输缺陷验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-raney-cycle-transport-defect.json"
EXPECTED_WITNESS_SHA256 = "0440023a3fb108ad138c0ed188448594a184eb1b2635c2ddc7d6da6d3cc27243"
EXPECTED_MAIN_SHA256 = "72add40d8994a0e1721c4da6a15349f2206c94d18e2220459c96bf99175aaa71"
EXPECTED_INDEPENDENT_SHA256 = "f645f48a8a018b51850b19211500166fc709f9094b58e5a5dc81744525260f61"


def load_module():
    spec = importlib.util.spec_from_file_location("round243_cycle_transport_defect", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class RaneyCycleTransportDefectTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = load_module()
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 62071)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["section"]), (243, 249))
        boundary = self.saved["scope_boundary"]
        self.assertIn("exact left/right", boundary)
        self.assertIn("General candidate 234.A is not proved", boundary)
        self.assertIn("residual asymmetry does not refute", boundary)
        self.assertIn("base and lift defects jointly", boundary)
        self.assertIn("arbitrary-k kernel formula", boundary)
        self.assertIn("No round 244", boundary)
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)

    def test_02_cycle_inverse_local_form_and_target_coverage(self):
        checked = 0
        for d in range(4):
            for total in range(5):
                expected = set(self.m.factor_configurations(d + 1, total - 1)) if total else set()
                targets = set()
                for factors in self.m.factor_configurations(d, total):
                    for mark in range(len(self.m.dyck_components(factors[d]))):
                        row = self.m.residual_components(factors, mark)
                        X = "".join(factors[i] + "0" for i in range(d))
                        Y = "".join("1" + factors[d + i + 1] for i in range(d))
                        self.assertEqual(row["source"],
                            X + row["P"] + "1" + row["A"] + "0" + row["S"] + Y)
                        self.assertEqual(row["target"],
                            X + row["S"] + "0" + row["P"] + "1" + row["A"] + Y)
                        restored, recovered = self.m.inverse_cycle_factors(row["target_factors"])
                        self.assertEqual((restored, recovered), (factors, mark))
                        targets.add(row["target_factors"])
                        checked += 1
                self.assertEqual(targets, expected)
        self.assertEqual(checked, 676)

    def test_03_exact_crossing_penalty_and_depth_zero_law(self):
        regression = self.saved["cycle_regression"]
        self.assertEqual(len(regression["systems"]), 30)
        self.assertEqual(regression["total_marked_records"], 5711)
        self.assertEqual(regression["depth_zero_records"], 131)
        for d in range(5):
            for total in range(6):
                for factors in self.m.factor_configurations(d, total):
                    for mark in range(len(self.m.dyck_components(factors[d]))):
                        row = self.m.residual_components(factors, mark)
                        self.assertEqual(row["target_U"] - row["source_U"],
                            row["left_crossing"] + row["right_crossing"] +
                            row["central_penalty"])
                        self.assertEqual(row["residual"], mark + 1 -
                            row["left_crossing"] - row["right_crossing"] -
                            row["central_penalty"])
                        if d == 0:
                            self.assertEqual((row["left_crossing"], row["right_crossing"],
                                              row["central_penalty"], row["residual"]),
                                             (0, 0, mark + 1, 0))

    def test_04_target_side_interface_and_finite_cancellation(self):
        rows = self.saved["finite_interface_census"]
        self.assertEqual(len(rows), 21)
        self.assertEqual(sum(row["marked_records"] for row in rows), 1078)
        for row in rows:
            self.assertEqual(row["marked_records"], row["target_words"])
            self.assertEqual(row["target_side_defect"], [])
        summary = self.saved["verification_summary"]
        self.assertTrue(summary["all_finite_polynomial_defects_vanish"])
        self.assertTrue(summary["finite_computation_is_not_arbitrary_order_weighted_proof"])
        for m, d in ((5, 1), (5, 2), (6, 1), (6, 2), (6, 3)):
            row = next(row for row in rows if (row["m"], row["d"]) == (m, d))
            self.assertFalse(row["residual_histogram_symmetric"])
            self.assertEqual(row["target_side_defect"], [])

    def test_05_explicit_residuals_asymmetry_and_B_joint_account(self):
        examples = self.saved["explicit_examples"]
        positive = examples["positive_external_residual"]
        negative = examples["negative_central_residual"]
        self.assertEqual((positive["source"], positive["target"], positive["residual"]),
                         ("100101", "100011", 1))
        self.assertEqual((positive["left_crossing"], positive["right_crossing"],
                          positive["central_penalty"]), (-1, -1, 2))
        self.assertEqual((negative["source"], negative["target"], negative["residual"]),
                         ("011001", "001101", -1))
        self.assertEqual((negative["left_crossing"], negative["right_crossing"],
                          negative["central_penalty"]), (0, -1, 3))
        first = examples["asymmetric_layers_with_zero_polynomial_defect"][0]
        self.assertEqual(first["residual_histogram"],
            [[-3, 4], [-2, 9], [-1, 9], [0, 28], [1, 15], [2, 7], [3, 2], [4, 1]])
        account = examples["smallest_B_two_defect_account"]
        self.assertEqual(account["B_base_defect"], [[3, -1], [4, 1]])
        self.assertEqual(account["B_lift_defect"], [[3, 1], [4, -1]])
        self.assertEqual(account["B_two_defect_sum"], [])
        self.assertEqual(len(self.saved["residual_reversing_obstructions"]["asymmetric_layers"]), 5)

    def test_06_saved_counts_and_four_end_canonical_outputs(self):
        expected = {
            "cycle_systems": 30, "cycle_records": 5711, "depth_zero_records": 131,
            "finite_interface_layers": 21, "finite_interface_records": 1078,
            "asymmetric_layers": 5,
        }
        for key, value in expected.items():
            self.assertEqual(self.saved["verification_summary"][key], value, key)
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_raney_cycle_transport_defect"])
                else:
                    command.append(str(path))
                environment = dict(os.environ) if use_module else None
                if use_module:
                    environment["PYTHONPATH"] = str(ROOT / "src")
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, self.raw)

    def test_07_refuse_overwrite_detect_tampering_and_keep_one_witness(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 244
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-raney-cycle-transport-defect*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_08_preserve_rounds_236_through_242(self):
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
        }
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
