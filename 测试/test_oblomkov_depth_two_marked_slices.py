from __future__ import annotations

import collections
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import oblomkov_depth_two_marked_slices as marked

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_marked_slices.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二标记切片验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-marked-slices.json"
EXPECTED_WITNESS_SHA256 = "416ea8bb528a79882475df543d7e89fa1182ffc33edd44c76bb81115e883d922"
EXPECTED_MAIN_SHA256 = "aae036688f65dc2d49fc0ddc69af5deb6a9a2221bbb602a0a35e4b1200f54665"
EXPECTED_INDEPENDENT_SHA256 = "be7700a27707ba8a93f1819ed7e84e35782e91de5b6be8e9fda160c8e2b18217"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class DepthTwoMarkedSliceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = marked
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 482527)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["section"]), (248, 254))
        boundary = self.saved["scope_boundary"]
        self.assertIn("only for j=m and j=m-1", boundary)
        self.assertIn("does not prove", boundary)
        self.assertIn("round 249", boundary)
        for key in ("general_fixed_numeric_mark_vanishing_proved",
                    "general_fixed_middle_word_vanishing_proved",
                    "global_vanishing_proved", "common_target_value_proved"):
            self.assertFalse(self.saved["verification_summary"][key])
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("filter and sort all balanced words", independent)

    def test_02_source_tail_and_source_shift_are_direct(self):
        checked = shift_cells = 0
        for m in range(1, 8):
            for j in range(2, m + 1):
                previous = None
                for a in range(1, j):
                    expected = collections.Counter()
                    for D in self.m.dyck_words(m):
                        if self.m.components(D) >= j:
                            expected[self.m.statistics(D)["U"] + j + a] += 1
                    source = self.m.source_slice(m, j, a)
                    self.assertEqual(source, expected)
                    if previous is not None:
                        self.assertEqual(self.m.shifted(previous, 1), source)
                        shift_cells += 1
                    previous = source
                    checked += 1
        self.assertEqual(checked, 56)
        self.assertEqual(shift_cells, 35)
        function_text = self.m.source_slice.__code__.co_names
        self.assertNotIn("nested_certificate", function_text)
        self.assertIn("statistics", function_text)

    def test_03_extreme_closed_formula_and_coordinate_replay(self):
        rows = [row for row in self.saved["formula_replay"]
                if row["family"] == "j_equals_m"]
        self.assertEqual(len(rows), 66)
        self.assertEqual({(row["m"], row["a"]) for row in rows},
                         {(m, a) for m in range(2, 13) for a in range(1, m)})
        for group in rows:
            m, a = group["m"], group["a"]
            closed = m * (m - 1) // 2 + m + a
            self.assertEqual(group["closed_polynomial"], [[closed, 1]])
            self.assertEqual(group["source_polynomial"], [[closed, 1]])
            self.assertEqual(group["actual_polynomial"], [[closed, 1]])
            self.assertEqual(len(group["records"]), 1)
            row = group["records"][0]
            self.assertEqual(row["D"], "10" * m)
            self.assertEqual(row["y"], "0" + "10" * (m - a - 1) +
                             "0" + "10" * (a - 1) + "11")
            self.assertEqual(self.m.b_values(row["y"]),
                             (0,) * (m - a - 1) + (-1,) * a + (0,))
            self.assertEqual((row["D_L"], row["D_R"], row["H"], row["residual"]),
                             (0, -a, 2 * a, 0))
            self.assertEqual(row["image_U"], closed)

    def test_04_next_extreme_residual_table_and_interval_telescope(self):
        groups = [row for row in self.saved["formula_replay"]
                  if row["family"] == "j_equals_m_minus_1"]
        self.assertEqual(len(groups), 55)
        self.assertEqual(sum(len(group["records"]) for group in groups), 495)
        for group in groups:
            m, a, K = group["m"], group["a"], group["K"]
            C = m * (m - 1) // 2
            self.assertEqual(K, C + m - 1)
            self.assertEqual(group["closed_polynomial"],
                             [[C + a + i, 1] for i in range(m)])
            self.assertEqual(group["source_polynomial"], group["closed_polynomial"])
            self.assertEqual(group["actual_polynomial"], group["closed_polynomial"])
            self.assertEqual(len(group["records"]), m)
            for row in group["records"]:
                t = row["t"]
                expected_D = ("10" * m if t == 0 else
                              "10" * (t - 1) + "1100" + "10" * (m - 1 - t))
                self.assertEqual(row["D"], expected_D)
                if t == 0:
                    self.assertEqual((row["D_U"], row["target_exponent"], row["image_U"]),
                                     (C, K + a, K))
                    self.assertEqual((row["D_L"], row["D_R"], row["H"], row["residual"]),
                                     (-a, -a, 2 * a, a))
                else:
                    self.assertEqual(row["D_U"], C - t)
                    self.assertEqual(row["target_exponent"], K + a - t)
                    self.assertEqual(row["image_U"], K + a - t + (t <= a))
                    self.assertEqual((row["D_L"], row["D_R"], row["H"], row["residual"]),
                                     (0, -a, 2 * a + (t <= a), -1 if t <= a else 0))
            if m <= 9:
                classified = {D for D in self.m.dyck_words(m)
                              if self.m.components(D) >= m - 1}
                self.assertEqual(classified, {row["D"] for row in group["records"]})

    def test_05_finite_census_and_pointwise_obstruction_boundaries(self):
        expected_counts = [0, 1, 5, 20, 75, 275, 1001, 3640, 13260]
        for row in self.saved["finite_census"]:
            m = row["m"]
            self.assertEqual(row["fixed_numeric_mark_groups"], m * (m - 1) // 2)
            self.assertEqual(row["nested_records"], expected_counts[m - 1])
            self.assertEqual(row["nonzero_defect_groups"], 0)
            self.assertTrue(all(not group["signed_defect"] for group in row["groups"]))
        summary = self.saved["verification_summary"]
        self.assertEqual(summary["finite_fixed_numeric_mark_groups"], 120)
        self.assertEqual(summary["finite_nested_records"], 18277)
        self.assertEqual(summary["source_a_shift_cells"], 84)
        self.assertEqual(summary["finite_actual_a_shift_cells"], 84)
        rows = self.saved["pointwise_obstructions"]
        self.assertEqual(len(rows), 9)
        for row in rows:
            m = row["m"]
            self.assertEqual(row["D"], "10" * m)
            self.assertEqual(row["delta_U"], 4 - m)
            self.assertNotEqual(row["delta_U"], 1)
            self.assertEqual(row["first_U"], m * (m - 1) // 2 - m + 7)
            self.assertEqual(row["second_U"], m * (m - 1) // 2 - 2 * m + 11)

    def test_06_four_end_canonical_outputs(self):
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_marked_slices"])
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
            changed["round"] = 249
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob("oblomkov-depth-two-marked-slices*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_08_preserve_rounds_236_through_247(self):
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
            "src/typeb/transport/oblomkov_depth_one_component_triangle.py": "317124c6e91a9fe1d5832460c4cdf4d29bf1b1f9036186e7caa2581d3d58d27e",
            "测试/只读Oblomkov深度一分量三角验证.py": "b1ec2049df161a714458d9ada100a695ea1041d5f73a20d5c5008f1e343e1c07",
            "见证/运输/oblomkov-depth-one-component-triangle.json": "b901166a7de8b496c09adeb945877af3fa5c87687254786463e0c222ecf4fe7f",
            "src/typeb/transport/oblomkov_depth_two_nested_cycle.py": "4d0f73563038fad398365cf58ae3123509e30ab05b4dba1d4caae460be5278d0",
            "测试/只读Oblomkov深度二嵌套循环验证.py": "1868142b885a7387cc641697e255db8bae6fa08d97656da8f9d97f6050047585",
            "见证/运输/oblomkov-depth-two-nested-cycle.json": "f3bfcdc82f5a7ef9061078dce0f705975f35ef403767fc6da74df6522220a4b8",
        }
        self.assertEqual(len(expected), 36)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
