from __future__ import annotations

import collections
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import oblomkov_raney_orbit_coordinate_jump as jump


class OrbitCoordinateJumpTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = jump.build_analysis()
        cls.raw = jump.DEFAULT_WITNESS.read_bytes()

    def test_01_witness_is_canonical_and_complete(self):
        self.assertEqual(self.raw, jump.canonical_bytes(self.analysis))
        self.assertEqual(json.loads(self.raw), self.analysis)
        self.assertEqual(self.analysis["metadata"]["round"], 237)
        self.assertTrue(self.analysis["metadata"]["arbitrary_k_d_coordinate_jump_law_proved"])
        self.assertFalse(self.analysis["metadata"]["arbitrary_k_kernel_formula_proved"])

    def test_02_stable_staircase_example(self):
        expected = (3, (("L", 5, -1), ("R", 4, -1)))
        self.assertEqual(jump.coordinate_jump_form(3, 10, "111000", {}), expected)
        self.assertEqual(jump.stable_coordinate_jump_form(3, "111000", {}), expected)
        self.assertEqual(jump.actual_coordinate_jump(3, 10, "111000", {}, "", "10", ""), expected)

    def test_03_low_depth_truncation_and_unreachable_sides(self):
        for d, constant in ((1, 0), (2, 2), (3, 3), (10, 3)):
            actual = jump.coordinate_jump_form(3, d, "111000", {})
            self.assertEqual(actual[0], constant)
            if d < 3:
                self.assertEqual(actual[1], ())
        stable = jump.stable_coordinate_jump_form(2, "1100", {})
        self.assertNotIn(("L", 2), {(side, e) for side, e, n in stable[1]})
        self.assertNotIn(("R", 1), {(side, e) for side, e, n in stable[1]})

    def test_04_environment_coordinate_and_nearest_constant(self):
        B = "111000"
        left = jump.coordinate_jump_form(3, 6, B, {-2: "1100"})
        far = jump.coordinate_jump_form(3, 6, B, {-3: "10"})
        right = jump.coordinate_jump_form(3, 6, B, {2: "10"})
        self.assertEqual(left[0], 2)
        self.assertEqual(far[0], 2)
        self.assertEqual(right[0], 2)
        for environment, expected in (({-2: "1100"}, left), ({-3: "10"}, far), ({2: "10"}, right)):
            self.assertEqual(jump.actual_coordinate_jump(3, 6, B, environment,
                                                         "1010", "1100", "10"), expected)

    def test_05_systematic_and_larger_regressions(self):
        coordinate = self.analysis["coordinate_jump_regression"]
        large = self.analysis["larger_primitive_coordinate_regression"]
        self.assertEqual(coordinate["direct_jump_matches"], 1512)
        self.assertEqual(coordinate["stable_specialization_matches"], 84)
        self.assertEqual(large["direct_jump_matches"], 200)
        self.assertEqual(coordinate["failures"] + large["failures"], 0)

    def test_06_orbit_prefix_and_summation_by_parts(self):
        orbit = self.analysis["orbit_prefix_and_residual_regression"]
        self.assertEqual(orbit["orbits_checked"], 144)
        self.assertEqual(orbit["adjacent_prefix_jump_matches"], 180)
        self.assertEqual(orbit["direct_equals_summation_by_parts_identities"], 144)
        z = [(0, ()), (2, (("L", 5, 1),)), (1, ())]
        self.assertEqual(jump.direct_orbit_residual(z),
                         jump.summation_by_parts_orbit_residual(z))
        self.assertFalse(orbit["initial_z1_generating_function_closed"])

    def test_07_external_vector_fibers_are_finite_and_complete(self):
        rows = self.analysis["stable_external_vector_fiber_audits"]
        self.assertEqual([row["configuration_rows"] for row in rows], [14, 110, 910])
        self.assertEqual([row["zero_vector_groups"] for row in rows], [2, 6, 14])
        for row in rows:
            self.assertEqual(row["nonzero_vector_groups"], 2)
            self.assertTrue(row["finite_audit_not_arbitrary_k_theorem"])
            coefficients = [record["signed_constant_coefficients"] for record in row["nonzero_records"]]
            flattened = [entry for group in coefficients for entry in group]
            self.assertEqual(sorted(value for constant, value in flattened), [-1, 1])

    def test_08_independent_end_matches_main_end(self):
        command = [sys.executable, "-W", "error", str(ROOT / "测试" / "只读OblomkovRaney轨道坐标跳跃验证.py")]
        result = subprocess.run(command, cwd=ROOT, check=True, capture_output=True).stdout
        self.assertEqual(result, self.raw)

    def test_09_refuse_overwrite_and_detect_tampering(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            path.write_bytes(self.raw)
            with self.assertRaises(jump.VerificationError):
                jump.write_new({}, path)
            jump.verify_witness(path)
            path.write_bytes(self.raw + b" ")
            with self.assertRaises(jump.VerificationError):
                jump.verify_witness(path)

    def test_10_round236_hashes_and_scope_remain_unchanged(self):
        expected = {
            "src/typeb/transport/oblomkov_raney_kernel_recursion.py":
                "2fdbd6775e4696e83bd5ec496ea813a3e1552e28c0f69577222d6c4eddaaa3b4",
            "测试/只读OblomkovRaney核递归验证.py":
                "77bbd5b1a1c6d0d20619393cc81e577c77056110ceb0a095296a1a0972ffc2b5",
            "见证/运输/oblomkov-raney-kernel-recursion.json":
                "a8b5303d933f9fcf8ae104f5b19d48864eb37f4ab310c6e1951dbe35fbffdb61",
        }
        for name, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)
        boundary = self.analysis["scope_boundary"]
        self.assertIn("does not prove the arbitrary-k kernel formula", boundary)
        self.assertIn("Six central cycles plus two cross repairs", boundary)
        self.assertFalse(self.analysis["metadata"]["next_round_started"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
