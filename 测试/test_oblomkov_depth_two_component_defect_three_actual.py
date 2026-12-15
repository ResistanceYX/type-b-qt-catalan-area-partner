from __future__ import annotations

import ast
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

from typeb.transport import oblomkov_depth_two_component_defect_three_actual as actual3

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_component_defect_three_actual.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二分量缺陷三实际闭式验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-component-defect-three-actual.json"
EXPECTED_WITNESS_SHA256 = "aaeb5d1fc54f431300b34d7d2a771a509e8f2e86d571093b24491a74f14347cf"
EXPECTED_MAIN_SHA256 = "94ea122705d7c4459cedf9c36695fa39579e507c7fe8d6f3ed3528bab42d5202"
EXPECTED_INDEPENDENT_SHA256 = "d7bcdbc755553efcb37060d5a824e33231ec9334f23b403a10995b20b5acc2e5"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class DepthTwoComponentDefectThreeActualTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = actual3
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 4474086)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["section"]), (251, 257))
        boundary = self.saved["scope_boundary"]
        self.assertIn("Arbitrary-order closure", boundary)
        self.assertIn("a=0 is not a nested-cycle record", boundary)
        self.assertIn("component defect four or above", boundary)
        self.assertIn("round 252", boundary)
        summary = self.saved["verification_summary"]
        for key in ("arbitrary_order_residual_table_proved",
                    "arbitrary_order_actual_vanishing_proved",
                    "arbitrary_order_actual_a_shift_proved",
                    "algebraic_zero_mark_is_not_nested_record"):
            self.assertTrue(summary[key])
        for key in ("general_delta_stratified_vanishing_proved",
                    "general_fixed_numeric_mark_vanishing_proved",
                    "general_fixed_middle_word_vanishing_proved",
                    "general_component_defect_vanishing_proved",
                    "component_defect_four_or_above_proved",
                    "global_vanishing_proved", "common_target_value_proved",
                    "original_problem_solved"):
            self.assertFalse(summary[key])
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("filter and sort all balanced words", independent)

    def test_02_residual_table_all_groups_and_zero_extension(self):
        r = self.m.orbit_residual
        self.assertEqual(r("star", 0, 5, 2), 6)
        self.assertEqual(r("single_1100", 2, 5, 2), 3)
        self.assertEqual(r("single_110100", 1, 5, 1), -1)
        self.assertEqual(r("single_111000", 1, 5, 1), -2)
        self.assertEqual(r("double_1100", (2, 3), 4, 2), 1)
        self.assertEqual(r("double_1100", (1, 4), 4, 1), 1)
        for word in self.m.PRIMITIVE_4[:4]:
            self.assertEqual(r("single_" + word, 1, 5, 1), -3)
        self.assertEqual(r("single_11110000", 1, 5, 1), -2)
        self.assertEqual(r("mixed_110100_1100", (1, 2), 4, 2), -3)
        self.assertEqual(r("mixed_110100_1100", (1, 4), 4, 1), 0)
        self.assertEqual(r("mixed_110100_1100", (4, 1), 4, 1), 1)
        self.assertEqual(r("ordered_1100_111000", (1, 2), 4, 2), -3)
        self.assertEqual(r("ordered_111000_1100", (1, 4), 4, 1), -1)
        self.assertEqual(r("triple_1100", (1, 2, 3), 4, 2), -2)
        self.assertEqual(r("triple_1100", (1, 2, 4), 4, 2), 0)
        for n in range(2, 13):
            base = self.m.total_polynomial(self.m.cut_blocks(n, 0))
            self.assertEqual(base, self.m.raw_source_defect_polynomial(n + 3))
            self.assertEqual(base, self.m.closed_polynomial(n))
            for family, position, _, _ in self.m.source_orbits(n + 3):
                self.assertEqual(r(family, position, n, 0), 0)
        replay = self.saved["residual_formula_replay"]
        self.assertEqual((replay["groups"], replay["records"]), (105, 61817))
        self.assertTrue(replay["all_real_coordinate_residuals_match_table"])

    def test_03_grouped_telescopes_and_explicit_quotient(self):
        quotient = self.m.telescope_quotients(6, 1)
        self.assertEqual(self.m.sparse(quotient["V"]),
                         [[7, -1], [9, 1], [10, 1], [12, -1], [13, -1], [14, -1]])
        self.assertEqual(self.m.sparse(quotient["Z"]),
                         [[7, 1], [8, -1], [9, -3], [10, -3], [11, -1],
                          [12, 1], [13, 1], [14, 1], [15, 1], [16, 1]])
        self.assertEqual(self.m.combine(*quotient.values()), {})
        for n in range(2, 13):
            current = self.m.cut_blocks(n, 0)
            for a in range(n - 1):
                following = self.m.cut_blocks(n, a + 1)
                expected = self.m.telescope_quotients(n, a)
                for name in self.m.GROUPS:
                    difference = self.m.signed_difference(following[name], current[name])
                    self.assertEqual(self.m.divide_by_q_minus_one(difference),
                                     expected[name], (n, a, name))
                self.assertEqual(self.m.total_polynomial(following),
                                 self.m.total_polynomial(current))
                current = following
        for n in range(2, 20):
            for a in range(n):
                blocks = self.m.cut_blocks(n, a)
                self.assertEqual(self.m.total_polynomial(blocks), self.m.closed_polynomial(n))
                expected_x = self.m.shifted(self.m.q_integer(n + 3), 2 * a)
                self.assertEqual(blocks["X"], expected_x)

    def test_04_algebra_replay_counts_and_detailed_cells(self):
        rows = self.saved["algebra_replay"]
        self.assertEqual(len(rows), 31)
        self.assertEqual((rows[0]["n"], rows[-1]["n"]), (2, 32))
        summary = self.saved["verification_summary"]
        self.assertEqual(summary["algebra_cells"], 527)
        self.assertEqual(summary["grouped_telescope_cells"], 496)
        self.assertEqual(summary["detailed_algebra_cells"], 54)
        self.assertEqual(self.saved["algebra_rows_sha256"],
                         hashlib.sha256(b"".join(
                             self.m.canonical_bytes(row) for row in rows)).hexdigest())
        for row in rows:
            n = row["n"]
            self.assertEqual(row["cells"], n)
            self.assertEqual(row["telescope_cells"], n - 1)
            self.assertEqual(row["records_per_cell"], (n + 3) * (n + 2) * (n + 7) // 6 - 2)
            self.assertTrue(row["a_zero_is_source_base_not_nested_record"])
        examples = self.saved["algebra_examples"]
        self.assertEqual(len(examples), 54)
        for cell in examples:
            self.assertGreaterEqual(cell["a"], 0)
            self.assertEqual(cell["algebraic_extension_only"], cell["a"] == 0)
            if cell["a"] == cell["n"] - 1:
                self.assertIsNone(cell["next_difference_quotients"])

    def test_05_real_nested_replay_and_proved_shift(self):
        groups = self.saved["finite_actual_replay"]
        self.assertEqual(len(groups), 36)
        self.assertEqual(sum(len(group["records"]) for group in groups), 7518)
        for group in groups:
            self.assertEqual(group["source_polynomial"], group["actual_polynomial"])
            self.assertEqual(group["actual_polynomial"], group["closed_polynomial"])
            self.assertEqual(group["signed_defect"], [])
            self.assertFalse(group["arbitrary_order_proof_depends_on_this_replay"])
            m, a, base = group["m"], group["a"], group["base"]
            self.assertGreaterEqual(a, 1)
            self.assertEqual(len(group["records"]), m * (m - 1) * (m + 4) // 6 - 2)
            polynomial = dict(group["closed_polynomial"])
            self.assertEqual(max(polynomial), base + a)
            self.assertEqual(min(polynomial), base + a - (3 * m - 6))
            for row in group["records"]:
                self.assertEqual(row["residual"], row["predicted_residual"])
                self.assertEqual(row["target_exponent"] - row["image_U"], row["residual"])
                self.assertEqual(row["image_U"], base + a - row["cut_defect"])
        shifts = self.saved["finite_actual_a_shift_replay"]
        self.assertEqual(len(shifts), 28)
        self.assertTrue(all(row["actual_shift"] and row["finite_replay_of_proved_shift"]
                            for row in shifts))

    def test_06_closed_polynomial_support_and_term_count(self):
        for n in range(2, 33):
            polynomial = self.m.closed_polynomial(n)
            m = n + 3
            self.assertEqual((min(polynomial), max(polynomial)), (0, 3 * n + 3))
            self.assertEqual(polynomial[0], 1)
            self.assertEqual(polynomial[max(polynomial)], 1)
            self.assertEqual(sum(polynomial.values()), m * (m - 1) * (m + 4) // 6 - 2)
            for a in (0, n - 1):
                self.assertEqual(self.m.total_polynomial(self.m.cut_blocks(n, a)), polynomial)

    def test_07_four_end_canonical_outputs(self):
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_component_defect_three_actual"])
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
            changed["round"] = 252
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-two-component-defect-three-actual*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_rounds_236_through_250(self):
        old_test = ROOT / "测试/test_oblomkov_depth_two_second_next_slice.py"
        tree = ast.parse(old_test.read_text())
        expected = None
        for node in ast.walk(tree):
            if isinstance(node, ast.Assign) and any(isinstance(target, ast.Name) and
                                                    target.id == "expected" for target in node.targets):
                try:
                    candidate = ast.literal_eval(node.value)
                except (TypeError, ValueError):
                    continue
                if isinstance(candidate, dict) and len(candidate) == 40:
                    expected = candidate
                    break
        self.assertIsNotNone(expected)
        expected.update({
            "src/typeb/transport/oblomkov_depth_two_second_next_slice.py":
                "feedd0d32540a8e3ff59db38505cbea15f3bf1696093b20b016b63948b203368",
            "测试/只读Oblomkov深度二第三切片验证.py":
                "51cc6f5d2209c938a7d8bdc99ee0d14399b1768b2de6c474c059f63a765c6d54",
            "测试/test_oblomkov_depth_two_second_next_slice.py":
                "8807a2144931aebc261d319db1b096e09f09e6e191680f7e553966aaaf7d81aa",
            "见证/运输/oblomkov-depth-two-second-next-slice.json":
                "4b5bcc10a778a47ab7bc03d3d8a524d40f8ec3823b5e19febf9c80f22cb31dfd",
            "src/typeb/transport/oblomkov_depth_two_component_defect_three.py":
                "b413dd7612032f1045f0319a859aafc4a65e64641836b18645f12086238db333",
            "测试/只读Oblomkov深度二分量缺陷三验证.py":
                "2b00e2e4e2ec7e930f0b75f7a6a22229a16bc2a90d5201d818556af1d8cc538d",
            "测试/test_oblomkov_depth_two_component_defect_three.py":
                "4515a30f83f05b739361984b121c0121413703316027339a841ec8ce01d5dd94",
            "见证/运输/oblomkov-depth-two-component-defect-three.json":
                "179e168ed7fb844dbb73b156576bbbd731c4668a83388d4a2ee81eb51ac073fd",
        })
        self.assertEqual(len(expected), 48)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
