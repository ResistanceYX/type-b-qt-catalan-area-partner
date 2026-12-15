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

from typeb.transport import oblomkov_depth_two_component_defect_three as defect3

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_component_defect_three.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二分量缺陷三验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-component-defect-three.json"
EXPECTED_WITNESS_SHA256 = "179e168ed7fb844dbb73b156576bbbd731c4668a83388d4a2ee81eb51ac073fd"
EXPECTED_MAIN_SHA256 = "b413dd7612032f1045f0319a859aafc4a65e64641836b18645f12086238db333"
EXPECTED_INDEPENDENT_SHA256 = "2b00e2e4e2ec7e930f0b75f7a6a22229a16bc2a90d5201d818556af1d8cc538d"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class DepthTwoComponentDefectThreeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = defect3
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 3686218)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["section"]), (250, 256))
        boundary = self.saved["scope_boundary"]
        self.assertIn("source closed form at component defect", boundary)
        self.assertIn("only for orders", boundary)
        self.assertIn("No arbitrary-order actual delta-three identity", boundary)
        self.assertIn("round 251", boundary)
        summary = self.saved["verification_summary"]
        for key in ("arbitrary_order_actual_vanishing_proved",
                    "arbitrary_order_actual_a_shift_proved",
                    "general_delta_stratified_vanishing_proved",
                    "general_fixed_numeric_mark_vanishing_proved",
                    "general_fixed_middle_word_vanishing_proved",
                    "general_component_defect_vanishing_proved",
                    "global_vanishing_proved", "common_target_value_proved"):
            self.assertFalse(summary[key])
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("filter and sort all balanced words", independent)

    def test_02_fourteen_source_orbits_area_defects_and_counts(self):
        total = 0
        for m in range(4, 13):
            C = m * (m - 1) // 2
            orbits = self.m.source_orbits(m)
            expected = m * (m - 1) * (m + 4) // 6 - 2
            self.assertEqual(len(orbits), expected)
            total += len(orbits)
            self.assertEqual(len({row[3] for row in orbits}), expected)
            for _, _, ell, D in orbits:
                self.assertEqual(self.m.statistics(D)["U"], C - ell)
                self.assertGreaterEqual(self.m.components(D), m - 3)
            if m <= 10:
                classified = {D for D in self.m.dyck_words(m)
                              if self.m.components(D) >= m - 3}
                self.assertEqual(classified, {row[3] for row in orbits})
        self.assertEqual(total, 1260)
        self.assertEqual(len(self.saved["source_orbit_replay"]), 9)

    def test_03_excess_generating_functions_and_gaussian_closure(self):
        for m in range(4, 41):
            explicit = collections.Counter()
            for excess in range(4):
                explicit.update(self.m.explicit_excess_polynomial(m, excess))
            closed = self.m.closed_defect_polynomial(m)
            self.assertEqual(explicit, closed)
            self.assertEqual(sum(closed.values()), m * (m - 1) * (m + 4) // 6 - 2)
            self.assertEqual((min(closed), max(closed)), (0, 3 * m - 6))
            self.assertEqual(closed[0], 1)
            self.assertEqual(closed[max(closed)], 1)
            if m <= 12:
                self.assertEqual(self.m.raw_source_defect_polynomial(m), closed)
                for excess in range(4):
                    self.assertEqual(self.m.raw_excess_polynomial(m, excess),
                                     self.m.explicit_excess_polynomial(m, excess))
        self.assertEqual(len(self.saved["algebra_replay"]), 37)

    def test_04_middle_insertion_law_and_delta_stratification(self):
        row = self.m.insertion_certificate("101010", 3, 1, 2)
        self.assertEqual(row["inserted_D"], "10101010")
        self.assertEqual((row["delta_U"], row["source_delta"], row["actual_delta"]), (3, 4, 4))
        self.assertEqual(row["residual"], 0)
        groups = self.saved["insertion_replay"]
        self.assertEqual(len(groups), 210)
        self.assertEqual(sum(group["records"] for group in groups), 13378)
        for group in groups:
            self.assertEqual(group["delta_stratified_signed_defects"], [])
            self.assertTrue(group["finite_stratification_is_not_general_proof"])
        self.assertIn("only after restriction", self.saved["exact_formula"]["lifting_criterion"])

    def test_05_first_10_baseline_and_histogram_obstruction(self):
        baseline = self.saved["first_10_baseline_replay"]
        self.assertEqual(baseline["records"], 16795)
        self.assertEqual(baseline["records_sha256"],
                         "b8567f0619b4130ffd5ad00aa66ddc132c4d0378cbed3b5752c99c1133b9577f")
        for m in range(2, 11):
            D = "10" * m
            for j in range(2, m + 1):
                self.assertEqual(self.m.baseline_residual_certificate(D, j)["residual"], m - j)
        special = "1100" + "10" * 4
        row = self.m.nested_certificate(special, 3, 1)
        self.assertEqual(self.m.components(special) - 3, 2)
        self.assertNotEqual(row["residual"], 2)
        obstruction = self.saved["residual_histogram_obstruction"]
        self.assertEqual(obstruction["residual_histograms"],
                         [[[-1, 1], [0, 2], [1, 1]], [[-1, 2], [0, 1], [2, 1]]])
        self.assertEqual(obstruction["cut_histograms"][0], obstruction["cut_histograms"][1])
        self.assertFalse(obstruction["residual_histogram_invariance"])

    def test_06_finite_actual_replay_shift_and_closed_support(self):
        groups = self.saved["finite_actual_replay"]
        self.assertEqual(len(groups), 36)
        self.assertEqual(sum(len(group["records"]) for group in groups), 7518)
        for group in groups:
            self.assertEqual(group["source_polynomial"], group["actual_polynomial"])
            self.assertEqual(group["actual_polynomial"], group["closed_polynomial"])
            self.assertEqual(group["signed_defect"], [])
            self.assertTrue(group["finite_evidence_only"])
            m, a, base = group["m"], group["a"], group["base"]
            polynomial = dict(group["closed_polynomial"])
            self.assertEqual(max(polynomial), base + a)
            self.assertEqual(min(polynomial), base + a - (3 * m - 6))
        shifts = self.saved["finite_actual_a_shift_replay"]
        self.assertEqual(len(shifts), 28)
        self.assertTrue(all(row["actual_shift"] and row["finite_evidence_only"]
                            for row in shifts))

    def test_07_four_end_canonical_outputs(self):
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_component_defect_three"])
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
            changed["round"] = 251
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = [path for path in (ROOT / "见证/运输").glob(
            "oblomkov-depth-two-component-defect-three*.json")
            if path.name != "oblomkov-depth-two-component-defect-three-actual.json"]
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_rounds_236_through_249(self):
        old_test = ROOT / "测试/test_oblomkov_depth_two_second_next_slice.py"
        tree = ast.parse(old_test.read_text())
        expected = None
        for node in ast.walk(tree):
            if isinstance(node, ast.Assign) and any(isinstance(target, ast.Name) and
                                                    target.id == "expected" for target in node.targets):
                candidate = ast.literal_eval(node.value)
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
        })
        self.assertEqual(len(expected), 44)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
