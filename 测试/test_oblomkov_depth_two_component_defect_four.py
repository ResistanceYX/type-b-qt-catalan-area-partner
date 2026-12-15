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

from typeb.transport import oblomkov_depth_two_component_defect_four as defect4

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_component_defect_four.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二分量缺陷四验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-component-defect-four.json"
EXPECTED_WITNESS_SHA256 = "e6c6c7c410fcf96b44e5c85b2e7fef3177624dba6b4817520de96d4d42b970cd"
EXPECTED_MAIN_SHA256 = "cd28b01656bd9f62620927ee5a5e6607456fa3c73c522377cf41cf6493bfe6c8"
EXPECTED_INDEPENDENT_SHA256 = "0ba0560e162118a7e4b16e779a0929a47f19485084c10fabb4c2f7229bda5115"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class DepthTwoComponentDefectFourTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = defect4
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 2583705)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["section"], self.saved["delta"]),
                         (252, 258, 4))
        boundary = self.saved["scope_boundary"]
        self.assertIn("Arbitrary-order closure", boundary)
        self.assertIn("a=0 is not a nested-cycle record", boundary)
        self.assertIn("not a recordwise permutation", boundary)
        self.assertIn("component defect five or above", boundary)
        self.assertIn("round 253", boundary)
        summary = self.saved["verification_summary"]
        for key in ("arbitrary_order_source_defect_local_law_proved",
                    "arbitrary_order_residual_omega_law_proved",
                    "arbitrary_order_source_actual_vanishing_proved",
                    "arbitrary_order_actual_a_shift_proved",
                    "algebraic_zero_mark_is_not_nested_record",
                    "cross_block_cancellation_is_not_a_recordwise_permutation"):
            self.assertTrue(summary[key])
        for key in ("general_delta_stratified_vanishing_proved",
                    "general_fixed_numeric_mark_vanishing_proved",
                    "general_fixed_middle_word_vanishing_proved",
                    "general_component_defect_vanishing_proved",
                    "component_defect_five_or_above_proved",
                    "global_vanishing_proved", "common_target_value_proved",
                    "original_problem_solved"):
            self.assertFalse(summary[key])
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("filter and sort all balanced words", independent)

    def test_02_template_counts_and_both_local_coordinate_laws(self):
        self.assertEqual([len(self.m.ordered_templates(e)) for e in range(5)],
                         [1, 1, 3, 10, 35])
        self.assertEqual([len(self.m.explicit_sequences(5 - e, e)) for e in range(5)],
                         [1, 4, 9, 14, 14])
        self.assertEqual(sum(1 for _ in self.m._decompositions()), 256)
        self.assertEqual(self.m.non_dinv_cross("10", "1100"), 1)
        self.assertEqual(self.m.non_dinv_cross("1100", "10"), 0)
        self.assertEqual(self.m.internal_defect("110100"), 2)
        self.assertEqual(self.m.sequence_defect(("1100", "1100")), 3)
        local = self.saved["local_law_replay"]
        source = local["source_defect_law"]
        residual = local["residual_omega_law"]
        self.assertEqual(source["dyck_words"], 23713)
        self.assertTrue(source["all_coordinate_and_local_defects_match"])
        self.assertEqual(residual["double_mark_records"], 66727)
        self.assertTrue(residual["all_coordinate_and_local_residuals_match"])
        self.assertTrue(residual["all_phi_psi_differences_match_star"])
        self.assertTrue(residual["observed_range_is_not_a_general_bound"])
        for m in range(2, 8):
            for D in self.m.dyck_words(m):
                C = m * (m - 1) // 2
                self.assertEqual(self.m.source_defect_local(D), C - self.m.statistics(D)["U"])
                factors = self.m.dyck_components(D)
                for j in range(1, len(factors) + 1):
                    for a in range(1, j):
                        self.assertEqual(self.m.residual_local(D, j, a),
                                         self.m.coordinate_residual(D, j, a)["residual"])

    def test_03_position_constant_and_actual_denominator_shift_regressions(self):
        data = self.m.position_data(("1100", "1100"), lambda F: 0)
        self.assertEqual(data, {"q_power": 3, "denominator": (0, 2, 1), "power": 2})
        # alpha=(1,1): sum(i*alpha_i)=3, whereas the old wrong sum(alpha_i)=2.
        self.assertNotEqual(data["q_power"], 2)
        terms = self.m.generating_terms()
        self.assertEqual(len(terms), 512)
        self.assertEqual(terms[0].z_denominator, (0,))
        self.assertEqual(terms[1].z_denominator, (4,))
        self.assertEqual(terms[1].coefficient, -1)
        self.assertIn("zpa = tuple(r0 + value for value in zpa0)", MODULE_PATH.read_text())
        signed = collections.Counter()
        signed.update({0: 1})
        signed.update({0: -1, 2: 2})
        self.assertEqual(self.m.clean_counter(signed), collections.Counter({2: 2}))
        self.assertEqual(self.m.combine(collections.Counter({0: 1}),
                                       collections.Counter({0: -1, 1: -2})),
                         collections.Counter({1: -2}))

    def test_04_exact_interpolation_certificates(self):
        actual = self.saved["source_actual_interpolation_certificate"]
        base = self.saved["gaussian_base_interpolation_certificate"]
        self.assertEqual((actual["decompositions"], actual["signed_terms"]), (256, 512))
        self.assertEqual((actual["q_min"], actual["q_max"],
                          actual["z_degree"], actual["w_degree"]), (0, 23, 5, 5))
        self.assertEqual(actual["exact_rational_grid_cells"], 864)
        self.assertEqual(actual["grid_sha256"],
                         "db96f0e8fada6341fc2c95dcf609092667d4438ec7eade11d6460fa10b1d569a")
        self.assertTrue(actual["all_cells_zero"])
        self.assertEqual((base["decompositions"], base["signed_terms"]), (126, 165))
        self.assertEqual((base["q_min"], base["q_max"], base["w_degree"]), (0, 19, 8))
        self.assertEqual(base["exact_rational_grid_cells"], 180)
        self.assertEqual(base["grid_sha256"],
                         "3d474951fe7fa59564af3e160e41a50ae8789e3b3c68fab0a7811c05cd1d13a4")
        self.assertTrue(base["all_cells_zero"])
        self.assertEqual(actual["factors"]["z"], [[i, 1] for i in range(5)])
        self.assertEqual(actual["factors"]["w"], [[i, 1] for i in range(5)])

    def test_05_laurent_boundary_closed_support_and_term_count(self):
        self.assertEqual(self.m.q_integer_laurent(-1), collections.Counter({-1: -1}))
        self.assertEqual(self.m.q_integer_laurent(0), collections.Counter())
        boundary = self.saved["laurent_boundary"]
        self.assertEqual((boundary["source_records"], boundary["term_count"],
                          boundary["actual_nested_records"]), (42, 42, 0))
        self.assertEqual(boundary["minimum_final_exponent"], 0)
        self.assertTrue(boundary["algebraic_base_only"])
        for m in range(5, 25):
            polynomial = self.m.closed_polynomial(m)
            self.assertEqual((min(polynomial), max(polynomial)), (0, 4 * m - 10))
            self.assertEqual(polynomial[0], 1)
            self.assertEqual(polynomial[max(polynomial)], 1)
            self.assertEqual(sum(polynomial.values()),
                             (m - 3) * (m + 2) * (m + 3) * (m + 4) // 24)
        for m in range(5, 11):
            self.assertEqual(self.m.raw_source_polynomial(m), self.m.closed_polynomial(m))

    def test_06_real_nested_replay_and_proved_shift(self):
        groups = self.saved["finite_actual_replay"]
        self.assertEqual(len(groups), 28)
        self.assertEqual(sum(row["source_records"] for row in groups), 20426)
        self.assertEqual(sum(len(row["records"]) for row in groups), 6146)
        for group in groups:
            self.assertEqual(group["source_polynomial"], group["actual_polynomial"])
            self.assertEqual(group["actual_polynomial"], group["closed_polynomial"])
            self.assertEqual(group["signed_defect"], [])
            self.assertFalse(group["arbitrary_order_proof_depends_on_this_replay"])
            self.assertEqual(group["detailed"], group["m"] <= 10)
            m, a, base = group["m"], group["a"], group["base"]
            self.assertEqual(group["source_records"],
                             (m - 3) * (m + 2) * (m + 3) * (m + 4) // 24)
            polynomial = dict(group["closed_polynomial"])
            self.assertEqual(max(polynomial), base + a)
            self.assertEqual(min(polynomial), base + a - (4 * m - 10))
            for row in group["records"]:
                self.assertEqual(row["residual"], row["predicted_residual"])
                self.assertEqual(row["target_exponent"] - row["image_U"], row["residual"])
                self.assertEqual(row["image_U"], base + a - row["cut_defect"])
        shifts = self.saved["finite_actual_a_shift_replay"]
        self.assertEqual(len(shifts), 21)
        self.assertTrue(all(row["actual_shift"] and row["finite_replay_of_proved_shift"]
                            for row in shifts))

    def test_07_four_end_canonical_outputs(self):
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_component_defect_four"])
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
            changed["round"] = 253
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-two-component-defect-four*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_rounds_236_through_251(self):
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
            "src/typeb/transport/oblomkov_depth_two_component_defect_three_actual.py":
                "94ea122705d7c4459cedf9c36695fa39579e507c7fe8d6f3ed3528bab42d5202",
            "测试/只读Oblomkov深度二分量缺陷三实际闭式验证.py":
                "d7bcdbc755553efcb37060d5a824e33231ec9334f23b403a10995b20b5acc2e5",
            "测试/test_oblomkov_depth_two_component_defect_three_actual.py":
                "f300ac2ca096ddec77cfba24e547d5b2b9c0850ed75dd5ec41b4223c8f703638",
            "见证/运输/oblomkov-depth-two-component-defect-three-actual.json":
                "aaeb5d1fc54f431300b34d7d2a771a509e8f2e86d571093b24491a74f14347cf",
        })
        self.assertEqual(len(expected), 52)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
