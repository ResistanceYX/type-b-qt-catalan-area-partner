from __future__ import annotations

import ast
import collections
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import oblomkov_depth_two_component_defect_five as defect5

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_component_defect_five.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二分量缺陷五验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-component-defect-five.json"
EXPECTED_WITNESS_SHA256 = "271ff1e0e181c6e83e17d2146c4df8306cfc654764d3b84b59aa58851e98a119"
EXPECTED_MAIN_SHA256 = "7f44c781241baa6ba6c95eede813f4e58f32b78c25df849d7a30b353618187fb"
EXPECTED_INDEPENDENT_SHA256 = "bbc37db8594173d92f5f069676aefb80af8ff4b55ad2d50d84710fa8cfdcc60a"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class DepthTwoComponentDefectFiveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = defect5
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 4592308)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["section"], self.saved["delta"]),
                         (253, 259, 5))
        boundary = self.saved["scope_boundary"]
        for text in ("only for defects zero through five", "explicit 462-term rational base series",
                     "no short Gaussian or q-ballot", "Algebraic a=0 is not a nested record",
                     "defect six or above", "original", "No package, upload"):
            self.assertIn(text, boundary)
        summary = self.saved["verification_summary"]
        for key in ("arbitrary_defect_block_count_proved",
                    "arbitrary_defect_source_orbit_count_proved",
                    "uniform_source_actual_certificate_schema_proved",
                    "actual_vanishing_proved_through_component_defect_five",
                    "arbitrary_order_defect_five_actual_identity_proved",
                    "arbitrary_order_defect_five_actual_a_shift_proved"):
            self.assertTrue(summary[key])
        for key in ("defect_five_short_gaussian_formula_proved",
                    "general_component_defect_vanishing_proved",
                    "component_defect_six_or_above_proved",
                    "general_fixed_numeric_mark_vanishing_proved",
                    "general_fixed_middle_word_vanishing_proved",
                    "general_delta_stratified_vanishing_proved",
                    "global_vanishing_proved", "common_target_value_proved",
                    "original_problem_solved"):
            self.assertFalse(summary[key])
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("filter and sort all balanced words", independent)
        self.assertIn("Q, Z, W = Fraction(q), Fraction(z), Fraction(w)", independent)
        self.assertIn("value += numerator / denominator", independent)

    def test_02_arbitrary_defect_catalan_convolution_and_joint_counts(self):
        for delta in range(15):
            base = []
            for nonstars in range(delta + 1):
                value = self.m.ballot_block_count(delta, nonstars)
                closed = ((nonstars + 1) *
                          math.comb(2 * delta + 2, delta - nonstars) //
                          (delta + 1))
                self.assertEqual(value, closed)
                self.assertEqual(value, self.m.catalan_convolution(
                    2 * nonstars + 2, delta - nonstars))
                base.append(value)
            self.assertEqual(sum((r + 1) * value for r, value in enumerate(base)),
                             4 ** delta)
            self.assertEqual(sum(base), math.comb(2 * delta + 1, delta))
        replay = self.saved["unified_block_count_replay"]
        self.assertEqual(replay["orders"], list(range(8)))
        self.assertTrue(replay["all_joint_counts_match_catalan_convolution"])
        self.assertTrue(replay["arbitrary_order_theorem_replayed_not_proved_by_finite_rows"])
        self.assertEqual(replay["rows_sha256"],
                         "117e943c9cb4d1889a4cc92582ec5a419508222ccf8a22822e0243d9f8009ce2")
        for row in replay["rows"]:
            delta = row["delta"]
            expected = [[p, k, self.m.ballot_block_count(delta, p + k)]
                        for p in range(delta + 1) for k in range(delta + 1 - p)]
            self.assertEqual(row["joint_nonstar_counts"], expected)
            self.assertEqual(row["base_by_middle_nonstars"],
                             [self.m.ballot_block_count(delta, k)
                              for k in range(delta + 1)])
            self.assertEqual((row["total_blocks"], row["base_blocks"]),
                             (4 ** delta, math.comb(2 * delta + 1, delta)))

    def test_03_arbitrary_defect_source_ballot_formula_and_census(self):
        for delta in range(10):
            for m in range(delta + 1, delta + 16):
                expected = (math.comb(m + delta - 1, delta) -
                            (math.comb(m + delta - 1, delta - 2) if delta >= 2 else 0))
                self.assertEqual(self.m.source_orbit_count(delta, m), expected)
                self.assertEqual(expected * (m + 1),
                                 (m - delta + 1) * math.comb(m + delta, delta))
        for m in range(6, 25):
            self.assertEqual(self.m.source_orbit_count(5, m),
                             (m - 4) * (m + 2) * (m + 3) * (m + 4) * (m + 5) // 120)
        census = self.saved["source_orbit_count_census"]
        self.assertEqual((census["dyck_words"], census["slice_counts"]), (23713, 55))
        self.assertTrue(census["all_raw_counts_match_ballot_formula"])
        self.assertEqual(census["rows_sha256"],
                         "baf933c14c1fd22d3089ce5ddf52f0026cb13111410ea29408e699343e07c5ee")
        self.assertEqual(len({(row["m"], row["delta"]) for row in census["rows"]}), 55)
        for row in census["rows"]:
            self.assertEqual(row["source_records"], row["ballot_count"])
            self.assertEqual(row["ballot_count"],
                             self.m.source_orbit_count(row["delta"], row["m"]))
            self.assertTrue(row["matches"])
        with self.assertRaises(self.m.VerificationError):
            self.m.source_orbit_count(5, 5)
        with self.assertRaises(self.m.VerificationError):
            self.m.ballot_block_count(-1, 0)

    def test_04_actual_two_replacements_and_denominator_bounds(self):
        source = MODULE_PATH.read_text()
        self.assertIn('P_actual = position_data(A_P, lambda F: eta_P(F) + omega(F, Z))',
                      source)
        self.assertIn('zpa = tuple(r0 + value for value in P_actual["denominator"])',
                      source)
        certificates = self.saved["source_actual_interpolation_certificates"]
        for delta, saved in enumerate(certificates):
            terms = self.m.generating_terms(delta)
            self.assertEqual(len(terms), 2 * 4 ** delta)
            bounds = self.m.term_bounds(terms, delta)
            for key in ("q_min", "q_max", "q_degree", "z_degree", "w_degree", "factors"):
                self.assertEqual(bounds[key], saved[key])
            for index, term in enumerate(terms):
                self.assertEqual(term.coefficient, 1 if index % 2 == 0 else -1)
                for name in ("z", "w"):
                    denominator = getattr(term, name + "_denominator")
                    self.assertEqual(len(denominator), len(set(denominator)))
                    self.assertTrue(set(denominator) <= set(range(delta + 1)))
            self.assertEqual(bounds["factors"],
                             {name: [[r, 1] for r in range(delta + 1)]
                              for name in ("z", "w")})

    def test_05_six_exact_grids_and_defect_five_interpolation(self):
        expected = [
            (1, 2, 0, 1, 1, 4,
             "38647cb90cbbc5b82f7fce03ba2bdf0268ec628da8bf05b4720c62524a31dc74"),
            (4, 8, 2, 2, 2, 27,
             "af80b0c13c8901c9cf862a92ef75bb007a0c4d052368b8d9fd1bd76251a889b7"),
            (16, 32, 6, 3, 3, 112,
             "4af7e54d107485a411bac92b75dcaf8f01ae63c9a2221c0693d112f3f0e35fe0"),
            (64, 128, 13, 4, 4, 350,
             "ca08e2cb8b572089cb38d91049bd229299d14040d44b1f462b993320ab870be2"),
            (256, 512, 23, 5, 5, 864,
             "db96f0e8fada6341fc2c95dcf609092667d4438ec7eade11d6460fa10b1d569a"),
            (1024, 2048, 36, 6, 6, 1813,
             "14abe48685424083248d63a98d80c5d971f3064899c3a3cf498af7926bf19244"),
        ]
        rows = self.saved["source_actual_interpolation_certificates"]
        self.assertEqual([row["delta"] for row in rows], list(range(6)))
        for row, values in zip(rows, expected):
            blocks, terms, q_degree, z_degree, w_degree, cells, digest = values
            self.assertEqual((row["decompositions"], row["signed_terms"], row["q_min"],
                              row["q_max"], row["q_degree"], row["z_degree"],
                              row["w_degree"], row["exact_integer_grid_cells"]),
                             (blocks, terms, 0, q_degree, q_degree, z_degree,
                              w_degree, cells))
            self.assertEqual(row["grid_sha256"], digest)
            self.assertEqual(row["evaluation"],
                             "cleared common denominator; exact integer numerator")
            self.assertTrue(row["all_cells_zero"])
            self.assertTrue(row["arbitrary_a_L_identity_proved_by_interpolation"])
            self.assertEqual(row["grid_ranges"],
                             {"q": [2, q_degree + 2], "z": [2, z_degree + 2],
                              "w": [2, w_degree + 2]})
            self.assertEqual(cells, (q_degree + 1) * (z_degree + 1) * (w_degree + 1))
        self.assertEqual(rows[-1]["grid_ranges"],
                         {"q": [2, 38], "z": [2, 8], "w": [2, 8]})

    def test_06_exact_462_term_base_and_seven_coefficient_replays(self):
        base = self.saved["defect_five_base_generating_certificate"]
        self.assertEqual((base["base_start_m"], base["decompositions"]), (6, 462))
        self.assertEqual(len(base["terms"]), 462)
        self.assertEqual(len(self.m.source_base_terms()), 462)
        self.assertEqual(base["terms_sha256"],
                         "6493c7d7b4e66f54eb9cb00da7e450e348571e3269b99408be4bd8aa52643111")
        self.assertEqual(base["coefficient_replay_sha256"],
                         "83996138ad3c12b2cedd924d0c66bc3d08d371bad6cc0a94b92061df780f5618")
        self.assertTrue(base["all_seven_coefficient_rows_match_raw_source"])
        self.assertTrue(base["m6_has_no_actual_slice"])
        self.assertFalse(base["short_gaussian_formula_claimed"])
        self.assertFalse(base["q_ballot_polynomial_formula_claimed"])
        self.assertFalse(base["laurent_extension_needed_for_actual_theorem"])
        expected_counts = [132, 297, 572, 1001, 1638, 2548, 3808]
        self.assertEqual([row["m"] for row in base["coefficient_replay"]], list(range(6, 13)))
        for row, count in zip(base["coefficient_replay"], expected_counts):
            m = row["m"]
            constructed = self.m.base_polynomial(m)
            self.assertEqual(constructed, self.m.raw_source_polynomial(m))
            self.assertEqual(dict(row["polynomial"]), dict(self.m.sparse(constructed)))
            self.assertEqual((row["series_degree"], row["source_records"],
                              row["ballot_count"]), (m - 6, count, count))
            self.assertEqual((row["minimum_exponent"], row["maximum_exponent"]),
                             (0, 5 * m - 15))
            self.assertEqual(len(row["polynomial"]), 5 * m - 14)
            self.assertEqual(sum(constructed.values()), count)
            self.assertEqual(constructed[0], 1)
            self.assertEqual(constructed[5 * m - 15], 1)
            self.assertTrue(row["raw_source_coefficients_match"])
        with self.assertRaises(self.m.VerificationError):
            self.m.base_polynomial(5)
        with self.assertRaises(self.m.VerificationError):
            self.m.closed_slice(6, 1)

    def test_07_real_nested_replay_and_proved_aggregate_shift(self):
        groups = self.saved["finite_actual_replay"]
        self.assertEqual(len(groups), 21)
        self.assertEqual(sum(row["source_records"] for row in groups), 46584)
        self.assertEqual(sum(len(row["records"]) for row in groups), 10996)
        self.assertEqual([(row["m"], row["a"]) for row in groups],
                         [(m, a) for m in range(7, 13) for a in range(1, m - 5)])
        for group in groups:
            m, a, base = group["m"], group["a"], group["base"]
            self.assertEqual(group["source_polynomial"], group["actual_polynomial"])
            self.assertEqual(group["actual_polynomial"], group["closed_polynomial"])
            self.assertEqual(group["signed_defect"], [])
            self.assertEqual(group["source_records"],
                             (m - 4) * (m + 2) * (m + 3) * (m + 4) * (m + 5) // 120)
            self.assertEqual(group["cut_defect_polynomial"],
                             self.m.sparse(self.m.base_polynomial(m)))
            self.assertEqual(group["detailed"], m <= 10)
            self.assertFalse(group["arbitrary_order_proof_depends_on_this_replay"])
            polynomial = dict(group["closed_polynomial"])
            self.assertEqual(max(polynomial), base + a)
            self.assertEqual(min(polynomial), base + a - (5 * m - 15))
            for row in group["records"]:
                self.assertEqual(row["residual"], row["predicted_residual"])
                self.assertEqual(row["target_exponent"] - row["image_U"], row["residual"])
                self.assertEqual(row["image_U"], base + a - row["cut_defect"])
                self.assertEqual(row["target_exponent"], base + a - row["source_defect"])
        shifts = self.saved["finite_actual_a_shift_replay"]
        self.assertEqual(len(shifts), 15)
        self.assertEqual([(row["m"], row["a"]) for row in shifts],
                         [(m, a) for m in range(7, 13) for a in range(1, m - 6)])
        for row in shifts:
            for key in ("source_shift", "actual_shift", "closed_shift",
                        "cut_histogram_unchanged", "finite_replay_of_proved_shift"):
                self.assertTrue(row[key])

    def test_08_four_end_canonical_outputs(self):
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_component_defect_five"])
                else:
                    command.append(str(path))
                environment = dict(os.environ) if use_module else None
                if use_module:
                    environment["PYTHONPATH"] = str(ROOT / "src")
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, self.raw)

    def test_09_refuse_overwrite_detect_tampering_and_preserve_56_old_files(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 254
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-two-component-defect-five*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

        oldest_test = ROOT / "测试/test_oblomkov_depth_two_second_next_slice.py"
        expected = None
        for node in ast.walk(ast.parse(oldest_test.read_text())):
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
        prior_test = ROOT / "测试/test_oblomkov_depth_two_component_defect_four.py"
        prior_update = None
        for node in ast.walk(ast.parse(prior_test.read_text())):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and \
                    node.func.attr == "update" and node.args:
                try:
                    candidate = ast.literal_eval(node.args[0])
                except (TypeError, ValueError):
                    continue
                if isinstance(candidate, dict) and len(candidate) == 12:
                    prior_update = candidate
                    break
        self.assertIsNotNone(prior_update)
        expected.update(prior_update)
        expected.update({
            "src/typeb/transport/oblomkov_depth_two_component_defect_four.py":
                "cd28b01656bd9f62620927ee5a5e6607456fa3c73c522377cf41cf6493bfe6c8",
            "测试/只读Oblomkov深度二分量缺陷四验证.py":
                "0ba0560e162118a7e4b16e779a0929a47f19485084c10fabb4c2f7229bda5115",
            "测试/test_oblomkov_depth_two_component_defect_four.py":
                "d22b04f0d4211b024eb2668e0203366c19c9f75de9eb560652916b4a438eaf1c",
            "见证/运输/oblomkov-depth-two-component-defect-four.json":
                "e6c6c7c410fcf96b44e5c85b2e7fef3177624dba6b4817520de96d4d42b970cd",
        })
        self.assertEqual(len(expected), 56)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
