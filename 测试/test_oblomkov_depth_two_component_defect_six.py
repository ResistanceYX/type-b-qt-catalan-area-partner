from __future__ import annotations

import ast
import collections
from fractions import Fraction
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
from typeb.transport import oblomkov_depth_two_component_defect_six as defect6

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_component_defect_six.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二分量缺陷六验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-component-defect-six.json"
EXPECTED_WITNESS_SHA256 = "70f4e211951b93f65162387b33dd3c5ce79814ad2591b47292c937cee4bcc583"
EXPECTED_MAIN_SHA256 = "225d01c3a1ab5a9340493d5503b0619d452d215d78e6ae7b6b3d6124f00933bb"
EXPECTED_INDEPENDENT_SHA256 = "df86dcf486a4b356a4e594bf24fb4f1883444f9fc18cd448b69b56702e3881f9"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rational_value(terms, q: int, z: int, w: int) -> Fraction:
    answer = Fraction(0)
    for term in terms:
        numerator = (term.coefficient * q**term.q_power *
                     z**term.z_power * w**term.w_power)
        denominator = 1
        for exponent in term.z_denominator:
            denominator *= 1 - z * q**exponent
        for exponent in term.w_denominator:
            denominator *= 1 - w * q**exponent
        answer += Fraction(numerator, denominator)
    return answer


class DepthTwoComponentDefectSixTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = defect6
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 6607546)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]),
                         (254, 260))
        self.assertEqual(self.saved["grid_certificates"][-1]["delta"], 6)
        summary = self.saved["summary"]
        for key in ("prefix_shift_normal_form_for_arbitrary_template_proved",
                    "exact_identical_term_compression_preserves_rational_function"):
            self.assertTrue(summary[key])
        self.assertEqual(summary["source_actual_zero_certificate_through_component_defect"], 6)
        self.assertEqual(summary["defect_five_raw_and_compressed_base_terms"], [462, 249])
        self.assertEqual(summary["defect_six_raw_and_compressed_base_terms"], [1716, 628])
        for key in ("general_component_defect_vanishing_proved",
                    "defect_seven_or_higher_actual_closed_form_proved",
                    "short_Gaussian_actual_polynomial_proved", "original_problem_solved",
                    "third_party_pdf_or_full_text_saved", "package_created",
                    "branch01_touched", "main_merged", "uploaded", "next_round_started"):
            self.assertFalse(summary[key])
        boundary = "\n".join(self.saved["scope_boundary"])
        for text in ("arbitrary component defect", "remains unproved", "stop at defect six",
                     "not promoted to a theorem", "No short Gaussian formula",
                     "original problem remain open"):
            self.assertIn(text, boundary)
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("Direct Fraction addition by original denominator group", independent)
        self.assertIn("groups = collections.defaultdict(list)", independent)
        self.assertIn("value += Fraction(numerator, denominator)", independent)
        self.assertNotIn("cleared common denominator; exact integer numerator", independent)

    def test_02_prefix_shift_normal_form_and_round253_raw_term_equivalence(self):
        replay = self.saved["normal_form"]
        self.assertEqual(replay["orders"], list(range(8)))
        self.assertEqual(replay["blocks"], 21845)
        self.assertEqual(replay["rows_sha256"],
                         "1421926b3632f09706ca5d080e537b46f59ab3d0f65d5ab6e775d61056aa9c7b")
        self.assertTrue(replay["all_explicit_double_substitutions_match_shift_normal_form"])
        self.assertTrue(replay["arbitrary_template_theorem_replayed_not_proved_by_finite_rows"])
        total = 0
        for delta in range(8):
            count = 0
            for A_P, A_M, Z, r0 in self.m.decompositions(delta):
                constant, eta_P, eta_M = self.m._block_weights(A_P, A_M, Z)
                del constant, eta_M
                P = self.m.position_data(A_P, eta_P)
                actual = self.m.position_data(A_P, lambda F: eta_P(F) + self.m.omega(F, Z))
                s, H = self.m.prefix_shift(A_P, P, Z, r0)
                self.assertEqual(s, r0 + self.m.omega(self.m.STAR, Z))
                self.assertEqual(H, r0 * len(A_P) + sum(self.m.omega(F, Z) for F in A_P))
                self.assertEqual(actual["power"], P["power"])
                self.assertEqual(actual["q_power"] + r0 * len(A_P), P["q_power"] + H)
                self.assertEqual(tuple(r0 + d for d in actual["denominator"]),
                                 tuple(s + d for d in P["denominator"]))
                count += 1
            self.assertEqual(count, 4**delta)
            total += count
            if delta <= 5:
                self.assertEqual(self.m.raw_generating_terms(delta), defect5.generating_terms(delta))
        self.assertEqual(total, 21845)
        with self.assertRaises(self.m.VerificationError):
            tuple(self.m.decompositions(-1))
        with self.assertRaises(self.m.VerificationError):
            self.m.source_orbit_count(6, 6)

    def test_03_exact_deterministic_compression_preserves_rational_values(self):
        expected = [0, 4, 18, 72, 253, 820, 2464]
        for delta, count in enumerate(expected):
            raw = self.m.raw_generating_terms(delta)
            compressed = self.m.compress_terms(raw)
            self.assertEqual(len(raw), 2 * 4**delta)
            self.assertEqual(len(compressed), count)
            self.assertEqual(compressed, self.m.generating_terms(delta))
            self.assertEqual(compressed, self.m.compress_terms(tuple(reversed(raw))))
            self.assertTrue(all(type(term.coefficient) is int and term.coefficient
                                for term in compressed))
        for delta, raw_count, compressed_count in ((5, 462, 249), (6, 1716, 628)):
            raw = self.m.raw_source_base_terms(delta)
            compressed = self.m.source_base_terms(delta)
            self.assertEqual((len(raw), len(compressed)), (raw_count, compressed_count))
            self.assertEqual(compressed, self.m.compress_terms(tuple(reversed(raw))))
            for q, w in ((2, 3), (3, 2)):
                self.assertEqual(rational_value(raw, q, 2, w),
                                 rational_value(compressed, q, 2, w))
                self.assertNotEqual(rational_value(compressed, q, 2, w), 0)
        term = self.m.RationalTerm(2, 3, 1, 4, (0, 2), (1,))
        same = self.m.RationalTerm(-5, 3, 1, 4, (0, 2), (1,))
        other = self.m.RationalTerm(7, 3, 1, 4, (0, 3), (1,))
        self.assertEqual(self.m.compress_terms((term, same, other)),
                         (self.m.RationalTerm(-3, 3, 1, 4, (0, 2), (1,)),
                          self.m.RationalTerm(7, 3, 1, 4, (0, 3), (1,))))
        self.assertEqual(self.m.compress_terms((term, self.m.RationalTerm(-2, 3, 1, 4, (0, 2), (1,)))), ())

    def test_04_seven_exact_grids_and_defect_six_interpolation(self):
        expected = [
            (1, 2, 0, 0, 1, 1, 4, "38647cb90cbbc5b82f7fce03ba2bdf0268ec628da8bf05b4720c62524a31dc74"),
            (4, 8, 4, 2, 2, 2, 27, "af80b0c13c8901c9cf862a92ef75bb007a0c4d052368b8d9fd1bd76251a889b7"),
            (16, 32, 18, 6, 3, 3, 112, "4af7e54d107485a411bac92b75dcaf8f01ae63c9a2221c0693d112f3f0e35fe0"),
            (64, 128, 72, 13, 4, 4, 350, "ca08e2cb8b572089cb38d91049bd229299d14040d44b1f462b993320ab870be2"),
            (256, 512, 253, 23, 5, 5, 864, "db96f0e8fada6341fc2c95dcf609092667d4438ec7eade11d6460fa10b1d569a"),
            (1024, 2048, 820, 36, 6, 6, 1813, "14abe48685424083248d63a98d80c5d971f3064899c3a3cf498af7926bf19244"),
            (4096, 8192, 2464, 52, 7, 7, 3392, "7937970b63d3dde18b06e4510c1592a3ce6e0346f553a7d46fd8155089e8979d"),
        ]
        rows = self.saved["grid_certificates"]
        self.assertEqual([row["delta"] for row in rows], list(range(7)))
        for row, values in zip(rows, expected):
            blocks, raw_terms, terms, q_max, z_degree, w_degree, cells, digest = values
            self.assertEqual((row["decompositions"], row["raw_signed_terms"],
                              row["compressed_signed_terms"], row["q_min"], row["q_max"],
                              row["q_degree"], row["z_degree"], row["w_degree"],
                              row["exact_integer_grid_cells"]),
                             (blocks, raw_terms, terms, 0, q_max, q_max,
                              z_degree, w_degree, cells))
            self.assertEqual(row["grid_sha256"], digest)
            self.assertEqual(row["evaluation"],
                             "exact zero grid over original rational terms; endpoint arithmetic exact")
            self.assertTrue(row["all_cells_zero"])
            self.assertTrue(row["arbitrary_a_L_identity_proved_by_interpolation"])
            self.assertEqual(row["grid_ranges"],
                             {"q": [2, q_max + 2], "z": [2, z_degree + 2],
                              "w": [2, w_degree + 2]})
            self.assertEqual(cells, (q_max + 1) * (z_degree + 1) * (w_degree + 1))
        self.assertEqual(rows[-1]["grid_ranges"],
                         {"q": [2, 54], "z": [2, 9], "w": [2, 9]})
        self.assertEqual(self.m.grid_certificate(6), rows[-1])

    def test_05_defect_five_462_blocks_compress_losslessly_to_249_terms(self):
        base = self.saved["defect_five_compressed_base_certificate"]
        self.assertEqual((base["source_base_start"], base["raw_blocks"],
                          base["compressed_terms"]), (6, 462, 249))
        self.assertEqual(len(base["source_base_terms"]), 249)
        self.assertEqual(base["terms_sha256"],
                         "a60de87ed23ab5bcc175c5624d977469ba48853f11b1154b94f12b2e435e8c0c")
        self.assertEqual(self.m.raw_source_base_terms(5), defect5.source_base_terms())
        self.assertEqual(len(self.m.source_base_terms(5)), 249)
        expected_counts = [132, 297, 572, 1001, 1638, 2548, 3808]
        self.assertEqual(base["base_replay_orders"], list(range(6, 13)))
        for row, count in zip(base["base_replay"], expected_counts):
            m = row["m"]
            constructed = self.m.base_polynomial(5, m)
            raw = collections.Counter(self.m.raw_source_polynomial(5, m))
            self.assertEqual(collections.Counter(dict(constructed)), raw)
            self.assertEqual(collections.Counter(dict(constructed)), defect5.base_polynomial(m))
            self.assertEqual(row["closed_base_polynomial"], constructed)
            self.assertEqual(row["raw_source_polynomial"], self.m.sparse(raw))
            self.assertEqual(row["raw_source_words"], count)
            self.assertEqual(sum(raw.values()), count)
            self.assertTrue(row["raw_source_coefficients_match"])
        self.assertTrue(base["raw_to_compressed_is_exact_coefficient_aggregation"])
        with self.assertRaises(self.m.VerificationError):
            self.m.base_polynomial(5, 5)
        with self.assertRaises(self.m.VerificationError):
            self.m.closed_slice(5, 6, 1)


    def test_06_defect_six_628_term_base_and_six_coefficient_replays(self):
        base = self.saved["defect_six_base_certificate"]
        self.assertEqual((base["source_base_start"], base["raw_blocks"],
                          base["compressed_terms"]), (7, 1716, 628))
        self.assertEqual(len(base["source_base_terms"]), 628)
        self.assertEqual(base["terms_sha256"],
                         "e10290f3a9d330ed50f08deed15d5c88f83675d5a26f771f55efa709450e8000")
        self.assertEqual(len(self.m.raw_source_base_terms(6)), 1716)
        self.assertEqual(len(self.m.source_base_terms(6)), 628)
        expected_counts = [429, 1001, 2002, 3640, 6188, 9996]
        self.assertEqual(base["base_replay_orders"], list(range(7, 13)))
        for row, count in zip(base["base_replay"], expected_counts):
            m = row["m"]
            constructed = self.m.base_polynomial(6, m)
            raw = collections.Counter(self.m.raw_source_polynomial(6, m))
            self.assertEqual(collections.Counter(dict(constructed)), raw)
            self.assertEqual(row["closed_base_polynomial"], constructed)
            self.assertEqual(row["raw_source_polynomial"], self.m.sparse(raw))
            self.assertEqual(row["raw_source_words"], count)
            self.assertEqual(self.m.source_orbit_count(6, m), count)
            self.assertEqual(count,
                             (m - 5) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) // 720)
            self.assertEqual(sum(raw.values()), count)
            self.assertTrue(row["raw_source_coefficients_match"])
        self.assertTrue(base["arbitrary_order_certificate"])
        self.assertIn("m>=7", base["K_m(q)"])
        with self.assertRaises(self.m.VerificationError):
            self.m.base_polynomial(6, 6)
        with self.assertRaises(self.m.VerificationError):
            self.m.closed_slice(6, 7, 1)

    def test_07_real_nested_replay_and_proved_aggregate_shift(self):
        groups = self.saved["actual_slice_replay"]
        self.assertEqual(len(groups), 15)
        self.assertEqual(sum(row["source_records"] for row in groups), 90657)
        self.assertEqual(sum(len(row["records"]) for row in groups), 15925)
        self.assertEqual([(row["m"], row["a"]) for row in groups],
                         [(m, a) for m in range(8, 13) for a in range(1, m - 6)])
        for group in groups:
            m, a, base = group["m"], group["a"], group["base"]
            self.assertEqual(base, math.comb(m, 2) + m - 6)
            self.assertEqual(group["source_polynomial"], group["actual_polynomial"])
            self.assertEqual(group["actual_polynomial"], group["closed_polynomial"])
            self.assertEqual(group["signed_defect"], [])
            expected_count = ((m - 5) * (m + 2) * (m + 3) * (m + 4) *
                              (m + 5) * (m + 6) // 720)
            self.assertEqual(group["source_records"], expected_count)
            self.assertEqual(group["cut_defect_polynomial"], self.m.base_polynomial(6, m))
            self.assertEqual(group["detailed"], m <= 10)
            self.assertFalse(group["arbitrary_order_proof_depends_on_this_replay"])
            polynomial = dict(group["closed_polynomial"])
            self.assertEqual(max(polynomial), base + a)
            self.assertEqual(sum(polynomial.values()), expected_count)
            for row in group["records"]:
                self.assertEqual(row["residual"], row["predicted_residual"])
                self.assertEqual(row["target_exponent"] - row["image_U"], row["residual"])
                self.assertEqual(row["image_U"], base + a - row["cut_defect"])
                self.assertEqual(row["target_exponent"], base + a - row["source_defect"])
        shifts = self.saved["actual_shift_replay"]
        self.assertEqual(len(shifts), 10)
        self.assertEqual([(row["m"], row["a"]) for row in shifts],
                         [(m, a) for m in range(8, 13) for a in range(1, m - 7)])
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
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_component_defect_six"])
                else:
                    command.append(str(path))
                environment = dict(os.environ) if use_module else None
                if use_module:
                    environment["PYTHONPATH"] = str(ROOT / "src")
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, self.raw)

    def test_09_refuse_overwrite_detect_tampering_and_preserve_60_old_files(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 255
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-two-component-defect-six*.json"))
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
            "src/typeb/transport/oblomkov_depth_two_component_defect_five.py":
                "7f44c781241baa6ba6c95eede813f4e58f32b78c25df849d7a30b353618187fb",
            "测试/只读Oblomkov深度二分量缺陷五验证.py":
                "bbc37db8594173d92f5f069676aefb80af8ff4b55ad2d50d84710fa8cfdcc60a",
            "测试/test_oblomkov_depth_two_component_defect_five.py":
                "6a85d94650de63005cef2eb96ca8b731e266277ad67b2eb85565a9c54f116754",
            "见证/运输/oblomkov-depth-two-component-defect-five.json":
                "271ff1e0e181c6e83e17d2146c4df8306cfc654764d3b84b59aa58851e98a119",
        })
        self.assertEqual(len(expected), 60)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
