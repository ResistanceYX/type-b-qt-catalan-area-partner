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

from typeb.transport import oblomkov_depth_two_context_recursion as context

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_context_recursion.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二上下文递归验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-context-recursion.json"
EXPECTED_WITNESS_SHA256 = "dc024970951b79139dd8f4e160b5e2c34c01bb63738b3fe6c2da70942324121b"
EXPECTED_MAIN_SHA256 = "85bce6d00bcf76fa602c3c36c6cf0d7f085bc36712cdfd6ffa50281fba51c17f"
EXPECTED_INDEPENDENT_SHA256 = "fc79e4e58ebf02eea7dc12c7c1e5f9297efe079278313a886536dde37a2b2c2c"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def counter(rows) -> collections.Counter:
    return collections.Counter(dict(rows))


class DepthTwoContextRecursionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = context
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 117707)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (255, 261))
        summary = self.saved["summary"]
        for key in ("star_zero_law_for_arbitrary_suffix_proved",
                    "Omega_equals_minus_Psi_for_arbitrary_component_proved",
                    "actual_prefix_shift_s_equals_r0_proved",
                    "leading_star_geometric_factors_for_arbitrary_block_proved",
                    "left_context_residual_recursion_proved"):
            self.assertTrue(summary[key])
        for key in ("cross_defect_Catalan_telescope_closed",
                    "arbitrary_component_defect_vanishing_proved",
                    "defect_seven_arbitrary_order_identity_or_closed_form_proved",
                    "fixed_left_context_strata_vanish", "short_Gaussian_formula_proved",
                    "original_problem_solved", "third_party_pdf_or_full_text_saved",
                    "package_created", "branch01_touched", "main_merged",
                    "uploaded", "next_round_started"):
            self.assertFalse(summary[key])
        self.assertEqual(summary["defect_seven_real_nested_records"], 57356)
        boundary = "\n".join(self.saved["scope_boundary"])
        for text in ("arbitrary legal words", "finite real nested obstruction",
                     "not a grid certificate", "naive context-by-context",
                     "not independent telescopes", "remain unproved", "original problem remain open"):
            self.assertIn(text, boundary)
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("filter and sort every balanced word", independent)
        self.assertIn("nested_cycle_inverse", independent)
        ast.parse(MODULE_PATH.read_text())
        ast.parse(independent)

    def test_02_star_zero_Omega_minus_Psi_and_chain_formula(self):
        replay = self.saved["coordinate_law_replay"]
        self.assertEqual(replay["explicit_suffixes"], 119490)
        self.assertEqual(replay["omega_minus_psi_checks"], 716940)
        self.assertEqual(replay["chain_formula_checks"], 597450)
        self.assertEqual((replay["empty_R_suffixes"], replay["empty_B_suffixes"],
                          replay["multi_component_R_suffixes"]), (626, 67353, 116809))
        self.assertEqual(replay["rows_sha256"],
                         "3e797b3df1a25c99782495cc4eb7159edaf77ae5aa82b43a2bdadb318b8a0981")
        self.assertEqual(replay["chain_omega_ranges"],
                         [[1, 0, 0], [2, -1, 6], [3, -2, 12], [4, -3, 18], [5, -4, 24]])
        for Z in (("10",), ("1100",), ("10", "10", "10"),
                  ("1100", "10", "1100"), ("110100", "1100", "10")):
            B, R = Z[0][1:-1], Z[1:]
            r = self.m.b_values("".join(R))
            self.assertEqual(self.m._phi(self.m.STAR, B, R), 1 - len(R))
            self.assertEqual(self.m._psi(self.m.STAR, B, R), 0)
            self.assertEqual(self.m.omega(self.m.STAR, Z), 0)
            self.assertEqual(r.count(1), len(R))
            for h in range(1, 6):
                F = self.m.chain_component(h)
                self.assertEqual(self.m.omega(F, Z),
                                 (h - 1) * (r.count(2) + self.m.components(B) - 1))
            for F in self.m.OMEGA_FAMILIES:
                self.assertEqual(self.m.omega(F, Z), -self.m.psi_on_suffix(F, Z))
        self.assertTrue(replay["finite_replay_not_the_proof_of_arbitrary_coordinate_theorems"])
        with self.assertRaises(self.m.VerificationError):
            self.m.chain_component(0)
        with self.assertRaises(self.m.VerificationError):
            tuple(self.m.decompositions(-1))

    def test_03_simplified_shift_and_leading_star_factors_on_all_blocks(self):
        replay = self.saved["simplified_shift_and_leading_factor_replay"]
        self.assertEqual(replay["blocks"], 21845)
        self.assertEqual(replay["rows_sha256"],
                         "ca474045e6922c786d5dc64db5f27008b91c6cd9af91d399bfb0afe8efb33d54")
        self.assertEqual((replay["source_leading_factor"], replay["actual_leading_factor"]),
                         ("1-z*q^e", "1-z*q^delta"))
        total = 0
        for delta in range(8):
            count = 0
            for A_P, A_M, Z, r0 in self.m.decompositions(delta):
                _, eta_P, _ = self.m._block_weights(A_P, A_M, Z)
                P = self.m.position_data(A_P, eta_P)
                Pa = self.m.position_data(A_P, lambda F: eta_P(F) + self.m.omega(F, Z))
                old = self.m.prefix_shift(A_P, P, Z, r0)
                new = self.m.simplified_prefix_shift(A_P, Z, r0)
                self.assertEqual(old, new)
                self.assertEqual(new[0], r0)
                self.assertEqual(Pa["denominator"], P["denominator"])
                index = 1 if A_P else 0
                self.assertEqual(P["denominator"][index], delta - r0)
                self.assertEqual(r0 + Pa["denominator"][index], delta)
                count += 1
            self.assertEqual(count, 4**delta)
            total += count
        self.assertEqual(total, 21845)

    def test_04_arbitrary_context_recursion_and_leading_star_specialization(self):
        replay = self.saved["context_recursion_replay"]
        self.assertEqual(replay["base_records"], 18277)
        self.assertEqual(replay["contextual_records"], 146216)
        self.assertEqual(replay["direct_coordinate_residual_checks"], 146216)
        expected_digests = [
            "71d8ae0a951fe4cd9c3b92781e9fadec7414c9285a57514992009fb8e5f41676",
            "4329f8c7efd0538ca72c84abe819de6751c9127aa4c0fadf4934e2457e582275",
            "80e01314889c46c455c6fb017c0e7b790e202d34222c92853fa8578e8413395f",
            "78fed8fc44bab418f71dedad3ecf399a535b84e832b9f2f2412d9ec0879e8c58",
            "e531ea42aa9816637b8b2122791c2ff5a9eedbf518ef2fc75c087e56dded5c34",
            "eb3b00310322d7258a226979ea239dc30dc4c6b9ac9546fcf724c2e283a59677",
            "16bc1a7c7e01f2dcbe550973c5360de0faf7e2f588020e46b1f900531caf7505",
            "a36d6ec036fe5014ec4adbfdcd98fc8d86d731d582598d54ee664af3674b07af",
        ]
        self.assertEqual([row["Y"] for row in replay["contexts"]], list(self.m.CONTEXT_WORDS))
        self.assertEqual([row["rows_sha256"] for row in replay["contexts"]], expected_digests)
        self.assertTrue(all(row["records"] == 18277 for row in replay["contexts"]))
        for D, j, a in (("101010", 2, 1), ("11001010", 3, 2), ("11001100", 2, 1)):
            for Y in self.m.CONTEXT_WORDS:
                row = self.m.context_prediction(Y, D, j, a)
                self.assertEqual(self.m.ell(row["W"]), row["predicted_source_ell"])
                self.assertEqual(self.m.residual_local(row["W"], row["J"], row["A"]),
                                 row["predicted_residual"])
                self.assertEqual(self.m.coordinate_residual(row["W"], row["J"], row["A"])["residual"],
                                 row["predicted_residual"])
        D, j, a = "11001010", 3, 2
        base_E = self.m.ell(D) + self.m.residual_local(D, j, a)
        row = self.m.context_prediction("10", D, j, a)
        self.assertEqual(row["predicted_source_ell"] - self.m.ell(D), self.m.total_excess(D))
        self.assertEqual(row["predicted_residual"] - self.m.residual_local(D, j, a), row["r0"])
        self.assertEqual(row["predicted_actual_exponent"] - base_E, len(D) // 2 - j)
        with self.assertRaises(self.m.VerificationError):
            self.m.context_prediction("10", "1010", 1, 1)

    def test_05_defect_seven_real_nested_fixed_a_diagnostics(self):
        obstacle = self.saved["defect_seven_obstacle_diagnostic"]
        self.assertEqual(obstacle["real_nested_records"], 57356)
        self.assertEqual(obstacle["aggregate_signed_defect"], [])
        rows = obstacle["fixed_a_slices"]
        self.assertEqual([(row["m"], row["a"]) for row in rows],
                         [(9, 1), (10, 1), (10, 2), (11, 1), (11, 2), (11, 3)])
        self.assertEqual([row["source_records"] for row in rows],
                         [3432, 7072, 7072, 13260, 13260, 13260])
        self.assertEqual([row["records_sha256"] for row in rows], [
            "2f0bb9c395e642959f489f124bdd4255a9bb1f754a827e26980445e62f3e1fc5",
            "e7801369fc7cafc9f7494210622aad6d313b527ab65109721c9caf335821876a",
            "60ee463e5882f57c4cf0587f546e3d6547de17daed4076ccd8425abc7caa8d9b",
            "b6d7f57aab619f95f0649e163d2754367a146c8624d8b991bb0252f37424bc3e",
            "afb257e3a845f0f7e1e46c4b10a4c090c05ca0ecfc273ce49a1c339808d6dd96",
            "a79f5d81fdb230ca29399876ad7f57d7260a60155d26d96db0a1719f3393f1ad",
        ])
        for row in rows:
            self.assertEqual(row["source_polynomial"], row["actual_polynomial"])
            self.assertEqual(row["signed_defect"], [])
            self.assertTrue(row["finite_real_nested_slice"])
        self.assertFalse(obstacle["arbitrary_order_defect_seven_identity_proved_here"])
        self.assertTrue(obstacle["finite_diagnostic_not_grid_or_formal_closure"])
        D, j, a = "1010101010", 2, 1
        source, actual, certificate = self.m.real_nested_exponents(D, j, a)
        self.assertEqual(actual - source, certificate["residual"])
        self.assertEqual(actual, 10 + j + a - certificate["image_U"])

    def test_06_nonzero_context_obstruction_and_tail_sum_negative_control(self):
        obstacle = self.saved["defect_seven_obstacle_diagnostic"]
        excess = obstacle["order_eleven_context_excess_strata"]
        self.assertEqual([row["context_excess"] for row in excess], list(range(8)))
        self.assertEqual([row["records"] for row in excess],
                         [57356, 6006, 3773, 2910, 2520, 2364, 2343, 2288])
        self.assertEqual([row["signed_defect_l1"] for row in excess],
                         [2014, 1078, 436, 154, 508, 786, 996, 1122])
        for row in excess:
            values = [value for _, value in row["signed_defect"]]
            self.assertEqual(sum(values), 0)
            self.assertTrue(any(value > 0 for value in values))
            self.assertTrue(any(value < 0 for value in values))
            self.assertEqual(sum(abs(value) for value in values), row["signed_defect_l1"])
        selected = obstacle["order_eleven_selected_contexts"]
        self.assertEqual([row["records"] for row in selected],
                         [39780, 14144, 3432, 1001, 4004, 1001, 1144, 1144])
        self.assertEqual([row["signed_defect_l1"] for row in selected],
                         [0, 1252, 788, 298, 516, 298, 160, 84])
        for row in selected:
            values = [value for _, value in row["signed_defect"]]
            self.assertEqual(sum(values), 0)
            self.assertEqual(not values, row["fixed_context_stratum_vanishes"])
        tails = obstacle["order_eleven_tail_sum_controls"]
        self.assertEqual(len(tails), 6)
        for row in tails:
            self.assertEqual(row["signed_defect"], [])
            self.assertFalse(row["independent_telescope"])
            self.assertIn("tail sum", row["reason"])
        self.assertTrue(obstacle["tail_zero_layers_are_not_new_telescopes"])

    def test_07_formula_text_and_no_overclaim(self):
        formulas = self.saved["exact_formula"]
        self.assertIn("Omega(F;B,R)=-Psi", formulas["component_Omega"])
        self.assertIn("s=r0", formulas["prefix_shift"])
        self.assertIn("1-z*q^delta", formulas["leading_star_factors"])
        self.assertIn("n*r0", formulas["context_recursion"])
        document = (ROOT / "文档/定理/Oblomkov深度二星号零律与上下文递归.md").read_text()
        for text in ("定理261.1", "定理261.2", "定理261.3", "没有闭合跨缺陷 Catalan 望远镜",
                     "没有证明缺陷7任意阶闭式", "不是独立新望远镜", "同时计入正、负系数"):
            self.assertIn(text, document)
        self.assertNotIn("定理261.5（缺陷7", document)

    def test_08_four_end_canonical_outputs(self):
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_context_recursion"])
                else:
                    command.append(str(path))
                environment = dict(os.environ) if use_module else None
                if use_module:
                    environment["PYTHONPATH"] = str(ROOT / "src")
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, self.raw)

    def test_09_refuse_overwrite_detect_tampering_and_preserve_64_old_files(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 256
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob("oblomkov-depth-two-context-recursion*.json"))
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
            "src/typeb/transport/oblomkov_depth_two_component_defect_six.py":
                "225d01c3a1ab5a9340493d5503b0619d452d215d78e6ae7b6b3d6124f00933bb",
            "测试/只读Oblomkov深度二分量缺陷六验证.py":
                "df86dcf486a4b356a4e594bf24fb4f1883444f9fc18cd448b69b56702e3881f9",
            "测试/test_oblomkov_depth_two_component_defect_six.py":
                "807bdb360bf39bd3068348d3e70afdb4593ca6a039b786c87240d2f13cd62855",
            "见证/运输/oblomkov-depth-two-component-defect-six.json":
                "70f4e211951b93f65162387b33dd3c5ce79814ad2591b47292c937cee4bcc583",
        })
        self.assertEqual(len(expected), 64)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
