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

from typeb.transport import oblomkov_depth_two_interior_crossing as interior

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_interior_crossing.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二内部交叉验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-interior-crossing.json"
EXPECTED_WITNESS_SHA256 = "3e0ecb76ba8785e647b29ec98efa16edf70282f9faf8b0fd604edfebb0c86a46"
EXPECTED_MAIN_SHA256 = "0dd673183693ce0e9f0a4a6f85bacd351560b686df43687672eb5df6df8603e6"
EXPECTED_INDEPENDENT_SHA256 = "9665a0223b0b986b2bbc333821abd6c8eace2058bbc20876738ca0f730e08093"
EXPECTED_TRANSPORT_DIGESTS = [
    "d8e3368c5b65dd8e3ec3bef325383ebc18c76b1ea40224ea421e0e1998ab8797",
    "267b30687872c25a74a3c108a4cd1ec13ed99b8e413a798b294812dc392e528b",
    "2126ba1e43ee3eb80018226789b444c58a64c95e2bf8763df731ea1f2885b3b5",
    "e7d6f1f53c0d7bd02b85d8013d77d05ee854d42faa067d2b7e0040dc639ab499",
    "8eda3404e11bf50b2fd0a6e0bae9e3fe6df735855d1e46ff32691940a8774e78",
    "f81437cc25b26c3764938f61840f93ee8a8d4dc573580d6890583efc210aa5da",
    "5b490af9a6f2df268810d49a2e1823c249ff37e4c01a02ab6235419507a85416",
    "71272517eb29349ea73c829d87780d6695b19540d4b1ff8ad8199660ca054995",
    "8aa1fe560685a56b0c1dfc14062b7d1f668b6a04f4738db9ea92b2f349677045",
    "574a448d83cde102901d61c2c9fcdcc495a6f5ee8ae123fa77e703a9f2620955",
]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def counter(rows) -> collections.Counter:
    return collections.Counter(dict(rows))


class DepthTwoInteriorCrossingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = interior
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_boundary(self):
        self.assertEqual(len(self.raw), 14014)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (256, 262))
        summary = self.saved["summary"]
        for key in ("first_return_defect_and_cross_laws_for_arbitrary_dyck_words_proved",
                    "suffix_Psi_interior_cross_law_for_arbitrary_suffix_proved",
                    "three_block_source_actual_interior_normal_form_proved",
                    "joint_oriented_cross_catalytic_state_identified"):
            self.assertTrue(summary[key])
        for key in ("fixed_suffix_unweighted_left_context_sum_vanishes",
                    "cross_defect_Catalan_telescope_closed",
                    "arbitrary_component_defect_vanishing_proved",
                    "defect_seven_arbitrary_order_identity_or_closed_form_proved",
                    "short_Gaussian_formula_proved", "original_problem_solved",
                    "third_party_pdf_or_full_text_saved", "package_created",
                    "branch01_touched", "main_merged", "uploaded", "next_round_started"):
            self.assertFalse(summary[key])
        self.assertEqual(summary["real_nested_records_replayed"], 66727)
        self.assertEqual(summary["suffix_component_coordinate_checks"], 3197)
        boundary = "\n".join(self.saved["scope_boundary"])
        for text in ("arbitrary legal Dyck words", "not a real nested-cycle record",
                     "does not negate aggregate source-actual vanishing",
                     "both X(Z,W) and X(W,Z)", "No cross-defect Catalan telescope",
                     "original problem remain open"):
            self.assertIn(text, boundary)
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("filter and sort every balanced word", independent)
        self.assertIn("nested_cycle_inverse", independent)
        ast.parse(MODULE_PATH.read_text())
        ast.parse(independent)

    def test_02_first_return_defect_and_oriented_cross_law(self):
        replay = self.saved["first_return_replay"]
        self.assertEqual(replay["primitive_internal_defect_checks"], 23)
        self.assertEqual(replay["left_first_return_cross_checks"], 1472)
        self.assertEqual(replay["primitive_left_cross_checks"], 529)
        self.assertEqual(replay["empty_right_context_checks"], 64)
        self.assertEqual(replay["rows_sha256"],
                         "34c41893bd5a4aa10aadccd75c5729dd8515c222228e7dc9ca6b4656e4c435e7")
        for h in range(1, 5):
            for F in self.m.primitive_words(h):
                W = self.m.interior(F)
                self.assertEqual(self.m.internal_defect(F),
                                 self.m.ell(W) + len(W) // 2)
                for hG in range(4):
                    for G in self.m.dyck_words(hG):
                        self.assertEqual(self.m.cross_words(F, G),
                                         self.m.total_excess(G) + self.m.cross_words(G, W))
        for A, G in (("1010", "1100"), ("11001010", "101100"),
                     ("11001100", ""), ("1011001010", "110100")):
            factors = self.m.dyck_components(A)
            W = factors[0][1:-1]
            rest = "".join(factors[1:])
            predicted = (self.m.total_excess(G) + self.m.cross_words(G, W)
                         + self.m.cross_words(rest, G))
            self.assertEqual(self.m.left_first_return_cross(A, G), predicted)
            self.assertEqual(self.m.cross_words(A, G), predicted)
        with self.assertRaises(self.m.VerificationError):
            self.m.left_first_return_cross("", "10")
        with self.assertRaises(self.m.VerificationError):
            self.m.interior("1010")

    def test_03_suffix_Psi_Omega_and_chain_interior_formula(self):
        replay = self.saved["suffix_interior_cross_replay"]
        self.assertEqual(replay["explicit_suffixes"], 139)
        self.assertEqual(replay["suffix_component_pairs"], 3197)
        self.assertEqual((replay["empty_R_suffixes"], replay["empty_B_suffixes"],
                          replay["multi_component_R_suffixes"]), (9, 73, 108))
        self.assertEqual((replay["empty_interior_checks"],
                          replay["multi_component_interior_checks"]), (139, 1807))
        self.assertEqual(replay["chain_formula_checks"], 695)
        self.assertEqual(replay["rows_sha256"],
                         "0b14f973511ee116fea8fcad7b50e8c544fbf55a45f9e2f1678549bab44981d0")
        for Z in (("10",), ("1100",), ("10", "10", "10"),
                  ("1100", "10", "1100"), ("110100", "1100", "10")):
            B, R = Z[0][1:-1], Z[1:]
            suffix = "".join(Z)
            for h in range(1, 5):
                for F in self.m.primitive_words(h):
                    W = self.m.interior(F)
                    psi = self.m.components(W) + self.m.cross_words(suffix, W) \
                        - self.m.cross_words(W, suffix)
                    self.assertEqual(self.m._psi(F, B, R), psi)
                    self.assertEqual(self.m.psi_interior_cross(F, Z), psi)
                    self.assertEqual(self.m.omega(F, Z), -psi)
                    source, actual = self.m.interior_kernels(W, Z)
                    self.assertEqual(actual - source, -psi)
            for h in range(1, 6):
                F = "1" + "10" * (h - 1) + "0"
                value = (h - 1) * (self.m.total_excess(suffix)
                                   - self.m.cross_words(suffix, self.m.STAR) - 1)
                self.assertEqual(self.m.omega_interior_cross(F, Z), value)
                self.assertEqual(self.m.omega(F, Z), value)

    def test_04_three_block_replay_counts_and_digests(self):
        replay = self.saved["three_block_transport_replay"]
        self.assertEqual(replay["records_including_algebraic_a0"], 125512)
        self.assertEqual(replay["algebraic_a0_records"], 58785)
        self.assertEqual(replay["real_nested_records"], 66727)
        self.assertEqual(replay["empty_middle_records"], 58785)
        self.assertEqual(replay["star_prefix_components"], 66727)
        self.assertEqual([row["records"] for row in replay["rows"]],
                         [1, 4, 14, 48, 165, 572, 2002, 7072, 25194, 90440])
        self.assertEqual([row["real_nested_records"] for row in replay["rows"]],
                         [0, 1, 5, 20, 75, 275, 1001, 3640, 13260, 48450])
        self.assertEqual([row["records_sha256"] for row in replay["rows"]],
                         EXPECTED_TRANSPORT_DIGESTS)
        self.assertTrue(replay["all_source_exponents_match"])
        self.assertTrue(replay["all_real_nested_actual_exponents_match"])
        self.assertTrue(replay["algebraic_a0_extension_is_not_a_nested_record"])

    def test_05_direct_transport_normal_form_and_real_nested_images(self):
        samples = [
            ("10", 1, 0), ("1010", 2, 0), ("1010", 2, 1),
            ("11001010", 3, 2), ("11001100", 2, 1),
            ("10110010", 3, 2), ("1010101010", 4, 2),
        ]
        for D, j, a in samples:
            row = self.m.transport_normal_form(D, j, a)
            source = self.m.ell(D)
            self.assertEqual(row["predicted_source"], source)
            self.assertEqual(row["predicted_actual"] - source,
                             row["predicted_residual"])
            factors = self.m.dyck_components(D)
            Z = factors[j - 1:]
            for index, F in enumerate(factors[:a]):
                omega = self.m.omega_interior_cross(F, Z)
                self.assertEqual(row["actual_kernels"][index]
                                 - row["source_kernels"][index], omega)
            if a:
                nested_source, actual, certificate = self.m.real_nested_exponents(D, j, a)
                self.assertEqual(nested_source, source)
                self.assertEqual(row["predicted_actual"], actual)
                self.assertEqual(row["predicted_residual"], certificate["residual"])
                self.assertEqual(row["predicted_residual"], self.m.residual_local(D, j, a))
                self.assertEqual(actual, len(D) // 2 * (len(D) // 2 - 1) // 2
                                 + j + a - certificate["image_U"])
            else:
                self.assertEqual(row["A"], "")
                self.assertEqual(row["predicted_residual"], 0)
                self.assertEqual(row["predicted_actual"], source)
        self.assertEqual(self.m.transport_normal_form("1010101010", 4, 2)["M"], "10")
        with self.assertRaises(self.m.VerificationError):
            self.m.transport_normal_form("1010", 2, 2)
        with self.assertRaises(self.m.VerificationError):
            self.m.transport_normal_form("1010", 2, -1)

    def test_06_fixed_suffix_counterexample_is_exact_and_bounded(self):
        obstacle = self.saved["fixed_suffix_sum_obstruction"]
        self.assertEqual(obstacle["Z"], ["10"])
        self.assertEqual(obstacle["first_failure_interior_semilength"], 1)
        rows = obstacle["rows"]
        self.assertEqual([row["equal"] for row in rows], [True, False, False, False, False])
        self.assertEqual(rows[1]["source_polynomial"], [[1, 1]])
        self.assertEqual(rows[1]["actual_polynomial"], [[0, 1]])
        self.assertEqual(rows[1]["signed_defect"], [[0, -1], [1, 1]])
        self.assertEqual(rows[3]["source_polynomial"],
                         [[3, 1], [5, 1], [6, 1], [7, 1], [8, 1]])
        self.assertEqual(rows[3]["actual_polynomial"],
                         [[0, 1], [2, 1], [3, 1], [4, 1], [6, 1]])
        explicit = obstacle["order_three_explicit_rows"]
        self.assertEqual([row["W"] for row in explicit],
                         ["101010", "101100", "110010", "110100", "111000"])
        self.assertEqual([row["source_kernel"] for row in explicit], [3, 6, 5, 7, 8])
        self.assertEqual([row["actual_kernel"] for row in explicit], [0, 3, 2, 4, 6])
        self.assertEqual([row["X_W_Z"] for row in explicit], [0, 0, 0, 0, 1])
        self.assertFalse(obstacle["fixed_suffix_unweighted_sum_identity_for_arbitrary_order"])
        self.assertTrue(obstacle["counterexample_is_exact_not_a_finite_vanishing_claim"])
        self.assertTrue(obstacle[
            "does_not_negate_aggregate_source_actual_vanishing_or_joint_state_recursion"])

    def test_07_formula_text_and_no_overclaim(self):
        formulas = self.saved["exact_formula"]
        self.assertIn("c(W)+X(Z,W)-X(W,Z)", formulas["suffix_Psi"])
        self.assertIn("X(W,Z)-X(Z,W)-c(W)", formulas["component_Omega"])
        self.assertIn("K+a*r0", formulas["transport"])
        self.assertIn("e(G)+X(G,W)", formulas["first_return_cross"])
        document = (ROOT / "文档/定理/Oblomkov深度二内部交叉与首返催化状态.md").read_text()
        for text in ("引理262.1", "定理262.2", "定理262.3", "没有闭合跨缺陷 Catalan 望远镜",
                     "没有证明缺陷7任意阶恒等式或闭式", "不是实际嵌套记录",
                     "不否定总量相消", "两个有序交叉权"):
            self.assertIn(text, document)
        self.assertNotIn("定理262.4（跨缺陷", document)

    def test_08_four_end_canonical_outputs(self):
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_interior_crossing"])
                else:
                    command.append(str(path))
                environment = dict(os.environ) if use_module else None
                if use_module:
                    environment["PYTHONPATH"] = str(ROOT / "src")
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, self.raw)

    def test_09_refuse_overwrite_detect_tampering_and_preserve_68_old_files(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 257
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob("oblomkov-depth-two-interior-crossing*.json"))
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
            "src/typeb/transport/oblomkov_depth_two_context_recursion.py":
                "85bce6d00bcf76fa602c3c36c6cf0d7f085bc36712cdfd6ffa50281fba51c17f",
            "测试/只读Oblomkov深度二上下文递归验证.py":
                "fc79e4e58ebf02eea7dc12c7c1e5f9297efe079278313a886536dde37a2b2c2c",
            "测试/test_oblomkov_depth_two_context_recursion.py":
                "609f90998e0cbf610ce80fcb4a5cd5c3797293ac078e85d03aa36188091c05c7",
            "见证/运输/oblomkov-depth-two-context-recursion.json":
                "dc024970951b79139dd8f4e160b5e2c34c01bb63738b3fe6c2da70942324121b",
        })
        self.assertEqual(len(expected), 68)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
