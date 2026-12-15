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

from typeb.transport import oblomkov_depth_two_rotation_cut_recursion as rotation

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_rotation_cut_recursion.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二旋转切口递归验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-rotation-cut-recursion.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度二旋转切口递归与高度剖面.md"
EXPECTED_WITNESS_SHA256 = "0569371128a63998bb441ce88e51ee4321ff875c8c8e0bae4e082b9dce3d094d"
EXPECTED_MAIN_SHA256 = "62eafc68838d4e83cd3c5d81579f2179828205edcda288d607c9bccd06138338"
EXPECTED_INDEPENDENT_SHA256 = "614bbc11c0a558298dd8ee6e1448cc5901e710251b89ba407e620a5a969856a2"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def polynomial(counter) -> tuple:
    return tuple((exponent, counter[exponent]) for exponent in sorted(counter)
                 if counter[exponent])


class DepthTwoRotationCutRecursionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = rotation
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_summary(self):
        self.assertEqual(len(self.raw), 32820)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (258, 264))
        summary = self.saved["summary"]
        for key in ("rotation_inverse_component_fibers_proved", "ell_rotation_excess_law_proved",
                    "joint_h_c_ell_finite_adjacent_recursion_proved",
                    "joint_h_c_ell_q_functional_equation_proved",
                    "height_profile_rotation_cut_representation_proved",
                    "ell_inclusive_high_shift_tail_proved",
                    "star_source_kernel_determined_by_scalar_triangle"):
            self.assertTrue(summary[key])
        for key in ("scalar_ell_component_triangle_determines_star_actual",
                    "base_height_profile_cut_transform_recursively_closed",
                    "full_ell_and_ordered_crossing_Catalan_recursion_proved",
                    "full_source_actual_kernel_Catalan_recursion_proved",
                    "cross_defect_Catalan_telescope_closed",
                    "arbitrary_component_defect_vanishing_proved",
                    "defect_seven_arbitrary_order_identity_or_closed_form_proved",
                    "short_Gaussian_formula_proved", "original_problem_solved",
                    "third_party_pdf_or_full_text_saved", "package_created",
                    "branch01_touched", "main_merged", "uploaded", "next_round_started"):
            self.assertFalse(summary[key])
        self.assertEqual(summary["rotation_inverse_fiber_records"], 6917)
        self.assertEqual(summary["ell_component_distribution_checks"], 46)
        self.assertEqual(summary["fixed_suffix_source_actual_checks"], 18495)
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("Filter and sort every balanced binary word", independent)
        ast.parse(MODULE_PATH.read_text())
        ast.parse(independent)

    def test_02_rotation_inverse_fibers_and_height_profiles(self):
        replay = self.saved["rotation_inverse_and_profile_replay"]
        self.assertEqual(replay["inverse_fiber_records"], 6917)
        self.assertEqual(replay["profile_coordinate_checks"], 27337)
        records = coordinates = 0
        for n in range(9):
            seen = set()
            for B in self.m.dyck_words(n):
                for r in range(self.m.components(B) + 1):
                    A = self.m.rotation_inverse(B, r)
                    rotated, W, A0 = self.m.rotation_decomposition(A)
                    self.assertEqual((rotated, self.m.components(A0)), (B, r))
                    self.assertEqual(A, "1" + W + "0" + A0)
                    self.assertEqual((len(A) // 2, self.m.components(A)), (n + 1, r + 1))
                    self.assertEqual(self.m.ell(A), self.m.ell(B) + n - r)
                    self.assertEqual(self.m.ell(A), self.m.ell(B) + self.m.total_excess(A))
                    profile = self.m.rotation_profile(A)
                    coordinates += len(profile)
                    records += 1
                    seen.add(A)
            self.assertEqual(seen, set(self.m.dyck_words(n + 1)))
        self.assertEqual((records, coordinates), (6917, 27337))

    def test_03_ell_component_recurrence_against_direct_words(self):
        replay = self.saved["ell_component_recursion_replay"]
        self.assertEqual(replay["distribution_checks"], 46)
        self.assertEqual(replay["word_checks"], 6918)
        self.assertEqual(replay["distribution_rows"], 466)
        self.assertEqual(replay["rows_sha256"],
                         "4c6176de87a47ad6b3003ff54d79d8d19408a7147552b6a3e52460b0eba6756a")
        for n in range(10):
            component_values = (0,) if n == 0 else range(1, n + 1)
            for c in component_values:
                direct = self.m.enumerated_ell_component_polynomial(n, c)
                predicted = self.m.ell_component_polynomial(n, c)
                self.assertEqual(predicted, direct, (n, c))
                if n:
                    left = self.m.shift_polynomial(
                        self.m.ell_component_polynomial(n - 1, c - 1), n - c)
                    right = self.m.shift_polynomial(
                        self.m.ell_component_polynomial(n, c + 1), 1)
                    self.assertEqual(self.m.add_polynomials(left, right), direct)
        self.assertEqual(self.m.q_functional_equation_defect(), ())

    def test_04_functional_equation_from_independent_direct_polynomials(self):
        order = 7
        direct = {}
        for n in range(order + 1):
            for c in range(n + 1):
                counter = collections.Counter()
                for A in self.m.dyck_words(n):
                    if self.m.components(A) == c:
                        counter[self.m.ell(A)] += 1
                direct[n, c] = polynomial(counter)

        def evaluation(mode):
            answer = collections.Counter()
            for (n, c), rows in direct.items():
                for exponent, coefficient in rows:
                    if mode == "F":
                        key = (n, c, exponent)
                    elif mode == "one":
                        key = (n, 0, exponent + n)
                    else:
                        key = (n, c, exponent + n - c)
                    answer[key] += coefficient
            return answer

        F, G1, Gtq = evaluation("F"), evaluation("one"), evaluation("tq")
        lhs = collections.Counter()
        for (n, c, exponent), coefficient in F.items():
            lhs[n, c, exponent + 1] += coefficient
            lhs[n, c + 1, exponent] -= coefficient
        rhs = collections.Counter({(0, 0, 1): 1, (0, 1, 0): -1})
        for (n, c, exponent), coefficient in G1.items():
            rhs[n + 1, c + 1, exponent + 1] += coefficient
        for (n, c, exponent), coefficient in Gtq.items():
            rhs[n + 1, c + 2, exponent] -= coefficient
        defect = lhs.copy()
        defect.subtract(rhs)
        defect = {key: value for key, value in defect.items()
                  if key[0] <= order and value}
        self.assertEqual(defect, {})
        self.assertEqual(self.saved["ell_component_recursion_replay"]
                         ["q_functional_equation_lhs_sha256"],
                         "db2104037fe9d8eac081d43b155db64793b4a7fce913e2e717f4d8b1bdafc421")

    def test_05_fixed_suffix_rotation_cut_law(self):
        replay = self.saved["fixed_suffix_rotation_cut_replay"]
        self.assertEqual(replay["source_actual_checks"], 18495)
        checks = 0
        for hZ in range(4):
            for Z in self.m.dyck_words(hZ):
                for n in range(1, 9):
                    for A in self.m.dyck_words(n):
                        direct = self.m.kernel_values(Z, A)
                        predicted = self.m.rotation_kernel_values(Z, A)
                        self.assertEqual(predicted, direct, (Z, A))
                        checks += 1
        self.assertEqual(checks, 18495)

    def test_06_star_source_actual_and_minimal_N2_obstruction(self):
        replay = self.saved["star_kernel_replay"]
        self.assertEqual(replay["distribution_checks"], 46)
        self.assertEqual(replay["rows_sha256"],
                         "775df4b161d9b6dd3cb24f5b287502be05de3d10dc90f0aefb87d8c1751fb731")
        for n in range(9):
            component_values = (0,) if n == 0 else range(1, n + 1)
            for c in component_values:
                self.assertEqual(self.m.star_source_polynomial(n, c),
                                 self.m.enumerated_star_polynomial(n, c))
                self.assertEqual(self.m.rotation_star_polynomial(n, c, True),
                                 self.m.enumerated_star_polynomial(n, c, True))
        obstruction = self.saved["star_actual_N2_obstruction"]
        left, right = obstruction["words"]
        self.assertEqual((left, right), ("10110100", "11100010"))
        self.assertEqual((len(left) // 2, self.m.components(left), self.m.ell(left)),
                         (len(right) // 2, self.m.components(right), self.m.ell(right)))
        self.assertEqual(obstruction["N2_values"], [2, 1])
        self.assertEqual(obstruction["source_values"], [10, 10])
        self.assertEqual(obstruction["actual_values"], [6, 7])
        self.assertFalse(obstruction["scalar_ell_component_triangle_determines_star_actual"])

    def test_07_ell_inclusive_high_shift_tail(self):
        replay = self.saved["ell_inclusive_high_shift_tail_replay"]
        self.assertEqual(replay["distribution_checks"], 72)
        self.assertEqual(replay["word_checks"], 5634)
        self.assertEqual(replay["rows_sha256"],
                         "1dac919d32e45b815fd79a0299929be8deef2237c34fc257e6c0f68ce67aefb4")
        for hZ in range(4):
            for Z in self.m.dyck_words(hZ):
                k = self.m.tail_level(Z) + 1
                for n in range(8):
                    direct = collections.Counter()
                    for A in self.m.dyck_words(n):
                        values = self.m.shifted_schedule_values(Z, A, k)
                        self.assertEqual(values, (n, hZ * n, hZ * n))
                        direct[self.m.ell(A)] += 1
                    self.assertEqual(polynomial(direct), self.m.ell_tail_polynomial(n))

    def test_08_documentation_and_four_end_canonical_outputs(self):
        text = DOCUMENT_PATH.read_text()
        for fragment in ("264. Oblomkov 深度二旋转切口递归与高度剖面",
                         "引理264.1", "定理264.2", "定理264.3", "推论264.4",
                         "命题264.5", "G_{n,c}=q^{n-c}G_{n-1,c-1}+qG_{n,c+1}",
                         "mathcal C_{R_q\\mathbf u,S\\mathbf u}(zq,q)",
                         "10110100", "11100010", "不自动开始第259轮"):
            self.assertIn(fragment, text)
        for digest in (EXPECTED_WITNESS_SHA256, EXPECTED_MAIN_SHA256,
                       EXPECTED_INDEPENDENT_SHA256):
            self.assertIn(digest, text)
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_rotation_cut_recursion"])
                else:
                    command.append(str(path))
                environment = dict(os.environ) if use_module else None
                if use_module:
                    environment["PYTHONPATH"] = str(ROOT / "src")
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, self.raw)

    def test_09_refuse_overwrite_detect_tampering_and_preserve_old_files(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 259
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob("oblomkov-depth-two-rotation-cut-recursion*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

        def literal_dictionaries(path):
            answer = []
            for node in ast.walk(ast.parse(path.read_text())):
                value = None
                if isinstance(node, ast.Assign) and any(isinstance(target, ast.Name) and
                                                        target.id == "expected" for target in node.targets):
                    try:
                        value = ast.literal_eval(node.value)
                    except (TypeError, ValueError):
                        pass
                elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and \
                        node.func.attr == "update" and node.args:
                    try:
                        value = ast.literal_eval(node.args[0])
                    except (TypeError, ValueError):
                        pass
                if isinstance(value, dict):
                    answer.append(value)
            return answer

        base = next(item for item in literal_dictionaries(
            ROOT / "测试/test_oblomkov_depth_two_second_next_slice.py") if len(item) == 40)
        update12 = next(item for item in literal_dictionaries(
            ROOT / "测试/test_oblomkov_depth_two_component_defect_four.py") if len(item) == 12)
        update16 = next(item for item in literal_dictionaries(
            ROOT / "测试/test_oblomkov_depth_two_interior_crossing.py") if len(item) == 16)
        expected = {**base, **update12, **update16}
        expected.update({
            "src/typeb/transport/oblomkov_depth_two_interior_crossing.py":
                "0dd673183693ce0e9f0a4a6f85bacd351560b686df43687672eb5df6df8603e6",
            "测试/只读Oblomkov深度二内部交叉验证.py":
                "9665a0223b0b986b2bbc333821abd6c8eace2058bbc20876738ca0f730e08093",
            "测试/test_oblomkov_depth_two_interior_crossing.py":
                "8d2911d4a99865de6d797ab23144267dc62484e81b956e210968432626f433b5",
            "见证/运输/oblomkov-depth-two-interior-crossing.json":
                "3e0ecb76ba8785e647b29ec98efa16edf70282f9faf8b0fd604edfebb0c86a46",
            "src/typeb/transport/oblomkov_depth_two_crossing_shift_tower.py":
                "4ad9b968954b485a7f35c761a6ffa24e20e265ea3b661a6ada67c7444df469e4",
            "测试/只读Oblomkov深度二交叉平移塔验证.py":
                "6a47feca5259d90cb6df66a71b4afc885219888e72ed856676a3c5c3ad18dd4a",
            "测试/test_oblomkov_depth_two_crossing_shift_tower.py":
                "40d5d895e496d4af865a38e08a1a8e690f8d4893f232b7bb4b6b5dee38cecfab",
            "见证/运输/oblomkov-depth-two-crossing-shift-tower.json":
                "f4f4d8a139bb78c502a757613d670997181d9fe527266f7bdc6189f5643bce14",
        })
        self.assertEqual(len(expected), 76)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)
        for name, digest in {
            "文档/定理/Oblomkov深度二交叉平移塔与Catalan尾.md":
                "6140fae3f3cc185d23a1c2d91abb2a9bfb6c4b63a0664cfb5b542c3651c7f49f",
            "思维过程/第257轮-2026-12-14.md":
                "0ebfabb35b7569dd09f396abb124e7490b7c1dfa0bd0da4375e33135e207579a",
        }.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
