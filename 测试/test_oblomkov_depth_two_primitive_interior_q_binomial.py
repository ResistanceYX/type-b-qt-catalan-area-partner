from __future__ import annotations

import ast
import hashlib
import itertools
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

from typeb.transport import oblomkov_depth_two_primitive_interior_q_binomial as interior

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_primitive_interior_q_binomial.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二本原内部q二项式验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-primitive-interior-q-binomial.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度二本原内部q二项式与星号实际核.md"
EXPECTED_WITNESS_SHA256 = "da33f597f0b0f2aabdbfeb8a09f6ebcb9696847ff8860772f3db37b66cdda030"
EXPECTED_MAIN_SHA256 = "fdfdc7689ae67ffea750976406efe6eb1b59b715d8c8c7d37f56eb3030ed5c5c"
EXPECTED_INDEPENDENT_SHA256 = "17790de4874870c8b6fdd9bb3b0f65cfbe3e84eb033d6968c9104982642f0622"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class PrimitiveInteriorQBinomialTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = interior
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_summary(self):
        self.assertEqual(len(self.raw), 25931)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (259, 265))
        summary = self.saved["summary"]
        for key in ("primitive_ordered_cross_interior_law_proved", "rotation_N2_cut_law_proved",
                    "ell_N2_primitive_interior_identity_proved", "D_and_weak_composition_bijection_proved",
                    "joint_h_c_ell_N2_q_binomial_closed_form_proved",
                    "scalar_G_interior_q_binomial_transform_proved",
                    "star_source_kernel_determined_by_scalar_triangle",
                    "star_actual_aggregate_closed_form_proved",
                    "aggregate_star_actual_polynomial_determined_by_full_G_triangle"):
            self.assertTrue(summary[key])
        for key in ("pointwise_h_c_ell_determines_star_actual", "c_N2_transpose_symmetry",
                    "base_height_profile_cut_transform_recursively_closed",
                    "full_ell_and_ordered_crossing_Catalan_recursion_proved",
                    "full_source_actual_kernel_Catalan_recursion_proved",
                    "cross_defect_Catalan_telescope_closed", "arbitrary_component_defect_vanishing_proved",
                    "defect_seven_arbitrary_order_identity_or_closed_form_proved",
                    "short_Gaussian_formula_proved", "original_problem_solved",
                    "third_party_pdf_or_full_text_saved", "package_created", "branch01_touched",
                    "main_merged", "uploaded", "next_round_started"):
            self.assertFalse(summary[key])
        self.assertEqual(summary["primitive_interior_word_checks"], 6917)
        self.assertEqual(summary["joint_distribution_checks"], 166)
        self.assertEqual(summary["star_distribution_checks"], 46)
        self.assertEqual(summary["extended_G_transform_checks"], 121)
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("Filter and sort every balanced binary word", independent)
        tree = ast.parse(independent)
        imported = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.extend(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                imported.append(node.module or "")
        self.assertFalse(any(name.startswith(("typeb", "src")) for name in imported))
        ast.parse(MODULE_PATH.read_text())

    def test_02_primitive_wrapper_crossing_and_rotation_N2(self):
        replay = self.saved["primitive_interior_word_replay"]
        self.assertEqual(replay["word_checks"], 6917)
        self.assertEqual(replay["primitive_ordered_cross_checks"], 18277)
        self.assertEqual(replay["rotation_N2_cut_checks"], 6917)
        words = pairs = 0
        for n in range(1, 10):
            for A in self.m.dyck_words(n):
                factors = self.m.dyck_components(A)
                for factor in factors:
                    U = factor[1:-1]
                    self.assertEqual(self.m.ell(factor), self.m.ell(U) + len(U) // 2)
                    self.assertEqual(self.m.height_counts(factor)[2], self.m.components(U))
                for i in range(len(factors)):
                    for j in range(i + 1, len(factors)):
                        left, right = factors[i], factors[j]
                        U, V = left[1:-1], right[1:-1]
                        predicted = (self.m.cross_words(U, V) + len(U) // 2 +
                                     len(V) // 2 - self.m.components(U))
                        self.assertEqual(self.m.primitive_cross_value(left, right), predicted)
                        self.assertEqual(predicted, self.m.cross_words(left, right))
                        pairs += 1
                self.assertEqual(self.m.rotation_n2_value(A), self.m.height_counts(A)[2])
                words += 1
        self.assertEqual((words, pairs), (6917, 18277))

    def test_03_interior_identities_and_D_composition_bijection(self):
        replay = self.saved["primitive_interior_word_replay"]
        self.assertEqual(replay["unique_D_and_composition_keys"], 6917)
        checks = keys = 0
        for n in range(1, 10):
            for k in range(1, n + 1):
                seen = set()
                selected = [A for A in self.m.dyck_words(n) if self.m.components(A) == k]
                for A in selected:
                    interiors = self.m.primitive_interiors(A)
                    D = "".join(interiors)
                    composition = tuple(self.m.components(U) for U in interiors)
                    key = (D, composition)
                    self.assertNotIn(key, seen)
                    seen.add(key)
                    ell_value, N2, source, actual = self.m.interior_kernel_values(A)
                    m = n - k
                    self.assertEqual(ell_value, self.m.ell(A))
                    self.assertEqual(N2, self.m.components(D))
                    self.assertEqual(N2, sum(composition))
                    self.assertEqual(source, ell_value + n + m)
                    self.assertEqual(actual, ell_value + 2 * m - N2)
                    self.assertEqual(actual, self.m.star_kernel_values(A)[1])
                    checks += 1
                possible = sum(math.comb(self.m.components(D) + k - 1, k - 1)
                               for D in self.m.dyck_words(n - k))
                self.assertEqual(len(seen), len(selected))
                self.assertEqual(len(seen), possible)
                keys += len(seen)
        self.assertEqual((checks, keys), (6917, 6917))

    def test_04_q_binomial_equals_homogeneous_and_direct_compositions(self):
        for k in range(1, 6):
            for s in range(6):
                direct = {}
                for composition in itertools.product(range(s + 1), repeat=k):
                    if sum(composition) != s:
                        continue
                    exponent = -sum((k - i) * value
                                    for i, value in enumerate(composition, 1))
                    direct[exponent] = direct.get(exponent, 0) + 1
                direct = tuple(sorted(direct.items()))
                self.assertEqual(self.m.interior_composition_polynomial(k, s), direct)
                self.assertEqual(self.m.gaussian_binomial_at_q_inverse(s + k - 1, k - 1), direct)
        # Independently add one variable q^-(k-1) at a time.
        homogeneous = {(1, 0): ((0, 1),)}
        for k in range(1, 7):
            for s in range(7):
                if (k, s) in homogeneous:
                    continue
                if k == 1 or s == 0:
                    value = ((0, 1),)
                else:
                    value = self.m.add_laurent(
                        homogeneous[k - 1, s],
                        self.m.shift_laurent(homogeneous[k, s - 1], -(k - 1)))
                homogeneous[k, s] = value
                self.assertEqual(value, self.m.interior_composition_polynomial(k, s))

    def test_05_joint_ell_N2_formula_against_direct_enumeration(self):
        replay = self.saved["q_binomial_closed_form_replay"]
        self.assertEqual(replay["joint_distribution_checks"], 166)
        self.assertEqual(replay["joint_word_checks"], 6918)
        self.assertEqual(replay["joint_distribution_rows"], 1096)
        self.assertEqual(replay["joint_rows_sha256"],
                         "e0f828488d8d4e89c51b4ad63b317415bca92d147576c91b995f94f71c9a28c8")
        checks = words = rows = 0
        for n in range(10):
            component_values = (0,) if n == 0 else range(1, n + 1)
            for k in component_values:
                for s in range(n - k + 1):
                    direct = self.m.enumerated_ell_n2_polynomial(n, k, s)
                    predicted = self.m.ell_n2_polynomial(n, k, s)
                    self.assertEqual(predicted, direct, (n, k, s))
                    self.assertTrue(all(exponent >= 0 for exponent, coefficient in predicted))
                    checks += 1
                    words += sum(coefficient for exponent, coefficient in direct)
                    rows += len(direct)
        self.assertEqual((checks, words, rows), (166, 6918, 1096))

    def test_06_scalar_G_transform_and_star_aggregate_closed_forms(self):
        replay = self.saved["q_binomial_closed_form_replay"]
        self.assertEqual(replay["extended_G_transform_checks"], 121)
        self.assertEqual(replay["extended_G_transform_sha256"],
                         "e6aaf1fe1dd91032447fa63ed316b857bcf89580a2b789d462e0d9ce6e9cb5db")
        self.assertEqual(replay["star_rows_sha256"],
                         "89c16bbc523b011eb9da5aa9043d5fb81a469a11d8a8066d27fe9d101b2c0545")
        transform_checks = star_checks = 0
        for n in range(16):
            component_values = (0,) if n == 0 else range(1, n + 1)
            for k in component_values:
                self.assertEqual(self.m.ell_component_transform_polynomial(n, k),
                                 self.m.ell_component_polynomial(n, k), (n, k))
                transform_checks += 1
        for n in range(10):
            component_values = (0,) if n == 0 else range(1, n + 1)
            for k in component_values:
                self.assertEqual(self.m.star_source_polynomial(n, k),
                                 self.m.enumerated_star_polynomial(n, k))
                actual = self.m.star_actual_polynomial(n, k)
                self.assertEqual(actual, self.m.enumerated_star_polynomial(n, k, True))
                self.assertTrue(all(exponent >= 0 for exponent, coefficient in actual))
                star_checks += 1
        for n in range(1, 10):
            m = n - 1
            primitive = self.m.shift_laurent(self.m.add_laurent(*[
                self.m.shift_laurent(self.m.ell_component_polynomial(m, s), -s)
                for s in range(m + 1)]), 3 * m)
            self.assertEqual(primitive, self.m.star_actual_polynomial(n, 1))
        self.assertEqual((transform_checks, star_checks), (121, 46))

    def test_07_pointwise_obstruction_and_minimal_transpose_counterexample(self):
        pointwise = self.saved["pointwise_star_actual_obstruction"]
        left, right = pointwise["words"]
        self.assertEqual((left, right), ("10110100", "11100010"))
        self.assertEqual(pointwise["shared_h_c_ell"], [4, 2, 4])
        self.assertEqual(pointwise["N2_values"], [2, 1])
        self.assertEqual(pointwise["source_values"], [10, 10])
        self.assertEqual(pointwise["actual_values"], [6, 7])
        self.assertFalse(pointwise["pointwise_h_c_ell_determines_star_actual"])
        self.assertTrue(pointwise["aggregate_star_actual_polynomial_determined_by_full_G_triangle"])
        transpose = self.saved["transpose_symmetry_obstruction"]
        self.assertEqual(transpose["minimal_failure_semilength"], 3)
        self.assertEqual(transpose["left_polynomial"], [[1, 1], [2, 1]])
        self.assertEqual(transpose["right_polynomial"], [[2, 1]])
        self.assertEqual(self.m.ell_n2_polynomial(3, 2, 1), ((1, 1), (2, 1)))
        self.assertEqual(self.m.ell_n2_polynomial(3, 1, 2), ((2, 1),))
        self.assertEqual({A for A in self.m.dyck_words(3)
                          if (self.m.components(A), self.m.height_counts(A)[2]) == (2, 1)},
                         {"101100", "110010"})
        self.assertEqual({A for A in self.m.dyck_words(3)
                          if (self.m.components(A), self.m.height_counts(A)[2]) == (1, 2)},
                         {"110100"})
        self.assertFalse(transpose["c_N2_transpose_symmetry"])

    def test_08_documentation_and_four_end_canonical_outputs(self):
        text = DOCUMENT_PATH.read_text()
        for fragment in ("265. Oblomkov 深度二本原内部 q-二项式与星号实际核",
                         "引理265.1", "定理265.2", "定理265.3", "推论265.4", "命题265.5",
                         "H_{n,k,s}", "q^{(k+2)(n-k)}", "10110100", "11100010",
                         "H_{3,2,1}=q+q^2", "不自动开始第260轮"):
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
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_primitive_interior_q_binomial"])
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
            changed["round"] = 260
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-two-primitive-interior-q-binomial*.json"))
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
            "src/typeb/transport/oblomkov_depth_two_rotation_cut_recursion.py":
                "62eafc68838d4e83cd3c5d81579f2179828205edcda288d607c9bccd06138338",
            "测试/只读Oblomkov深度二旋转切口递归验证.py":
                "614bbc11c0a558298dd8ee6e1448cc5901e710251b89ba407e620a5a969856a2",
            "测试/test_oblomkov_depth_two_rotation_cut_recursion.py":
                "071542c4ce518eabfabf6262e3716bce6ee77a87d59cfdc524255b41bd463524",
            "见证/运输/oblomkov-depth-two-rotation-cut-recursion.json":
                "0569371128a63998bb441ce88e51ee4321ff875c8c8e0bae4e082b9dce3d094d",
        })
        self.assertEqual(len(expected), 80)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)
        for name, digest in {
            "文档/定理/Oblomkov深度二交叉平移塔与Catalan尾.md":
                "6140fae3f3cc185d23a1c2d91abb2a9bfb6c4b63a0664cfb5b542c3651c7f49f",
            "思维过程/第257轮-2026-12-14.md":
                "0ebfabb35b7569dd09f396abb124e7490b7c1dfa0bd0da4375e33135e207579a",
            "文档/定理/Oblomkov深度二旋转切口递归与高度剖面.md":
                "43807ec6acd20a73902917730c92eabbf863c603b77a0477a19b43fe64b92a07",
            "思维过程/第258轮-2026-12-14.md":
                "c3dabf7733b53aecc63ba5c8438a886c818f7d9187f7c110cdb7a9c8312255fc",
        }.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
