from __future__ import annotations

import ast
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import oblomkov_depth_two_suffix_interior_weighted_tower as tower

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_suffix_interior_weighted_tower.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二后缀内部加权塔验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-suffix-interior-weighted-tower.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度二后缀内部加权塔与核闭式.md"
EXPECTED_WITNESS_SHA256 = "5e538a5fc8a84c9ac8e44bdb4d9fa117f1507ce78553e001ca9021ffb95d7802"
EXPECTED_MAIN_SHA256 = "3f39a168bd6933a3af14d130d75692b48afd169e9d1505f1ba3f5105aba3a188"
EXPECTED_INDEPENDENT_SHA256 = "a97f678c66ae26ece6f8102fbe0382e197dce10897bdf60858c7157cc524b3c5"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class SuffixInteriorWeightedTowerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = tower
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_summary_and_independence(self):
        self.assertEqual(len(self.raw), 68691)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (260, 266))
        summary = self.saved["summary"]
        for key in ("fixed_suffix_ordered_crossing_height_linear_law_proved",
                    "primitive_interior_height_linear_shift_law_proved",
                    "weighted_ell_component_q_binomial_shift_recurrence_proved",
                    "arbitrary_fixed_suffix_source_aggregate_closed_form_proved",
                    "arbitrary_fixed_suffix_actual_aggregate_closed_form_proved",
                    "finite_nontrivial_weight_layers_and_explicit_constant_tail_proved",
                    "empty_suffix_specialization_recovered",
                    "star_source_and_actual_specializations_recovered"):
            self.assertTrue(summary[key])
        for key in ("fixed_suffix_source_actual_polynomials_equal",
                    "fixed_suffix_joint_source_actual_cancellation_proved",
                    "variable_suffix_full_source_actual_kernel_closed",
                    "base_height_profile_cut_transform_recursively_closed",
                    "full_ell_and_ordered_crossing_Catalan_recursion_proved",
                    "full_source_actual_kernel_Catalan_recursion_proved",
                    "cross_defect_Catalan_telescope_closed", "arbitrary_component_defect_vanishing_proved",
                    "defect_seven_arbitrary_order_identity_or_closed_form_proved",
                    "short_Gaussian_formula_proved", "original_problem_solved",
                    "third_party_pdf_or_full_text_saved", "package_created", "branch01_touched",
                    "main_merged", "uploaded", "next_round_started"):
            self.assertFalse(summary[key])
        self.assertEqual(summary["nonempty_suffix_word_pairs"], 62253)
        self.assertEqual(summary["weighted_distribution_checks"], 1656)
        self.assertEqual(summary["fixed_suffix_directional_distribution_checks"], 828)
        self.assertEqual(summary["constant_tail_checks"], 484)
        self.assertEqual(summary["star_extended_direction_checks"], 242)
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

    def test_02_suffix_weights_shift_and_finite_constant_tails(self):
        replay = self.saved["suffix_weight_replay"]
        self.assertEqual(replay["suffix_count"], 9)
        self.assertTrue(replay["lambda_constant_after_at_most_max_coordinate_shifts"])
        self.assertTrue(replay["mu_constant_after_at_most_max_coordinate_plus_one_shifts"])
        expected = {
            "": ((((), 0)), (((), 0))),
            "10": (((0,), 1), ((0, 0), 1)),
            "1010": (((0,), 2), ((0, 0), 2)),
            "1100": (((0, 1), 2), ((1, 0, 1), 2)),
        }
        for Z, weights in expected.items():
            self.assertEqual(self.m.suffix_weights(Z), weights)
        left, right = self.m.suffix_weights("10")
        self.assertEqual(self.m.shift_weight(left), ((), 1))
        self.assertEqual(self.m.shift_weight(right), ((0,), 1))
        for Z in self.m.fixed_suffixes():
            left, right = self.m.suffix_weights(Z)
            maximum = max(self.m.height_counts(Z), default=0)
            self.assertEqual(self.m.shifted_weight(left, maximum), ((), len(Z) // 2))
            self.assertEqual(self.m.shifted_weight(right, maximum + 1), ((), len(Z) // 2))
            for t in range(1, maximum + 4):
                counts = self.m.height_counts(Z)
                h = len(Z) // 2
                self.assertEqual(self.m.weight_value(left, t), h - counts[t] - counts[t + 1])
                self.assertEqual(self.m.weight_value(right, t), h - counts[t] - counts[t - 1])

    def test_03_arbitrary_suffix_crossings_and_interior_word_identities(self):
        replay = self.saved["fixed_suffix_word_replay"]
        self.assertEqual(replay["nonempty_suffix_word_pairs"], 62253)
        self.assertEqual(replay["ordered_crossing_identity_checks"], 124506)
        self.assertEqual(replay["primitive_height_linear_identity_checks"], 124506)
        self.assertEqual(replay["interior_source_actual_value_checks"], 124506)
        pairs = 0
        for Z in self.m.fixed_suffixes():
            left, right = self.m.suffix_weights(Z)
            for n in range(1, 10):
                for A in self.m.dyck_words(n):
                    self.assertEqual(self.m.height_linear_functional(A, left),
                                     self.m.cross_words(Z, A), (Z, A, "left"))
                    self.assertEqual(self.m.height_linear_functional(A, right),
                                     self.m.cross_words(A, Z), (Z, A, "right"))
                    ell_value, source, actual = self.m.suffix_interior_kernel_values(Z, A)
                    direct_source, direct_actual = self.m.kernel_values(Z, A)
                    self.assertEqual(ell_value, self.m.ell(A))
                    self.assertEqual((source, actual), (direct_source, direct_actual))
                    pairs += 1
        self.assertEqual(pairs, 62253)

    def test_04_composition_factor_and_weighted_G_direct_enumeration(self):
        for k in range(1, 6):
            for s in range(6):
                direct = {}
                for composition in itertools.product(range(s + 1), repeat=k):
                    if sum(composition) != s:
                        continue
                    exponent = -sum((k - i) * value
                                    for i, value in enumerate(composition, 1))
                    direct[exponent] = direct.get(exponent, 0) + 1
                self.assertEqual(self.m.interior_composition_polynomial(k, s),
                                 tuple(sorted(direct.items())))
        replay = self.saved["weighted_G_replay"]
        self.assertEqual(replay["weighted_distribution_checks"], 1656)
        self.assertEqual(replay["weighted_word_checks"], 249048)
        self.assertEqual(replay["weighted_distribution_rows"], 19154)
        self.assertEqual(replay["variant_count"], 36)
        checks = words = 0
        for Z in self.m.fixed_suffixes():
            left, right = self.m.suffix_weights(Z)
            variants = (left, right, self.m.shift_weight(left), self.m.shift_weight(right))
            for name, weight in zip(self.m.WEIGHT_VARIANTS, variants):
                for n in range(10):
                    direct = self.m.enumerated_weighted_distributions(n, weight)
                    for k in self.m.component_values(n):
                        predicted = self.m.weighted_ell_component_polynomial(n, k, weight)
                        enumerated = direct.get(k, ())
                        self.assertEqual(predicted, enumerated, (Z, name, n, k))
                        checks += 1
                        words += sum(coefficient for exponent, coefficient in enumerated)
        self.assertEqual((checks, words), (1656, 249048))

    def test_05_fixed_suffix_source_actual_formulas_direct_enumeration(self):
        replay = self.saved["fixed_suffix_distribution_replay"]
        self.assertEqual(replay["distribution_cells"], 414)
        self.assertEqual(replay["directional_distribution_checks"], 828)
        self.assertEqual(replay["source_word_checks"], 62262)
        self.assertEqual(replay["actual_word_checks"], 62262)
        self.assertEqual(replay["nonempty_word_checks_per_direction"], 62253)
        self.assertEqual(replay["distribution_rows"], 10174)
        cells = directional = 0
        for Z in self.m.fixed_suffixes():
            for n in range(10):
                direct = self.m.enumerated_suffix_distributions(Z, n)
                for k in self.m.component_values(n):
                    source = self.m.suffix_source_polynomial(Z, n, k)
                    actual = self.m.suffix_actual_polynomial(Z, n, k)
                    self.assertEqual(source, direct["source"].get(k, ()), (Z, n, k, "S"))
                    self.assertEqual(actual, direct["actual"].get(k, ()), (Z, n, k, "A"))
                    self.assertTrue(all(exponent >= 0 for exponent, coefficient in source + actual))
                    cells += 1
                    directional += 2
        self.assertEqual((cells, directional), (414, 828))


    def test_06_constant_tails_epsilon_empty_and_star_to_order_fifteen(self):
        replay = self.saved["constant_tail_and_specialization_replay"]
        self.assertEqual(replay["component_cells"], 121)
        self.assertEqual(replay["constant_tail_checks"], 484)
        self.assertEqual(replay["epsilon_checks"], 121)
        self.assertEqual(replay["empty_suffix_direction_checks"], 242)
        self.assertEqual(replay["star_direction_checks"], 242)
        epsilon = self.m.finite_weight((0,), 1)
        counts = [0, 0, 0, 0]
        for n in range(16):
            for k in self.m.component_values(n):
                base = self.m.ell_component_polynomial(n, k)
                for tail in range(4):
                    self.assertEqual(
                        self.m.weighted_ell_component_polynomial(n, k, ((), tail)),
                        self.m.shift_laurent(base, tail * n), (n, k, tail))
                    counts[0] += 1
                self.assertEqual(self.m.weighted_ell_component_polynomial(n, k, epsilon),
                                 self.m.shift_laurent(base, n - k))
                counts[1] += 1
                self.assertEqual(self.m.suffix_source_polynomial("", n, k),
                                 self.m.shift_laurent(base, n))
                self.assertEqual(self.m.suffix_actual_polynomial("", n, k),
                                 self.m.shift_laurent(base, n - k))
                counts[2] += 2
                self.assertEqual(self.m.suffix_source_polynomial("10", n, k),
                                 self.m.star_source_polynomial(n, k))
                self.assertEqual(self.m.suffix_actual_polynomial("10", n, k),
                                 self.m.star_actual_polynomial(n, k))
                counts[3] += 2
        self.assertEqual(counts, [484, 121, 242, 242])

    def test_07_source_actual_inequality_is_not_erased_by_closed_forms(self):
        obstruction = self.saved["fixed_suffix_inequality_obstruction"]
        self.assertFalse(obstruction["fixed_suffix_source_actual_polynomials_equal"])
        self.assertFalse(obstruction["separate_closed_forms_imply_equality"])
        self.assertEqual(self.m.suffix_source_polynomial("10", 1, 1), ((1, 1),))
        self.assertEqual(self.m.suffix_actual_polynomial("10", 1, 1), ((0, 1),))
        self.assertEqual(self.m.suffix_source_polynomial("10", 3, 1), ((7, 1), (8, 1)))
        self.assertEqual(self.m.suffix_actual_polynomial("10", 3, 1), ((4, 1), (6, 1)))
        self.assertEqual(obstruction["star_height_three_source_layer"],
                         [[3, 1], [5, 1], [6, 1], [7, 1], [8, 1]])
        self.assertEqual(obstruction["star_height_three_actual_layer"],
                         [[0, 1], [2, 1], [3, 1], [4, 1], [6, 1]])
        self.assertNotEqual(self.m.suffix_source_polynomial("10", 3, 1),
                            self.m.suffix_actual_polynomial("10", 3, 1))

    def test_08_documentation_and_four_end_canonical_outputs(self):
        text = DOCUMENT_PATH.read_text()
        for fragment in ("266. Oblomkov 深度二后缀内部加权塔与核闭式",
                         "引理266.1", "定理266.2", "定理266.3", "推论266.4", "命题266.5",
                         "G^{\\rho}_{n,k}", "\\lambda_Z", "\\mu_Z", "q^{Ln}G_{n,k}",
                         "62253", "1656", "828", "不自动开始第261轮"):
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
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_suffix_interior_weighted_tower"])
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
            changed["round"] = 261
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-two-suffix-interior-weighted-tower*.json"))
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
        previous = literal_dictionaries(ROOT / "测试/test_oblomkov_depth_two_primitive_interior_q_binomial.py")
        core_update = next(item for item in previous if len(item) == 12 and
                           "src/typeb/transport/oblomkov_depth_two_rotation_cut_recursion.py" in item)
        expected = {**base, **update12, **update16, **core_update}
        expected.update({
            "src/typeb/transport/oblomkov_depth_two_primitive_interior_q_binomial.py":
                "fdfdc7689ae67ffea750976406efe6eb1b59b715d8c8c7d37f56eb3030ed5c5c",
            "测试/只读Oblomkov深度二本原内部q二项式验证.py":
                "17790de4874870c8b6fdd9bb3b0f65cfbe3e84eb033d6968c9104982642f0622",
            "测试/test_oblomkov_depth_two_primitive_interior_q_binomial.py":
                "13d8fbcf4b410c78ec111ff8ca580fd7933acb55f0ebc05aeb7d3a7742c68de9",
            "见证/运输/oblomkov-depth-two-primitive-interior-q-binomial.json":
                "da33f597f0b0f2aabdbfeb8a09f6ebcb9696847ff8860772f3db37b66cdda030",
        })
        self.assertEqual(len(expected), 84)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)
        documents = {
            "文档/定理/Oblomkov深度二交叉平移塔与Catalan尾.md":
                "6140fae3f3cc185d23a1c2d91abb2a9bfb6c4b63a0664cfb5b542c3651c7f49f",
            "思维过程/第257轮-2026-12-14.md":
                "0ebfabb35b7569dd09f396abb124e7490b7c1dfa0bd0da4375e33135e207579a",
            "文档/定理/Oblomkov深度二旋转切口递归与高度剖面.md":
                "43807ec6acd20a73902917730c92eabbf863c603b77a0477a19b43fe64b92a07",
            "思维过程/第258轮-2026-12-14.md":
                "c3dabf7733b53aecc63ba5c8438a886c818f7d9187f7c110cdb7a9c8312255fc",
            "文档/定理/Oblomkov深度二本原内部q二项式与星号实际核.md":
                "38fd1bffc5c66e514b8b6f3ce2344c9dc7695cc4566db504bd77fcef286bcb04",
            "思维过程/第259轮-2026-12-14.md":
                "547e2b1c88202ec18495ccec1dafeace1cf698fa7460ac3f0be3e022d264c89e",
        }
        for name, digest in documents.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
