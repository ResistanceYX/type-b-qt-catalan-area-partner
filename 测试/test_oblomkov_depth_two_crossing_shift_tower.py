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

from typeb.transport import oblomkov_depth_two_crossing_shift_tower as tower

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_crossing_shift_tower.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二交叉平移塔验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-crossing-shift-tower.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度二交叉平移塔与Catalan尾.md"
EXPECTED_WITNESS_SHA256 = "f4f4d8a139bb78c502a757613d670997181d9fe527266f7bdc6189f5643bce14"
EXPECTED_MAIN_SHA256 = "4ad9b968954b485a7f35c761a6ffa24e20e265ea3b661a6ada67c7444df469e4"
EXPECTED_INDEPENDENT_SHA256 = "6a47feca5259d90cb6df66a71b4afc885219888e72ed856676a3c5c3ad18dd4a"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def counter(rows) -> collections.Counter:
    answer = collections.Counter()
    for e, x, y, coefficient in rows:
        answer[(e, x, y)] += coefficient
    return answer


def canonical(counter) -> tuple:
    return tuple((e, x, y, coefficient)
                 for (e, x, y), coefficient in sorted(counter.items())
                 if coefficient)


def product(left, right) -> collections.Counter:
    answer = collections.Counter()
    for key1, value1 in counter(left).items():
        for key2, value2 in counter(right).items():
            answer[tuple(key1[i] + key2[i] for i in range(3))] += value1 * value2
    return answer


class DepthTwoCrossingShiftTowerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = tower
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_and_exact_summary(self):
        self.assertEqual(len(self.raw), 64671)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (257, 263))
        summary = self.saved["summary"]
        for key in ("ordered_crossings_are_height_linear_for_arbitrary_Z_W_proved",
                    "joint_h_e_ordered_crossing_Catalan_shift_tower_proved",
                    "finite_explicit_Catalan_tail_for_every_fixed_Z_proved",
                    "rotated_first_return_ell_law_proved"):
            self.assertTrue(summary[key])
        for key in ("ell_is_height_linear", "full_ell_and_ordered_crossing_tower_closed",
                    "full_source_actual_kernel_Catalan_recursion_proved",
                    "cross_defect_Catalan_telescope_closed",
                    "arbitrary_component_defect_vanishing_proved",
                    "defect_seven_arbitrary_order_identity_or_closed_form_proved",
                    "short_Gaussian_formula_proved", "original_problem_solved",
                    "third_party_pdf_or_full_text_saved", "package_created",
                    "branch01_touched", "main_merged", "uploaded", "next_round_started"):
            self.assertFalse(summary[key])
        self.assertEqual(summary["tower_distribution_checks"], 350)
        self.assertEqual(summary["tower_word_checks"], 9850)
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("Filter and sort every balanced binary word", independent)
        ast.parse(MODULE_PATH.read_text())
        ast.parse(independent)

    def test_02_height_functionals_and_ordered_crossings(self):
        rho = lambda t: t * t - 2 * t + 4
        rho_shift = lambda t: rho(t + 1)
        for n in range(1, 7):
            for A in self.m.dyck_words(n):
                F = self.m.dyck_components(A)[0]
                W = F[1:-1]
                self.assertEqual(self.m.height_functional(F, rho),
                                 rho(1) + self.m.height_functional(W, rho_shift), (A, F))
                for hZ in range(3):
                    for Z in self.m.dyck_words(hZ):
                        e, x, y = self.m.schedule_values(Z, A)
                        self.assertEqual(e, self.m.total_excess(A))
                        self.assertEqual(x, self.m.cross_words(Z, A))
                        self.assertEqual(y, self.m.cross_words(A, Z))
                        hZ_value = len(Z) // 2
                        counts = self.m.height_counts(Z)
                        self.assertEqual(x, self.m.height_functional(
                            A, lambda t: hZ_value - counts[t] - counts[t + 1]))
                        self.assertEqual(y, self.m.height_functional(
                            A, lambda t: hZ_value - counts[t] - counts[t - 1]))
                        self.assertEqual(e, self.m.height_functional(
                            A, lambda t: 1 - int(t == 1)))

    def test_03_shift_tower_and_explicit_Catalan_tail(self):
        replay = self.saved["crossing_shift_tower_replay"]
        self.assertEqual(replay["suffixes"], 9)
        self.assertEqual(replay["distribution_checks"], 350)
        self.assertEqual(replay["tail_distribution_checks"], 189)
        self.assertEqual(replay["distribution_rows"], 1070)
        self.assertEqual(replay["word_checks"], 9850)
        distributions = words = 0
        for row in replay["rows"]:
            Z, K = row["Z"], row["tail_level"]
            self.assertEqual(K, max(self.m.b_values(Z), default=0) + 1)
            distributions += row["distribution_checks"]
            words += row["word_checks"]
            for k in range(row["shift_levels"]):
                for n in range(7):
                    predicted = self.m.tower_polynomial(Z, k, n)
                    direct = self.m.enumerated_polynomial(Z, k, n)
                    self.assertEqual(predicted, direct, (Z, k, n))
                    self.assertEqual(sum(item[3] for item in direct), self.m.catalan(n))
                    if k >= K:
                        hZ = len(Z) // 2
                        self.assertEqual(predicted,
                                         ((n, hZ * n, hZ * n, self.m.catalan(n)),))
            for base in row["base_polynomials"]:
                n = base["semilength"]
                self.assertEqual(base["polynomial"],
                                 self.m.sparse_polynomial(self.m.tower_polynomial(Z, 0, n)))
        self.assertEqual((distributions, words), (350, 9850))

    def test_04_star_closed_form_by_independent_formal_series(self):
        # C uses the explicit Catalan tail; T1 and T0 are expanded directly from
        # T1=1+z*v*x*C*T1 and T0=1+z*T1*T0, without calling tower_polynomial.
        C = [((n, n, n, self.m.catalan(n)),) for n in range(8)]
        T1 = [((0, 0, 0, 1),)]
        for n in range(1, 8):
            value = collections.Counter()
            for r in range(n):
                for key, coefficient in product(C[r], T1[n - 1 - r]).items():
                    value[(key[0] + 1, key[1] + 1, key[2])] += coefficient
            T1.append(canonical(value))
        T0 = [((0, 0, 0, 1),)]
        for n in range(1, 8):
            value = collections.Counter()
            for r in range(n):
                value.update(product(T1[r], T0[n - 1 - r]))
            T0.append(canonical(value))
        star_row = next(row for row in self.saved["crossing_shift_tower_replay"]["rows"]
                        if row["Z"] == "10")
        self.assertEqual(star_row["tail_level"], 2)
        for base in star_row["base_polynomials"]:
            n = base["semilength"]
            self.assertEqual(tuple(tuple(item) for item in base["polynomial"]), T0[n])
        example = self.saved["star_closed_form_example"]
        self.assertEqual(example["order_two_polynomial"], [[0, 0, 0, 1], [1, 1, 0, 1]])
        self.assertEqual(example["order_three_polynomial"],
                         [[0, 0, 0, 1], [1, 1, 0, 2], [2, 2, 0, 1], [2, 2, 1, 1]])
        self.assertEqual(example["closed_form"],
                         "Theta_star=1/(1-z/(1-z*v*x*C(z*v*x*y)))")

    def test_05_rotated_ell_law_and_coordinate_multiset_obstruction(self):
        replay = self.saved["rotated_first_return_ell_replay"]
        self.assertEqual(replay["checks"], 2055)
        self.assertEqual(replay["rows_sha256"],
                         "d2c7f1328aaecbade9eaf90869dfab0e4a62ea5de7d6f75bc1657fe52636f49e")
        for n in range(1, 8):
            for A in self.m.dyck_words(n):
                predicted, W, A0, rotated = self.m.rotated_first_return_value(A)
                self.assertEqual(A, "1" + W + "0" + A0)
                self.assertEqual(rotated, A0 + W)
                self.assertEqual(predicted, self.m.ell(A))
                self.assertEqual(predicted,
                                 self.m.ell(A0 + W) + len(W) // 2 + self.m.total_excess(A0))
        obstruction = self.saved["height_multiset_obstruction"]
        left, right = obstruction["words"]
        self.assertEqual((left, right), ("101100", "110010"))
        self.assertEqual(sorted(self.m.b_values(left)), sorted(self.m.b_values(right)))
        self.assertEqual((self.m.ell(left), self.m.ell(right)), (2, 1))
        self.assertFalse(obstruction["ell_is_a_height_linear_functional"])
        for row in obstruction["joint_height_linear_values_checked"]:
            Z = row["Z"]
            self.assertEqual(self.m.schedule_values(Z, left), self.m.schedule_values(Z, right))
            self.assertEqual(row["joint_e_XZ_XR"], list(self.m.schedule_values(Z, left)))

    def test_06_scope_is_not_promoted_to_full_kernel_or_global_vanishing(self):
        boundary = "\n".join(self.saved["scope_boundary"])
        for text in ("base level k=0", "auxiliary schedule states",
                     "explicit ordinary Catalan tail", "ell is order-sensitive",
                     "cut-marked concatenation state", "No full source/actual kernel recursion",
                     "original problem remain open"):
            self.assertIn(text, boundary)
        self.assertNotIn("full source/actual kernel recursion is proved", boundary)
        self.assertNotIn("cross-defect Catalan telescope is proved", boundary)
        self.assertTrue(self.saved["height_multiset_obstruction"]
                        ["does_not_negate_future_order_sensitive_or_cut_marked_recursion"])
        self.assertTrue(self.saved["star_closed_form_example"]
                        ["closed_form_is_for_h_e_and_ordered_crossings_not_ell"])

    def test_07_documentation_contains_proofs_and_strict_boundaries(self):
        text = DOCUMENT_PATH.read_text()
        for fragment in ("263. Oblomkov 深度二交叉平移塔与 Catalan 尾",
                         "定理263.1", "定理263.2", "定理263.3", "命题263.4",
                         "引理263.5", "H_\\rho(1W0)", "Theta_{Z,k+1}",
                         "C\\!\\left(zv(xy)^{h(Z)}\\right)",
                         "101100", "110010", "标记拼接切口",
                         "不自动开始第258轮"):
            self.assertIn(fragment, text)
        self.assertIn("f4f4d8a139bb78c502a757613d670997181d9fe527266f7bdc6189f5643bce14", text)
        self.assertIn("4ad9b968954b485a7f35c761a6ffa24e20e265ea3b661a6ada67c7444df469e4", text)
        self.assertIn("6a47feca5259d90cb6df66a71b4afc885219888e72ed856676a3c5c3ad18dd4a", text)
        self.assertIn("完整源—实际核已经闭合", text)

    def test_08_four_end_canonical_outputs(self):
        for path, use_module in ((MODULE_PATH, True), (INDEPENDENT_PATH, False)):
            for optimization in (False, True):
                command = [sys.executable, "-W", "error"]
                if optimization:
                    command.append("-O")
                if use_module:
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_crossing_shift_tower"])
                else:
                    command.append(str(path))
                environment = dict(os.environ) if use_module else None
                if use_module:
                    environment["PYTHONPATH"] = str(ROOT / "src")
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, self.raw)

    def test_09_refuse_overwrite_detect_tampering_and_preserve_72_old_files(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 258
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob("oblomkov-depth-two-crossing-shift-tower*.json"))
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
        })
        self.assertEqual(len(expected), 72)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
