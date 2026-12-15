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

from typeb.transport import oblomkov_depth_two_cyclic_block_q_binomial_telescope as telescope

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_cyclic_block_q_binomial_telescope.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二块循环q二项式望远镜验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-cyclic-block-q-binomial-telescope.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度二块循环与q二项式望远镜.md"
EXPECTED_WITNESS_SHA256 = "b7ebed52f73e6807f22936f42aacad52a5da1fe0cc298acbc8d42b3b13e10c87"
EXPECTED_MAIN_SHA256 = "9a4dd6d1c3eb9fa4dcf0e67f57f626b72c6dc448a60d48d7172ada09842bf4ae"
EXPECTED_INDEPENDENT_SHA256 = "1fcd95ce904aacc1594e6c7352d1f6e2c31e14d11bed42e9a532ea5b85164a5b"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class CyclicBlockQBinomialTelescopeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = telescope
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_form_summary_and_independence(self):
        self.assertEqual(len(self.raw), 445316)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (261, 267))
        summary = self.saved["summary"]
        for key in ("cyclic_block_source_actual_identities_proved",
                    "weak_composition_reconstruction_bijection_proved",
                    "q_binomial_convolution_telescope_proved",
                    "fixed_MV_layer_source_actual_aggregate_equality_proved",
                    "arbitrary_fixed_numeric_mark_zero_defect_proved",
                    "arbitrary_fixed_middle_word_zero_defect_proved",
                    "arbitrary_component_defect_vanishing_proved",
                    "actual_aggregate_a_shift_all_orders_proved",
                    "global_depth_two_zero_defect_proved",
                    "common_target_value_Pm_equals_Qm1_plus_Qm2_proved",
                    "candidate234A_depth_one_proved", "candidate234B_depth_one_proved"):
            self.assertTrue(summary[key])
        for key in ("pointwise_residual_vanishing", "fixed_D_zero_defect",
                    "fixed_suffix_source_actual_polynomials_equal",
                    "short_Gaussian_formula_proved", "candidate234_general_depth_proved",
                    "arbitrary_k_kernel_formula_proved", "target_four_branch_recursion_proved",
                    "general_marginal_proved", "natural_area_partner_found",
                    "original_problem_solved", "third_party_pdf_or_full_text_saved",
                    "package_created", "branch01_touched", "main_merged", "uploaded",
                    "next_round_started"):
            self.assertFalse(summary[key])
        self.assertEqual(summary["nested_records"], 18277)
        self.assertEqual(summary["fixed_numeric_cells"], 120)
        self.assertEqual(summary["fixed_middle_cells"], 1398)
        self.assertEqual(summary["fixed_MV_layers"], 6908)
        self.assertEqual(summary["reconstructed_side_records"], 36554)
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("Filter and sort every balanced binary word", independent)
        self.assertIn("Directly enumerate G_(n,c)", independent)
        tree = ast.parse(independent)
        imported = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.extend(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                imported.append(node.module or "")
        self.assertFalse(any(name.startswith(("typeb", "src")) for name in imported))
        ast.parse(MODULE_PATH.read_text())

    def test_02_convolution_direct_compositions_and_shifted_gaussian(self):
        replay = self.saved["convolution_replay"]
        self.assertEqual(replay["convolution_cells"], 35)
        self.assertEqual(replay["direct_weak_composition_cells"], 140)
        for a in range(1, 6):
            for L in range(1, 8):
                left, right = collections.Counter(), collections.Counter()
                for p in range(1, L + 1):
                    for exponent, coefficient in self.m.interior_composition_polynomial(a, L - p):
                        left[exponent - a * p] += coefficient
                for u in range(L):
                    for exponent, coefficient in self.m.interior_composition_polynomial(a, u):
                        right[exponent - u - a] += coefficient
                closed = collections.Counter({
                    -a - exponent: coefficient
                    for exponent, coefficient in self.m.gaussian_polynomial(L + a - 1, a)
                })
                self.assertEqual(left, right)
                self.assertEqual(left, closed)
                for s in range(L):
                    self.assertEqual(self.m.interior_composition_polynomial(a, s),
                                     self.m.direct_composition_polynomial(a, s))

    def test_03_raw_nested_images_and_cyclic_block_identities(self):
        count = 0
        for m in range(2, 8):
            for D in self.m.dyck_words(m):
                for j in range(2, self.m.components(D) + 1):
                    for a in range(1, j):
                        row = self.m.cyclic_block_certificate(D, j, a)
                        image = self.m.raw_nested_image(D, j, a)
                        self.assertEqual(image, self.m.nested_cycle(D, j, a))
                        self.assertEqual(self.m.depth(image), 2)
                        self.assertEqual(row["source_q"], self.m.ell(D))
                        self.assertEqual(row["actual_q"] - row["source_q"], row["residual"])
                        composition = tuple(row["composition"])
                        self.assertEqual(self.m.reconstruct_word(
                            row["M"], row["Z"], row["U"], composition), D)
                        count += 1
        self.assertEqual(count, 1377)

    def test_04_all_fixed_numeric_closed_form_rows(self):
        rows = self.saved["fixed_numeric_rows"]
        self.assertEqual(len(rows), 120)
        for row in rows:
            m, j, a = row["m"], row["j"], row["a"]
            closed = self.m.closed_core_polynomial(m, j, a)
            self.assertEqual(self.m.sparse(closed), row["closed_q"])
            self.assertEqual(row["source_q"], row["actual_q"])
            self.assertEqual(row["source_q"], row["closed_q"])
            self.assertEqual(self.m.sparse(self.m.restore_x(closed, m, j, a)), row["target_x"])
            self.assertEqual(row["target_x"], row["actual_x"])
            self.assertEqual(row["component_defect"], m - j)

    def test_05_fixed_middle_fixed_MV_and_global_corollaries(self):
        totals = self.saved["raw_nested_replay"]["totals"]
        self.assertEqual(totals["fixed_middle_cells"], 1398)
        self.assertEqual(totals["fixed_MV_layers"], 6908)
        self.assertEqual(totals["reconstructed_side_records"], 36554)
        self.assertEqual(totals["per_dyck_nonzero_defect_groups"], 4037)
        self.assertEqual(totals["per_outer_mark_nonzero_defect_groups"], 8308)
        for order in self.saved["raw_nested_replay"]["rows"]:
            self.assertEqual(order["fixed_numeric_nonzero_defects"], 0)
            self.assertEqual(order["fixed_middle_nonzero_defects"], 0)
            self.assertEqual(order["fixed_MV_nonzero_defects"], 0)
            self.assertEqual(order["P_minus_Q1_Q2"], [])
            self.assertEqual(order["candidate234A_d1_minus_target"], [])
            self.assertEqual(order["candidate234B_d1_minus_target"], [])
            self.assertEqual(order["reconstructed_side_records"], 2 * order["nested_records"])

    def test_06_actual_a_shift_and_old_slice_specializations(self):
        rows = self.saved["fixed_numeric_rows"]
        by_key = {(row["m"], row["j"], row["a"]): row for row in rows}
        shifts = 0
        for (m, j, a), row in by_key.items():
            if (m, j, a + 1) in by_key:
                following = by_key[(m, j, a + 1)]["actual_x"]
                self.assertEqual(following, [[exponent + 1, coefficient]
                                               for exponent, coefficient in row["actual_x"]])
                shifts += 1
        self.assertEqual(shifts, 84)
        special = self.m.extreme_and_old_slice_replay()
        self.assertEqual(special["symbolic_specialization_cells"],
                         {"defect0": 66, "defect1": 55, "defect2": 45, "defect3": 36})
        self.assertTrue(any(row["component_defect"] == 7 for row in rows))

    def test_07_obstructions_remain_explicit(self):
        obstruction = self.saved["obstructions"]
        self.assertEqual(obstruction["fixed_D"], "101010")
        self.assertEqual(obstruction["fixed_D_signed_defect_x"], [[5, -1], [6, 1]])
        self.assertFalse(obstruction["fixed_D_zero_defect"])
        self.assertFalse(obstruction["fixed_suffix_source_actual_polynomials_equal"])
        self.assertFalse(obstruction["pointwise_residual_vanishing"])
        self.assertEqual(obstruction["fixed_suffix_star_height_one_source_q"], [[1, 1]])
        self.assertEqual(obstruction["fixed_suffix_star_height_one_actual_q"], [[0, 1]])
        self.assertTrue(obstruction["a_zero_is_only_an_algebraic_extension"])

    def test_08_documentation_and_four_end_canonical_outputs(self):
        text = DOCUMENT_PATH.read_text()
        for fragment in ("267. Oblomkov 深度二块循环与 q-二项式望远镜",
                         "引理267.1", "引理267.2", "定理267.3", "定理267.4",
                         "定理267.5", "推论267.6", "命题267.7",
                         "P_m=Q_{m,1}+Q_{m,2}", "候选234.A", "候选234.B",
                         "18277", "1398", "6908", "不自动开始第262轮"):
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
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_cyclic_block_q_binomial_telescope"])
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
            changed["round"] = 262
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-two-cyclic-block-q-binomial-telescope*.json"))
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

        old = ROOT / "测试/test_oblomkov_depth_two_suffix_interior_weighted_tower.py"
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
        expected.update(next(item for item in literal_dictionaries(old)
                             if len(item) == 4 and
                             "src/typeb/transport/oblomkov_depth_two_primitive_interior_q_binomial.py" in item))
        expected.update({
            "src/typeb/transport/oblomkov_depth_two_suffix_interior_weighted_tower.py":
                "3f39a168bd6933a3af14d130d75692b48afd169e9d1505f1ba3f5105aba3a188",
            "测试/只读Oblomkov深度二后缀内部加权塔验证.py":
                "a97f678c66ae26ece6f8102fbe0382e197dce10897bdf60858c7157cc524b3c5",
            "测试/test_oblomkov_depth_two_suffix_interior_weighted_tower.py":
                "ca3a6a2c88124d035754e3e52bf7a18546bcefb84f01ff92c9303724a01c11e9",
            "见证/运输/oblomkov-depth-two-suffix-interior-weighted-tower.json":
                "5e538a5fc8a84c9ac8e44bdb4d9fa117f1507ce78553e001ca9021ffb95d7802",
        })
        self.assertEqual(len(expected), 88)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
