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

from typeb.transport import oblomkov_depth_three_inner_pair_cycle_interface as interface
from typeb.transport.oblomkov_depth_one_component_triangle import (
    components, depth, dyck_components, dyck_words, statistics,
)
from typeb.transport.oblomkov_depth_two_rotation_cut_recursion import ell_component_polynomial

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_three_inner_pair_cycle_interface.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度三内层对聚合与循环残差接口验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-three-inner-pair-cycle-interface.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度三内层对聚合与循环残差接口.md"
EXPECTED_WITNESS_SHA256 = "10bc168a60b4d316043a720677075775284a926c1a8a8891011efcd162afbe13"
EXPECTED_MAIN_SHA256 = "9c1f86339717c02524c8c09fcd5e8bb524e4c73326da99816653a0930cb36d83"
EXPECTED_INDEPENDENT_SHA256 = "58e4d3704c4211d83b26fbed0720049e96b9a3dfd23b5343548c5d5d3a55a751"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sparse(values: collections.Counter) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def literal_dictionaries(path: Path) -> list[dict]:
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


def previous_core_hashes() -> dict[str, str]:
    previous = ROOT / "测试/test_oblomkov_depth_two_cyclic_block_q_binomial_telescope.py"
    old = ROOT / "测试/test_oblomkov_depth_two_suffix_interior_weighted_tower.py"
    base = next(item for item in literal_dictionaries(
        ROOT / "测试/test_oblomkov_depth_two_second_next_slice.py") if len(item) == 40)
    update12 = next(item for item in literal_dictionaries(
        ROOT / "测试/test_oblomkov_depth_two_component_defect_four.py") if len(item) == 12)
    update16 = next(item for item in literal_dictionaries(
        ROOT / "测试/test_oblomkov_depth_two_interior_crossing.py") if len(item) == 16)
    older = literal_dictionaries(ROOT / "测试/test_oblomkov_depth_two_primitive_interior_q_binomial.py")
    core_update = next(item for item in older if len(item) == 12 and
                       "src/typeb/transport/oblomkov_depth_two_rotation_cut_recursion.py" in item)
    expected = {**base, **update12, **update16, **core_update}
    expected.update(next(item for item in literal_dictionaries(old)
                         if len(item) == 4 and
                         "src/typeb/transport/oblomkov_depth_two_primitive_interior_q_binomial.py" in item))
    expected.update(next(item for item in literal_dictionaries(previous)
                         if len(item) == 4 and
                         "src/typeb/transport/oblomkov_depth_two_suffix_interior_weighted_tower.py" in item))
    expected.update({
        "src/typeb/transport/oblomkov_depth_two_cyclic_block_q_binomial_telescope.py":
            "9a4dd6d1c3eb9fa4dcf0e67f57f626b72c6dc448a60d48d7172ada09842bf4ae",
        "测试/只读Oblomkov深度二块循环q二项式望远镜验证.py":
            "1fcd95ce904aacc1594e6c7352d1f6e2c31e14d11bed42e9a532ea5b85164a5b",
        "测试/test_oblomkov_depth_two_cyclic_block_q_binomial_telescope.py":
            "705f491e21af107100c38bace8f031bd182cc9170a702913822b72f7348c3f58",
        "见证/运输/oblomkov-depth-two-cyclic-block-q-binomial-telescope.json":
            "b7ebed52f73e6807f22936f42aacad52a5da1fe0cc298acbc8d42b3b13e10c87",
        "src/typeb/transport/oblomkov_depth_two_full_mark_simplex_shear.py":
            "e6851551e2ea1ee7be04fe5aacf0ee59ec46899f2dfa345c09037e8275a73f1f",
        "测试/只读Oblomkov深度二完整标记单纯形剪切验证.py":
            "17446a952781caae422936a2641c63b3fd3afc16f4a8e134c91f992de265f3de",
        "测试/test_oblomkov_depth_two_full_mark_simplex_shear.py":
            "72ac96ddc8bdd06db440565b96233ba73779c0277b75e72b8a55583a201f2547",
        "见证/运输/oblomkov-depth-two-full-mark-simplex-shear.json":
            "410455c09f2f051eac557fd7010b26ec4d1cb08154714faccf270873e3f157c2",
    })
    return expected


class DepthThreeInnerPairCycleInterfaceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = interface
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_summary_and_independence(self):
        self.assertEqual(len(self.raw), 395904)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (263, 269))
        summary = self.saved["summary"]
        for key in ("depth_three_normal_form_all_orders_proved",
                    "inner_pair_source_aggregation_all_orders_proved",
                    "inner_pair_source_G_closed_form_all_orders_proved",
                    "depth_two_actual_shift_replacement_all_orders_proved",
                    "inner_pair_residual_interface_all_orders_proved",
                    "global_residual_decomposition_all_orders_proved",
                    "finite_inner_pair_zero_defects_are_not_proof"):
            self.assertTrue(summary[key])
        for key in ("fixed_inner_pair_transport_all_orders_proved",
                    "depth_three_source_transport_all_orders_proved",
                    "candidate234A_depth_two_proved", "candidate234B_depth_two_proved",
                    "candidate234_general_depth_proved", "arbitrary_k_kernel_formula_proved",
                    "target_four_branch_recursion_proved", "general_marginal_proved",
                    "natural_area_partner_found", "original_problem_solved",
                    "third_party_pdf_or_full_text_saved", "package_created",
                    "branch01_touched", "main_merged", "uploaded", "next_round_started"):
            self.assertFalse(summary[key])
        self.assertEqual(summary["depth_two_records"], 18277)
        self.assertEqual(summary["depth_three_records"], 13378)
        self.assertEqual(summary["inner_pair_cells"], 84)
        self.assertEqual(summary["finite_zero_inner_pair_cells"], 84)
        independent = INDEPENDENT_PATH.read_text()
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertIn("using only the Python standard library", independent)
        imported = []
        for node in ast.walk(ast.parse(independent)):
            if isinstance(node, ast.Import):
                imported.extend(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                imported.append(node.module or "")
        self.assertFalse(any(name.startswith(("typeb", "src")) for name in imported))
        ast.parse(MODULE_PATH.read_text())

    def test_02_explicit_depth_three_normal_form_and_inverse(self):
        checked = 0
        for m in range(1, 8):
            for D in dyck_words(m):
                factors = dyck_components(D)
                for j in range(3, len(factors) + 1):
                    for a in range(2, j):
                        for b in range(1, a):
                            row = self.m.depth_three_normal_form(D, j, a, b)
                            self.assertEqual(row["P"], row["X"] + "1" + row["C"] + "0" + row["Y"])
                            self.assertEqual(row["z2"], row["R"] + "0" + row["S"] + "0" +
                                             row["P"] + "1" + row["A"] + "1" + row["B"])
                            self.assertEqual(row["z3"], row["R"] + "0" + row["S"] + "0" +
                                             row["Y"] + "0" + row["X"] + "1" + row["C"] + "1" +
                                             row["A"] + "1" + row["B"])
                            self.assertEqual(self.m.nested_cycle(D, (j, a, b)), row["z3"])
                            self.assertEqual(self.m.nested_inverse(row["z3"]), (D, (j, a, b)))
                            self.assertEqual(depth(row["z3"]), 3)
                            self.assertEqual(j, a + components(row["S"]) + 1)
                            self.assertEqual(row["residual"], row["U2"] + b - row["U3"])
                            self.assertEqual(row["residual"], b - row["left_crossing"] -
                                             row["right_crossing"] - row["central_penalty"])
                            checked += 1
        self.assertEqual(checked, 834)

    def test_03_inner_pair_source_and_integer_G_closed_form(self):
        cells = 0
        nonempty_cells = 0
        for m in range(10):
            triangle = self.m.inner_pair_source_closed_form
            for C in range(1, m + 1):
                expected = collections.Counter()
                for D in dyck_words(m):
                    if components(D) == C:
                        expected[m * (m - 1) // 2 - statistics(D)["U"]] += 1
                self.assertEqual(self.m.counter(ell_component_polynomial(m, C)), expected, (m, C))
            for a in range(2, m + 1):
                for b in range(1, a):
                    direct = self.m.inner_pair_source_direct(m, a, b)
                    closed = triangle(m, a, b)
                    reindexed = collections.Counter()
                    shift = m * (m - 1) // 2 + 2 * a + 1 + b
                    for C in range(a + 1, m + 1):
                        for ell, coefficient in ell_component_polynomial(m, C):
                            for j in range(a + 1, C + 1):
                                reindexed[shift - ell + j - a - 1] += coefficient
                    self.assertEqual(direct, closed, (m, a, b))
                    self.assertEqual(direct, self.m.counter(reindexed.items()), (m, a, b))
                    cells += 1
                    nonempty_cells += int(bool(direct))
        self.assertEqual(cells, 120)
        self.assertEqual(nonempty_cells, 84)
        for order in self.saved["order_replay"]["rows"]:
            for row in order["inner_pair_rows"]:
                self.assertEqual(row["source_direct_x"], row["source_G_closed_x"])
                self.assertEqual(row["source_direct_x"], row["depth_two_actual_shifted_x"])
                self.assertEqual(row["source_minus_depth_two_shift_x"], [])
                self.assertEqual(row["source_minus_G_closed_x"], [])

    def test_04_exact_local_group_and_global_residual_interfaces(self):
        for m in range(1, 8):
            for D in dyck_words(m):
                for j in range(3, components(D) + 1):
                    for a in range(2, j):
                        z2 = self.m.nested_cycle(D, (j, a))
                        for b in range(1, a):
                            row = self.m.depth_three_normal_form(D, j, a, b)
                            expected = self.m.counter(((row["U2"] + b, 1), (row["U3"], -1)))
                            self.assertEqual(self.m.residual_interface_polynomial(z2, b), expected)
        for order in self.saved["order_replay"]["rows"]:
            self.assertEqual(order["T3_direct_x"], order["T3_Gaussian_x"])
            self.assertEqual(order["global_residual_interface_x"],
                             order["global_source_minus_actual_finite_x"])
            self.assertEqual(order["global_source_minus_actual_finite_x"], [])
            self.assertTrue(order["depth_two_coverage_verified"])
            self.assertTrue(order["depth_three_coverage_verified"])
            self.assertTrue(order["finite_zero_defects_are_not_arbitrary_order_proof"])
            for row in order["inner_pair_rows"]:
                self.assertEqual(row["residual_interface_x"], row["source_minus_actual_x"])
                self.assertEqual(row["source_minus_actual_x"], [])
                self.assertTrue(row["finite_inner_pair_transport_closed"])

    def test_05_smallest_cross_chain_cancellation(self):
        cancellation = self.m.cross_chain_cancellation()
        self.assertEqual(cancellation, self.saved["cross_chain_cancellation"])
        rows = cancellation["outer_j_rows"]
        self.assertEqual([row["j"] for row in rows], [3, 4])
        self.assertEqual(rows[0]["source_x"], [[9, 1], [10, 1], [11, 1], [12, 1]])
        self.assertEqual(rows[0]["actual_x"], [[9, 1], [10, 1], [11, 1], [13, 1]])
        self.assertEqual(rows[1]["source_x"], [[13, 1]])
        self.assertEqual(rows[1]["actual_x"], [[12, 1]])
        self.assertEqual([row["source_minus_actual_x"] for row in rows],
                         [[[12, 1], [13, -1]], [[12, -1], [13, 1]]])
        expected = [[9, 1], [10, 1], [11, 1], [12, 1], [13, 1]]
        self.assertEqual(cancellation["aggregate_source_x"], expected)
        self.assertEqual(cancellation["aggregate_actual_x"], expected)
        self.assertEqual(cancellation["aggregate_source_minus_actual_x"], [])
        partners = cancellation["cross_chain_partners"]
        self.assertEqual([(row["D"], row["j"], row["source_chain_x"],
                           row["interface_source_x"], row["actual_x"], row["residual"])
                          for row in partners],
                         [("11001010", 3, 11, 12, 13, -1),
                          ("10101010", 4, 13, 13, 12, 1)])
        self.assertFalse(cancellation["fixed_inner_pair_zero_defect_proved_by_this_example"])
        self.assertFalse(cancellation["global_depth_three_transport_proved_by_this_example"])

    def test_06_strict_unproved_scope(self):
        scope = self.saved["proof_scope"]
        self.assertIn("for every order by round 261", scope["inner_pair_source"])
        self.assertIn("remains unproved", scope["not_proved"])
        self.assertIn("T_(m,3)-Q_(m,3)", scope["global_defect"])
        totals = self.saved["order_replay"]["totals"]
        self.assertEqual(totals["finite_zero_inner_pair_cells"], totals["inner_pair_cells"])
        self.assertEqual(totals["inner_pair_cells"], 84)
        self.assertFalse(self.saved["summary"]["fixed_inner_pair_transport_all_orders_proved"])
        self.assertFalse(self.saved["summary"]["depth_three_source_transport_all_orders_proved"])
        self.assertFalse(self.saved["summary"]["original_problem_solved"])
        self.assertFalse(self.saved["summary"]["next_round_started"])

    def test_07_documentation_and_four_end_canonical_outputs(self):
        text = DOCUMENT_PATH.read_text()
        for fragment in ("269. Oblomkov 深度三内层对聚合与循环残差接口",
                         "定理269.1", "定理269.2", "定理269.3", "推论269.4",
                         "定理269.5", "命题269.6", "R0S0Y0X1C1A1B",
                         "没有证明固定内层对残差接口在任意阶为零", "不自动开始第264轮"):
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
                    command.extend(["-m", "typeb.transport.oblomkov_depth_three_inner_pair_cycle_interface"])
                else:
                    command.append(str(path))
                environment = dict(os.environ) if use_module else None
                if use_module:
                    environment["PYTHONPATH"] = str(ROOT / "src")
                    environment["PYTHONDONTWRITEBYTECODE"] = "1"
                output = subprocess.check_output(command, cwd=ROOT, env=environment)
                self.assertEqual(output, self.raw)

    def test_08_refuse_overwrite_detect_tampering_and_unique_witness(self):
        before = WITNESS_PATH.read_bytes()
        with self.assertRaises(self.m.VerificationError):
            self.m.write_new(self.saved)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            changed = dict(self.saved)
            changed["round"] = 264
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-three-inner-pair-cycle-interface*.json"))
        self.assertEqual(matches, [WITNESS_PATH])

    def test_09_preserve_all_96_previous_core_files(self):
        expected = previous_core_hashes()
        self.assertEqual(len(expected), 96)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
