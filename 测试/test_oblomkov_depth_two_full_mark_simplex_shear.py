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

from typeb.transport import oblomkov_depth_two_full_mark_simplex_shear as shear
from typeb.transport.oblomkov_depth_one_component_triangle import (
    components, depth, dyck_words, layer_distributions, words,
)

MODULE_PATH = ROOT / "src/typeb/transport/oblomkov_depth_two_full_mark_simplex_shear.py"
INDEPENDENT_PATH = ROOT / "测试/只读Oblomkov深度二完整标记单纯形剪切验证.py"
WITNESS_PATH = ROOT / "见证/运输/oblomkov-depth-two-full-mark-simplex-shear.json"
DOCUMENT_PATH = ROOT / "文档/定理/Oblomkov深度二完整标记单纯形剪切.md"
EXPECTED_WITNESS_SHA256 = "410455c09f2f051eac557fd7010b26ec4d1cb08154714faccf270873e3f157c2"
EXPECTED_MAIN_SHA256 = "e6851551e2ea1ee7be04fe5aacf0ee59ec46899f2dfa345c09037e8275a73f1f"
EXPECTED_INDEPENDENT_SHA256 = "17446a952781caae422936a2641c63b3fd3afc16f4a8e134c91f992de265f3de"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sparse(values: collections.Counter) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


class DepthTwoFullMarkSimplexShearTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = shear
        cls.raw = WITNESS_PATH.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.analysis = cls.m.build_analysis()

    def test_01_hashes_canonical_summary_and_independence(self):
        self.assertEqual(len(self.raw), 427796)
        self.assertEqual(sha256(WITNESS_PATH), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE_PATH), EXPECTED_MAIN_SHA256)
        self.assertEqual(sha256(INDEPENDENT_PATH), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(self.raw, self.m.canonical_bytes(self.saved))
        self.assertEqual(self.saved, self.analysis)
        self.assertEqual((self.saved["round"], self.saved["documentation_section"]), (262, 268))
        summary = self.saved["summary"]
        for key in ("strict_chain_nested_cycle_bijection_proved",
                    "source_chain_Gaussian_formula_proved",
                    "T0_T1_T2_equal_Q0_Q1_Q2_all_orders_proved",
                    "depth_two_complete_A_B_equality_all_orders_proved",
                    "depth_two_common_simplex_closed_form_all_orders_proved",
                    "fixed_outer_mark_A_B_equality_all_orders_proved",
                    "depth_two_candidates_reduced_to_T3_equals_Q3"):
            self.assertTrue(summary[key])
        for key in ("depth_three_source_transport_all_orders_proved",
                    "fixed_numerical_triple_transport_closed",
                    "candidate234A_depth_two_proved", "candidate234B_depth_two_proved",
                    "candidate234_general_depth_proved", "arbitrary_k_kernel_formula_proved",
                    "target_four_branch_recursion_proved", "general_marginal_proved",
                    "natural_area_partner_found", "original_problem_solved",
                    "third_party_pdf_or_full_text_saved", "package_created",
                    "branch01_touched", "main_merged", "uploaded", "next_round_started"):
            self.assertFalse(summary[key])
        self.assertEqual(summary["strict_chain_records"], 66196)
        self.assertEqual(summary["depth_two_nested_records"], 18277)
        self.assertEqual(summary["depth_two_A_terms"], 31655)
        self.assertEqual(summary["depth_two_B_terms"], 31655)
        self.assertEqual(summary["shear_cells"], 35960)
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

    def test_02_strict_chain_nested_bijection_and_inverse(self):
        total = 0
        for m in range(1, 8):
            images = set()
            for D in dyck_words(m):
                for d in range(components(D) + 1):
                    for chain in self.m.strict_chains(components(D), d):
                        image = self.m.nested_cycle(D, chain)
                        self.assertEqual(depth(image), d)
                        self.assertEqual(self.m.nested_inverse(image), (D, chain))
                        self.assertNotIn(image, images)
                        images.add(image)
                        total += 1
            self.assertEqual(images, set(words(m)))
        self.assertEqual(total, 4706)
        for c in range(16):
            for d in range(c + 1):
                chains = list(self.m.strict_chains(c, d))
                self.assertEqual(len(chains), math.comb(c, d))
                self.assertTrue(all(tuple(sorted(chain, reverse=True)) == chain and
                                    len(set(chain)) == d for chain in chains))

    def test_03_source_chain_gaussian_and_known_transport_layers(self):
        for m in range(9):
            for d in range(5):
                direct = self.m.direct_source_chain_polynomial(m, d)
                closed = self.m.source_chain_polynomial(m, d)
                self.assertEqual(direct, closed, (m, d))
            if m >= 1:
                layers = layer_distributions(m)
                self.assertEqual(self.m.source_chain_polynomial(m, 0), layers[0])
                self.assertEqual(self.m.source_chain_polynomial(m, 1), layers[1])
                Q2 = layers[2] if len(layers) > 2 else collections.Counter()
                self.assertEqual(self.m.source_chain_polynomial(m, 2), Q2)
        for c in range(26):
            for d in range(c + 1):
                direct = collections.Counter()
                for chain in self.m.strict_chains(c, d):
                    direct[sum(chain)] += 1
                closed = self.m.shifted(self.m.gaussian(c, d), d * (d + 1) // 2)
                self.assertEqual(direct, closed, (c, d))
                pascal = self.m.combined(
                    self.m.gaussian(c, d),
                    self.m.shifted(self.m.gaussian(c, d + 1), d + 1),
                )
                self.assertEqual(pascal, self.m.gaussian(c + 1, d + 1))

    def test_04_general_last_mark_source_shear(self):
        cells = 0
        for c in range(1, 11):
            for d in range(1, 5):
                A, B, Td, Tnext = (collections.Counter() for _ in range(4))
                images = set()
                for chain in self.m.strict_chains(c, d):
                    Td[sum(chain)] += 1
                    previous = c + 1 if d == 1 else chain[-2]
                    last = chain[-1]
                    for t in range(last):
                        exponent = sum(chain) + t
                        A[exponent] += 1
                        i = t + 1
                        b = last - i
                        new_chain = chain[:-1] + (i,)
                        self.assertEqual(sum(new_chain) + i - 1 + b, exponent)
                        self.assertTrue(1 <= i < previous)
                        self.assertTrue(0 <= b <= previous - i - 1)
                        key = (new_chain, b)
                        self.assertNotIn(key, images)
                        images.add(key)
                        B[exponent] += 1
                        cells += 1
                expected_domain = set()
                for chain in self.m.strict_chains(c, d):
                    previous = c + 1 if d == 1 else chain[-2]
                    for b in range(previous - chain[-1]):
                        expected_domain.add((chain, b))
                self.assertEqual(images, expected_domain, (c, d))
                for chain in self.m.strict_chains(c, d + 1):
                    Tnext[sum(chain)] += 1
                common = self.m.shifted(self.m.gaussian(c + 1, d + 1), d * (d + 1) // 2)
                self.assertEqual(A, B, (c, d))
                self.assertEqual(A, self.m.combined(Td, Tnext), (c, d))
                self.assertEqual(A, common, (c, d))
        self.assertEqual(cells, 2431)

    def test_05_depth_two_complete_marks_and_outer_shear(self):
        rows = self.saved["order_replay"]["rows"]
        self.assertEqual([row["depth_two_A_terms"] for row in rows],
                         [0, 1, 6, 27, 110, 429, 1638, 6188, 23256])
        for row in rows:
            for key in ("A_minus_common", "B_minus_common", "common_minus_T2_T3",
                        "T2_minus_Q2", "T3_minus_Q3_finite",
                        "A_depth_two_minus_Q2_Q3_finite",
                        "B_depth_two_minus_Q2_Q3_finite"):
                self.assertEqual(row[key], [], (row["m"], key))
            self.assertTrue(row["finite_regression_not_arbitrary_order_proof"])
        for m in range(2, 8):
            replay = self.m.depth_two_mark_replay(m)
            common = self.m.common_depth_two_simplex(m)
            self.assertEqual(replay["A"], replay["B"])
            self.assertEqual(replay["A"], common)
            self.assertEqual(common, self.m.combined(
                self.m.source_chain_polynomial(m, 2), self.m.source_chain_polynomial(m, 3)))
        totals = self.saved["order_replay"]["totals"]
        self.assertEqual(totals["fixed_numeric_pair_cells"], 120)
        self.assertEqual(totals["fixed_outer_mark_cells"], 36)

    def test_06_saved_shear_certificate(self):
        replay = self.m.shear_replay()
        self.assertEqual(replay, self.saved["shear_replay"])
        self.assertEqual(replay["component_cells"], 30)
        self.assertEqual(replay["shear_cells"], 35960)
        by_c = {row["c"]: row for row in replay["rows"]}
        self.assertEqual(by_c[2]["common_simplex_relative"], [[3, 1]])
        self.assertEqual(by_c[3]["T2_relative"], [[3, 1], [4, 1], [5, 1]])
        self.assertEqual(by_c[3]["T3_relative"], [[6, 1]])
        self.assertEqual(by_c[3]["common_simplex_relative"],
                         [[3, 1], [4, 1], [5, 1], [6, 1]])
        for row in replay["rows"]:
            self.assertEqual(row["A_relative"], row["B_relative"])
            self.assertTrue(row["bijection_and_inverse_verified"])

    def test_07_fixed_triple_obstruction_and_strict_scope(self):
        obstruction = self.m.obstruction_replay()
        self.assertEqual(obstruction, self.saved["obstructions"])
        self.assertEqual(obstruction["source_minus_actual_x"], [[12, 1], [13, -1]])
        self.assertEqual(obstruction["only_nonzero_record_D"], "11001010")
        self.assertFalse(obstruction["fixed_numerical_triple_transport_closed"])
        self.assertFalse(obstruction["global_depth_three_transport_disproved"])
        self.assertEqual(len(obstruction["rows"]), 4)
        self.assertEqual(self.saved["proof_scope"]["remaining_equivalence"],
                         "both depth-two q-Raney candidates hold exactly when T_(m,3)=Q_(m,3)")

    def test_08_documentation_and_four_end_canonical_outputs(self):
        text = DOCUMENT_PATH.read_text()
        for fragment in ("268. Oblomkov 深度二完整标记单纯形剪切",
                         "定理268.1", "引理268.2", "引理268.3", "定理268.4",
                         "推论268.5", "命题268.6", "x^{12}-x^{13}",
                         "没有证明这条三层恒等式", "不自动开始第263轮"):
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
                    command.extend(["-m", "typeb.transport.oblomkov_depth_two_full_mark_simplex_shear"])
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
            changed["round"] = 263
            path.write_bytes(self.m.canonical_bytes(changed))
            with self.assertRaises(self.m.VerificationError):
                self.m.verify_witness(path)
        self.assertEqual(WITNESS_PATH.read_bytes(), before)
        matches = list((ROOT / "见证/运输").glob(
            "oblomkov-depth-two-full-mark-simplex-shear*.json"))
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
        })
        self.assertEqual(len(expected), 92)
        for name, digest in expected.items():
            self.assertEqual(sha256(ROOT / name), digest, name)


if __name__ == "__main__":
    unittest.main()
