#!/usr/bin/env python3
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import math
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from typeb.core import research
from typeb.rowmotion import area_four_deep_rank_geometry as adrg
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_triangular_integrability as aoti
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区三角域积分.json"
VERIFIER = ROOT / "测试" / "只读面积四越区三角域积分验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_triangular_integrability.py"
HASH = "938a94d71cc61a7c4b7d38adcc6717b5332e98b3ea9b7de25cfa1fdb9ab0b6e0"
OLD_WITNESSES = {
    "面积四越区联合寄存器.json": "19e7bc0d0e2bde8582fd5af4fb93ffdd7895f93b8621901850ee1515fc7783c4",
    "面积四越区任意年龄函数.json": "344dfd81457f05f40eed978cdc26025248bef5b056c6d39be07183db0d1277d0",
    "面积四越区年龄曲率.json": "a65bff26648b2e53f2a7e5679883397fce628ef23e0c95bac99889b7c73276c5",
    "面积四越区年龄斜率.json": "70090a3776904c8f9a8891872e22c86393eff897fee647dec783b3e2a44b3530",
    "面积四越区寄存器可分性.json": "edb0730f8b1ebb4b65286397ad039e58301a30888455a1db336dc108ce7ed8fb",
    "面积四浅层越区窗口.json": "e099f00838c61e5346c3832a25b6a4e0991d833771fc82b04ead20c79d9712a7",
    "面积四深层秩解码.json": "d8ba2fdfa3d6ea6843e64fec1d8bd9dc7c3238bc01ba4632cde7b24b355e5996",
    "面积四局部行几何.json": "c2e00289e9c6385c97cb02766b9d2bbe873406c067d55ed37bf405afb119900c",
    "面积四全覆盖分配积压.json": "c28fa4e6947c38fae897b057885720c02d2c6c9f5ee1cadcac42a6d5ca34fdc7",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_overflow_triangular_integrability", *args]
    return subprocess.run(command, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def run_replay(path: Path = WITNESS, *, optimized: bool = False,
               with_hash: bool = True) -> subprocess.CompletedProcess:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += [str(VERIFIER), "--witness", str(path)]
    if with_hash:
        command += ["--sha256", HASH]
    return subprocess.run(command, cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def generic_h(i: int, j: int, age: int) -> int:
    """An independent nonseparable integer function, unrelated to the demos."""
    return 3 * i * i * j - 5 * j * j + 7 * age * i - 11 * age * j + (i - j) ** 3 + 2


def separable_h(i: int, j: int, age: int) -> int:
    """An independent nonlinear A(i,a)+B(j,a), not the module's linear demo."""
    return i ** 3 - 5 * age * i + 7 * age * age + 2 * j * j + 3 * age * j - 11 * j


def interaction_h(i: int, j: int, age: int) -> int:
    return (i - max(2, age)) * (j - i - 1)


def manual_unit(H, i: int, j: int, age: int) -> int:
    return (H(i, j, age) - H(i + 1, j, age)
            - H(i, j + 1, age) + H(i + 1, j + 1, age))


class Round127Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = aoti.build_analysis()

    def test_01_frozen_hash_metadata_and_nine_old_witnesses(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 168686)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        self.assertEqual(metadata["round"], 127)
        for key in ("actual_fixed_age_triangular_domain_proved",
                    "first_row_diagonal_normal_form_proved",
                    "normal_form_uniqueness_proved",
                    "zero_defect_converse_on_actual_domain_proved",
                    "unit_square_telescoping_proved",
                    "nonzero_mixed_rectangle_rule_constructed",
                    "arbitrary_order_nonseparable_algebraic_rule_constructed"):
            self.assertTrue(metadata[key], key)
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "arbitrary_order_saved_target_completion_constructed",
                    "actual_target_assignment_identified",
                    "actual_individual_target_exponents_proved",
                    "natural_area_partner_constructed", "C002_proved",
                    "Z_n_equals_one_proved", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_formula_census_and_131_direct_actual_paths(self) -> None:
        formula = self.rebuilt["formula_orders"]
        self.assertEqual([row["n"] for row in formula], list(range(4, 101)))
        self.assertEqual(sum(row["overflow_pair_count"] for row in formula), 84281)
        for row in formula:
            n = row["n"]
            expected = math.comb(n - 2, 2) - max(n - 5, 0) ** 2 // 4
            self.assertEqual(row["overflow_pair_count"], expected)
        direct = self.rebuilt["direct_orders"]
        self.assertEqual([row["n"] for row in direct], list(range(4, 13)))
        checked = 0
        words = set()
        for order in direct:
            n = order["n"]
            for row in order["records"]:
                i, j, age = row["pair_i"], row["pair_j"], row["age"]
                word = asow.shallow_pair_word(i, j, age)
                self.assertEqual(word, row["path_word"])
                self.assertEqual(n, j + age + 1)
                self.assertGreaterEqual(i, max(2, age))
                gsp.validate_word(n, word)
                self.assertEqual(research.area(word), 4)
                self.assertEqual(research.path_cells(word), asow.pair_cells(i, j))
                partition = asf.cross_pair_target(n, i, j)
                self.assertEqual(gsp.path_from_partition(n, partition), word)
                self.assertEqual(gsp.root_filter_partition(n, word), partition)
                decoded = adrg.decode_word(word)
                self.assertEqual((decoded["pair_i"], decoded["pair_j"]), (i, j))
                self.assertFalse(decoded["in_stable_range"])
                words.add(word)
                checked += 1
        self.assertEqual((checked, len(words)), (131, 131))
        self.assertEqual(self.rebuilt["summary"]["direct_overflow_paths"], 131)

    def test_03_actual_domain_is_independently_enumerated_shifted_triangle(self) -> None:
        for order in self.rebuilt["formula_orders"]:
            n = order["n"]
            if n > 30:
                continue
            observed = sorted((row["pair_i"], row["pair_j"], row["age"])
                              for row in aors.overflow_records(n))
            expected = []
            for j in range(3, n):
                age = n - j - 1
                for i in range(max(2, age), j):
                    expected.append((i, j, age))
            self.assertEqual(observed, sorted(expected), n)
            for i, j, age in observed:
                aoti.validate_domain(i, j, age)
                self.assertEqual(aors.overflow_coordinates(n, i, j)["age"], age)
        for age in range(8):
            r = max(2, age)
            for i in range(r, r + 5):
                for j in range(i + 1, r + 9):
                    n = j + age + 1
                    self.assertTrue(any(
                        (row["pair_i"], row["pair_j"], row["age"]) == (i, j, age)
                        for row in aors.overflow_records(n)))

    def test_04_unique_normal_form_on_generic_nonseparable_functions(self) -> None:
        checked = 0
        for H in (generic_h, lambda i, j, a: i * j * j - a * i * j + i ** 4 - 3 * j):
            for age in range(7):
                r = max(2, age)
                for i in range(r, r + 5):
                    for j in range(i + 1, r + 9):
                        A = H(i, i + 1, age) - H(r, i + 1, age)
                        B = H(r, j, age)
                        M = H(i, j, age) - A - B
                        normal = aoti.canonical_decomposition(H, i, j, age)
                        self.assertEqual((normal["A"], normal["B"], normal["M"]),
                                         (A, B, M))
                        self.assertEqual(A + B + M, H(i, j, age))
                        if i == r:
                            self.assertEqual((A, M), (0, 0))
                        if j == i + 1:
                            self.assertEqual(M, 0)
                        if i > r and j > i + 1:
                            anchored = (H(r, i + 1, age) - H(i, i + 1, age)
                                        - H(r, j, age) + H(i, j, age))
                            self.assertEqual(M, anchored)
                        checked += 1
        self.assertEqual(checked, 420)

    def test_05_actual_domain_zero_defect_converse_and_nonseparable_rule(self) -> None:
        checked = 0
        for age in range(7):
            r = max(2, age)
            for i in range(r, r + 5):
                for j in range(i + 1, r + 9):
                    normal = aoti.canonical_decomposition(separable_h, i, j, age)
                    self.assertEqual(normal["M"], 0)
                    self.assertEqual(normal["A"] + normal["B"], separable_h(i, j, age))
                    mixed = lambda x, y, a: separable_h(x, y, a) + interaction_h(x, y, a)
                    other = aoti.canonical_decomposition(mixed, i, j, age)
                    self.assertEqual(other["M"], interaction_h(i, j, age))
                    checked += 1
            for i, other_i in itertools.combinations(range(r, r + 5), 2):
                for j, other_j in itertools.combinations(range(r + 1, r + 9), 2):
                    if j <= i or j <= other_i:
                        continue
                    zero = aoti.rectangle_defect(separable_h, i, j, other_i, other_j, age)
                    nonzero = aoti.rectangle_defect(mixed, i, j, other_i, other_j, age)
                    self.assertEqual(zero, 0)
                    self.assertEqual(nonzero, (other_i - i) * (other_j - j))
                    self.assertGreater(nonzero, 0)
        self.assertEqual(checked, 210)

    def test_06_generic_unit_square_telescoping_and_frozen_counts(self) -> None:
        checked = 0
        functions = (generic_h,
                     lambda i, j, a: generic_h(i, j, a) + 2 * interaction_h(i, j, a))
        for H in functions:
            for age in range(6):
                r = max(2, age)
                for i in range(r + 1, r + 5):
                    for j in range(i + 2, r + 9):
                        total = sum(manual_unit(H, u, v, age)
                                    for u in range(r, i)
                                    for v in range(i + 1, j))
                        normal = aoti.canonical_decomposition(H, i, j, age)
                        self.assertEqual(total, normal["M"])
                        checked += 1
        self.assertGreater(checked, 100)
        units = self.rebuilt["unit_square_certificate"]
        self.assertEqual(units["formula_unit_squares_checked"], 79337)
        self.assertEqual(units["direct_telescoping_positions_checked"], 131)
        self.assertEqual(units["direct_unit_defect_evaluations"], 422)
        self.assertEqual(self.rebuilt["summary"]["formula_unit_squares_checked"], 79337)

    def test_07_all_422_actual_rectangles_and_product_formula(self) -> None:
        points: dict[int, dict[tuple[int, int], dict]] = {}
        for order in self.rebuilt["direct_orders"]:
            for row in order["records"]:
                age = row["age"]
                points.setdefault(age, {})[row["pair_i"], row["pair_j"]] = row
        count = defect_sum = 0
        for age, pts in points.items():
            xs = sorted({i for i, _ in pts})
            ys = sorted({j for _, j in pts})
            for i, other_i in itertools.combinations(xs, 2):
                for j, other_j in itertools.combinations(ys, 2):
                    corners = ((i, j), (other_i, j), (i, other_j), (other_i, other_j))
                    if not all(corner in pts for corner in corners):
                        continue
                    S = [separable_h(x, y, age) for x, y in corners]
                    M = [interaction_h(x, y, age) for x, y in corners]
                    self.assertEqual(S[0] - S[1] - S[2] + S[3], 0)
                    defect = M[0] - M[1] - M[2] + M[3]
                    expected = (other_i - i) * (other_j - j)
                    self.assertEqual(defect, expected)
                    self.assertGreater(defect, 0)
                    count += 1
                    defect_sum += defect
        self.assertEqual((count, defect_sum), (422, 1625))
        rectangles = self.rebuilt["rectangle_certificate"]
        self.assertEqual(rectangles["actual_fixed_age_rectangles_checked"], 422)
        self.assertEqual(rectangles["positive_defects_for_mixed_demo"], 422)
        self.assertEqual(rectangles["mixed_defect_sum"], 1625)
        self.assertTrue(rectangles["nonzero_defect_assigns_no_target_layer"])

    def test_08_three_translation_formulas_and_actual_numeric_paths(self) -> None:
        checked = 0
        for age in range(5):
            r = max(2, age)
            for i, j in ((r + 1, r + 4), (r + 2, r + 6)):
                n = j + age + 1
                start_layer = aoti.candidate_layer(n, i, j, aoti.demo_interaction)
                endpoints = {
                    "i": (n + 1, i, j + 1, 1 - (i - r)),
                    "j": (n, i + 1, j, 2 * i - j - r + 3),
                    "gap": (n + 1, i + 1, j + 1, 3 - j + i),
                }
                for motion, (nn, ii, jj, expected) in endpoints.items():
                    self.assertEqual(aors.overflow_coordinates(nn, ii, jj)["age"], age)
                    end_layer = aoti.candidate_layer(nn, ii, jj, aoti.demo_interaction)
                    self.assertEqual(end_layer - start_layer, expected, (motion, age, i, j))
                    checked += 1
        self.assertEqual(checked, 30)
        numeric = self.rebuilt["translation_numeric_certificate"]
        self.assertEqual(numeric["start_n_i_j"], [7, 3, 6])
        self.assertEqual(numeric["numeric_candidate_layer_shifts"], [0, 1, 0])
        self.assertEqual([row["end_layer"] for row in numeric["records"]], [7, 8, 7])
        for row in numeric["records"]:
            self.assertEqual(row["end_layer"] - row["start_layer"],
                             row["candidate_layer_shift"])
            for n, word in ((row["start_n_i_j"][0], row["start_word"]),
                            (row["end_n_i_j"][0], row["end_word"])):
                gsp.validate_word(n, word)
                self.assertEqual(research.area(word), 4)
        self.assertTrue(numeric["rule_is_not_a_natural_area_partner"])
        self.assertTrue(numeric["rule_does_not_fit_or_identify_a_saved_target"])

    def test_09_deterministic_rebuild_and_frozen_byte_identity(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            first = Path(folder) / "first.json"
            second = Path(folder) / "second.json"
            for output in (first, second):
                result = run_module("--output", str(output))
                self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(first.read_bytes(), second.read_bytes())
            self.assertEqual(first.read_bytes(), WITNESS.read_bytes())
        verified = run_module("--verify", str(WITNESS))
        self.assertEqual(verified.returncode, 0, verified.stderr)
        output = json.loads(verified.stdout)
        self.assertEqual(output["formula_overflow_positions"], 84281)
        self.assertEqual(output["actual_fixed_age_rectangles"], 422)
        self.assertEqual(digest(WITNESS), HASH)

    def test_10_main_build_isolated_from_saved_targets(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")), \
             mock.patch.object(Path, "read_text", side_effect=AssertionError("file read")), \
             mock.patch.object(Path, "open", side_effect=AssertionError("file open")):
            after = json.dumps(aoti.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        self.assertFalse(self.rebuilt["metadata"]["target_file_read"])
        self.assertTrue(self.rebuilt["generation"]["main_build_has_no_saved_target_audit"])
        source = MODULE.read_text(encoding="utf-8")
        for forbidden in ("def saved_target_audit", "polynomials.json", "load_targets", "--target-audit"):
            self.assertNotIn(forbidden, source)

    def test_11_tamper_replay_hash_mismatch_and_overwrite_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["actual_fixed_age_rectangles"] += 1
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(aoti.VerificationError):
                aoti.verify_witness(bad)
            replay = run_replay(bad, with_hash=False)
            self.assertNotEqual(replay.returncode, 0)
            self.assertIn("replay failed", replay.stderr)
            byte_bad = Path(folder) / "byte-bad.json"
            byte_bad.write_text(self.raw_text + " ", encoding="utf-8")
            mismatch = run_replay(byte_bad)
            self.assertNotEqual(mismatch.returncode, 0)
            byte_replay = run_replay(byte_bad, with_hash=False)
            self.assertNotEqual(byte_replay.returncode, 0)
        refused = run_module("--output", str(WITNESS))
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("refusing to overwrite", refused.stderr)
        self.assertEqual(digest(WITNESS), HASH)

    def test_12_optimized_refusal_and_independent_replay_both_modes(self) -> None:
        optimized = run_module("--verify", str(WITNESS), optimized=True)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        for mode in (False, True):
            result = run_replay(optimized=mode)
            self.assertEqual(result.returncode, 0, result.stderr)
            output = json.loads(result.stdout)
            self.assertEqual(output["sha256"], HASH)
            self.assertTrue(output["field_identical"])
            self.assertTrue(output["byte_identical"])
            for key, expected in (("formula_overflow_positions", 84281),
                                  ("zero_defect_separable_reconstructions", 84281),
                                  ("mixed_reconstructions", 84281),
                                  ("formula_positions_with_nonzero_demo_interaction", 79337),
                                  ("formula_unit_squares_checked", 79337),
                                  ("direct_overflow_paths", 131),
                                  ("direct_telescoping_positions_checked", 131),
                                  ("direct_unit_defect_evaluations", 422),
                                  ("actual_fixed_age_rectangles", 422),
                                  ("positive_mixed_rectangle_defects", 422),
                                  ("mixed_rectangle_defect_sum", 1625)):
                self.assertEqual(output[key], expected, key)
            self.assertEqual(output["numeric_candidate_layer_shifts"], [0, 1, 0])
            self.assertEqual(output["exhaustive_actual_path_crosscheck"],
                             {"path_orders": [4, 7], "actual_overflow_paths_checked": 19})
            for key in ("project_module_imported", "target_file_read", "solver_used",
                        "writes_files", "arbitrary_order_saved_target_completion_constructed",
                        "actual_target_assignment_identified", "natural_area_partner_constructed",
                        "original_problem_solved"):
                self.assertFalse(output[key], key)

    def test_13_invalid_inputs_ast_and_no_solver_backdoor(self) -> None:
        calls = (
            lambda: aoti.anchor(-1),
            lambda: aoti.validate_domain(1, 3, 0),
            lambda: aoti.validate_domain(2, 2, 0),
            lambda: aoti.validate_domain(2, 3, -1),
            lambda: aoti.evaluate(lambda i, j, a: 1.0, 2, 3, 0),
            lambda: aoti.rectangle_defect(generic_h, 3, 4, 2, 5, 0),
            lambda: aoti.rectangle_defect(generic_h, 2, 5, 3, 4, 0),
            lambda: aoti.unit_defect(generic_h, 2, 3, 0),
            lambda: aoti.candidate_layer(4, 2, 4, generic_h),
            lambda: aoti.actual_record(7, 2, 3),
        )
        for call in calls:
            with self.assertRaises(ValueError):
                call()
        for path in (MODULE, VERIFIER, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)), path)
        replay_source = VERIFIER.read_text(encoding="utf-8")
        for forbidden in ("from typeb", "import typeb", "load_targets", "polynomials.json"):
            self.assertNotIn(forbidden, replay_source)
        for path in (MODULE, VERIFIER):
            source = path.read_text(encoding="utf-8")
            for forbidden in ("milp(", "scipy.optimize", "pulp.", "z3."):
                self.assertNotIn(forbidden, source)

    def test_14_theorem_log_and_t150_registration(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区三角域积分.md").read_text(encoding="utf-8")
        for phrase in ("定理133.1", "定理133.2", "定理133.3", "定理133.4",
                       "定理133.5", "首行—对角线", "84281", "79337", "422",
                       "168686", HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第127轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in (HASH, "证据分级", "保存目标", "任意阶", "有限计算复核",
                       "锚点错误", "H(r,i+1,a)", "不自动开始第128轮"):
            self.assertIn(phrase, log)
        self.assertNotIn(r"\(M_H=0)", log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("through_round: 141", "id: T150", HASH,
                       "original_problem_solved: false"):
            self.assertIn(phrase, registry)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_15_navigation_reproduction_quick_entries_and_registry_check(self) -> None:
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("127", (ROOT / relative).read_text(encoding="utf-8"), relative)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("当前正式成果到第141轮", readme)
        self.assertIn("面积四越区三角域积分.md", readme)
        outcomes = (ROOT / "成果.md").read_text(encoding="utf-8")
        self.assertIn("第 57—147 节分别记录第 51—141 轮", outcomes)
        self.assertIn("第127轮进一步在实际三角域上证明零混合缺陷与可加可分性的等价", outcomes)
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 133 | [面积四越区三角域积分]", theorem_index)
        self.assertIn("第127轮T150", theorem_index)
        route = (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8")
        self.assertIn("不可分规则是否存在", route)
        self.assertIn("不开始第128轮", route)
        reproduction = (ROOT / "文档" / "复现.md").read_text(encoding="utf-8")
        self.assertIn("## 第127轮聚焦验收记录", reproduction)
        self.assertIn(HASH, reproduction)
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区三角域积分验证.py", test_readme)
        self.assertIn("test_第127轮.py", test_readme)
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertEqual(quick.count('run("测试/只读面积四越区三角域积分验证.py")'), 1)
        self.assertEqual(quick.count(
            'run("src/typeb/rowmotion/area_four_overflow_triangular_integrability.py", "--verify")'), 1)
        self.assertNotIn("--target-audit", quick)
        checked = subprocess.run([sys.executable, "测试/检查登记.py"], cwd=ROOT, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        registry = json.loads(checked.stdout)
        self.assertEqual(registry["claims_checked"], 180)
        self.assertEqual(registry["witness_hash_records_checked"], 176)
        self.assertEqual(registry["through_round"], 138)
        self.assertFalse(registry["original_problem_solved"])
        self.assertEqual(digest(WITNESS), HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
