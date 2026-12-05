#!/usr/bin/env python3
"""第147轮：Tj四分类、越区包含对称家族与严格对称性链。"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.rowmotion import area_four_overflow_boundary_symmetry as bbs
from typeb.rowmotion import area_four_overflow_horizontal_age_invariance as hai
from typeb.rowmotion import area_four_overflow_horizontal_ne_commutation as hnc
from typeb.rowmotion import area_four_shallow_overflow_window as asow

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区横向边界对称.json"
VERIFIER = ROOT / "测试" / "只读面积四越区横向边界对称验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_boundary_symmetry.py"
HASH = "ad3af8be296208b39453a9599b37d8c1d3e21aace5faf8bd57429473f021ae6d"
OLD_WITNESSES = {
    "面积四越区横向年龄不变.json": "da1b4bd2ae9759f17fc10b22bfda389c6fabf6c8563e61e89e134b991f9c65a1",
    "面积四越区横向NE交换.json": "bb7d8b8b65dedce71ce0d46dd30747de3ee2ce1bdfc365e42015116d5df346bc",
    "面积四越区仿射NE输运.json": "44dae94ed390945cf32d0384d8fab2f499febe749759dcfa093a5ae505b4074e",
    "面积四越区仿射NE输运有限审计.json": "e51f884ad0c62be72248bab6d118789ad545fecf56f10ef5b8c5e59a3ca3e1c8",
    "面积四越区锚点输运缺陷.json": "6a9e4d59addaf84213beedcdaa5ce8d5881d087101b868670235a8c192080f42",
    "面积四越区锚点输运缺陷有限审计.json": "abfbe87af88d6ce3272be42474700e135d02b07c745ddc7780e040cc21791867",
    "面积四越区锚点cohort分裂.json": "e37a3ad5dcb7ab59ebeb55ff5be80cb2996c95e55569870ce38fd341064e4978",
    "面积四越区锚点cohort分裂有限审计.json": "bbd5ea4807280a991aa8b44b0c20766f8cdee8d73b4ad44315084de9b6f791ad",
    "面积四越区一般可分cohort.json": "145e1de9488fe3e3f99491d6b1bfb0c0c2d415fc6970f65bc9776b437b108ece",
    "面积四越区一般可分残差有限审计.json": "239421070eea6a66884125552026fe245a019daedf0a5815dc2296e18f353a17",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def environment() -> dict[str, str]:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    return env


def run_replay(optimized: bool = False, witness: Path = WITNESS,
               hashes: bool = True) -> subprocess.CompletedProcess:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += [str(VERIFIER), "--witness", str(witness)]
    if hashes:
        command += ["--sha256", HASH]
    return subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)


class Round147Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = bbs.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 5993)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(self.main["metadata"]["round"], 147)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertFalse(self.main["metadata"]["saved_residual_audit_performed"])
        self.assertFalse(self.main["metadata"]["solver_used"])
        self.assertEqual(self.main["summary"], {
            "direct_actual_Tj_squares": 120,
            "direct_actual_shallow_paths": 165,
            "formula_alternating_cross_changes": 378,
            "formula_cross_Tj_squares": 729,
            "formula_family_states": 130036,
            "formula_general_Tj_squares": 30856,
            "formula_interior_Tj_squares": 16618,
            "formula_last_Tj_squares": 756,
            "formula_middle_cross_changes": 729,
            "formula_stable_Tj_squares": 12753,
            "original_problem_solved": False,
            "saved_target_read": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_general_Tj_formula_against_direct_layers(self) -> None:
        def omega(age: int) -> int:
            return age * age - 4 * age + 2

        def alpha(age: int) -> int:
            return (-1) ** age * (age + 3)

        def rule(i: int, j: int, age: int) -> int:
            return hai.layer(i, j, age, omega, alpha, hai.zero)

        counts = {kind: 0 for kind in bbs.KINDS}
        for n in range(3, 16):
            for i in range(2, n - 1):
                for j in range(i + 2, n):
                    age = n - j - 1
                    state = i, j, age
                    kind = bbs.tj_square_kind(i, j, age)
                    counts[kind] += 1
                    for current_rule, om, al in ((hai.general_layer, hai.general_omega,
                                                  hai.general_alpha), (rule, omega, alpha)):
                        observed = bbs.observed_tj_age_change(current_rule, state)
                        closed = bbs.tj_age_change_formula(i, j, age, om, al)
                        self.assertEqual(observed, closed, (state, kind))
        self.assertEqual(counts, {"interior": 191, "last": 25, "cross": 20, "stable": 50})
        self.assertEqual(sum(counts.values()), 286)

    def test_03_region_invariance_criteria_and_signed_examples(self) -> None:
        interior_state = (3, 5, 2)
        last_state = (3, 5, 3)
        cross_state = (3, 5, 4)
        stable_state = (3, 5, 5)
        self.assertEqual(bbs.tj_square_kind(*interior_state), "interior")
        self.assertEqual(bbs.tj_square_kind(*last_state), "last")
        self.assertEqual(bbs.tj_square_kind(*cross_state), "cross")
        self.assertEqual(bbs.tj_square_kind(*stable_state), "stable")
        self.assertEqual(bbs.observed_tj_age_change(bbs.middle_layer, interior_state), 0)
        self.assertEqual(bbs.observed_tj_age_change(bbs.middle_layer, last_state), 0)
        self.assertEqual(bbs.observed_tj_age_change(bbs.middle_layer, cross_state), 1)
        self.assertEqual(bbs.observed_tj_age_change(bbs.middle_layer, stable_state), 0)
        self.assertEqual(bbs.observed_tj_age_change(hai.spike_layer, last_state), -1)
        self.assertEqual(bbs.observed_tj_age_change(hai.spike_layer, cross_state), 1)
        self.assertEqual(bbs.observed_tj_age_change(bbs.alternating_layer,
                                                    interior_state), -1)
        for state in (interior_state, last_state, cross_state, stable_state):
            self.assertEqual(bbs.observed_tj_age_change(hai.full_layer, state), 0)
        for age in range(2, 31):
            self.assertEqual(hai.boundary_spike(age, bbs.one, bbs.one), 0)
            self.assertEqual(hai.boundary_spike(age, bbs.alternating_omega,
                                                bbs.alternating_alpha), 0)
            self.assertEqual(hai.boundary_spike(age, hai.spike_omega, hai.zero), 1)

    def test_04_family_parameters_vertical_formula_and_positivity(self) -> None:
        families = (((0, 1, 2), 0), ((1, 1, 1), 1),
                    ((4, 4, 4), 2), ((-3, 2, -8), -2))
        checked = 0
        for early, alpha in families:
            def rule(i: int, j: int, age: int) -> int:
                return bbs.family_layer(i, j, age, early, alpha)
            for age in range(13):
                expected = (early[age] if age < 3 else alpha), alpha, 0
                self.assertEqual(hai.recovered_parameters(rule, age), expected)
                self.assertEqual(bbs.family_parameters(age, early, alpha), expected)
            for n in range(3, 13):
                for i in range(2, n - 1):
                    for j in range(i + 1, n):
                        age = n - j - 1
                        state = i, j, age
                        self.assertGreaterEqual(rule(*state), 1)
                        expected = (bbs.family_vertical_formula(age, early, alpha)
                                    if age <= i else 0)
                        self.assertEqual(hai.vertical_jump(rule, state), expected)
                        checked += 1
        self.assertEqual(checked, 660)
        self.assertEqual(bbs.family_layer(2, 3, 0, (5, 0, 0), 0), 0)
        self.assertEqual(bbs.family_layer(7, 8, 0, (0, 0, 0), 3), 0)
        self.assertEqual(bbs.family_layer(3, 4, 3, (0, 0, 0), 3), 4)

    def test_05_family_horizontal_squares_and_full_subclass(self) -> None:
        for early, alpha in (((0, 1, 2), 0), ((1, 1, 1), 1),
                             ((4, 4, 4), 2), ((-3, 2, -8), -2)):
            def rule(i: int, j: int, age: int) -> int:
                return bbs.family_layer(i, j, age, early, alpha)
            for n in range(3, 13):
                for i in range(2, n - 1):
                    for j in range(i + 1, n):
                        age = n - j - 1
                        state = i, j, age
                        self.assertEqual(hai.horizontal_jump(rule, "T_i", state), 1)
                        self.assertEqual(hai.horizontal_age_change(rule, "T_i", state), 0)
                        expected_change = alpha if age == i + 1 else 0
                        self.assertEqual(hai.horizontal_age_change(rule, "T_g", state),
                                         expected_change)
                        if j >= i + 2:
                            kind = bbs.tj_square_kind(i, j, age)
                            self.assertEqual(bbs.observed_tj_age_change(rule, state),
                                             alpha if kind == "cross" else 0)
                        if alpha == 0:
                            self.assertEqual(rule(*state), hai.full_layer(*state))

    def test_06_last_overflow_actual_path_square(self) -> None:
        square = self.main["direct_path_certificate"][
            "last_overflow_middle_vs_spike_square"]
        self.assertEqual(square["states_P_H_UP_UH"],
                         [[3, 5, 3], [4, 5, 3], [3, 5, 4], [4, 5, 4]])
        self.assertEqual(square["orders_P_H_UP_UH"], [9, 9, 10, 10])
        self.assertEqual(square["words_P_H_UP_UH"], [
            "NNENEENNEENNEENENE", "NNENEENENNENEENENE",
            "NNENEENNEENNEENENENE", "NNENEENENNENEENENENE"])
        self.assertEqual(square["layers_by_rule"],
                         {"middle": [7, 7, 8, 8], "spike": [7, 8, 8, 8]})
        self.assertEqual(square["Tj_jump_before_after_NE_by_rule"],
                         {"middle": [0, 0], "spike": [1, 0]})
        self.assertEqual(square["words_P_H_UP_UH"][2],
                         square["words_P_H_UP_UH"][0] + "NE")
        self.assertEqual(square["words_P_H_UP_UH"][3],
                         square["words_P_H_UP_UH"][1] + "NE")

    def test_07_middle_rule_only_cross_leaks_on_actual_paths(self) -> None:
        square = self.main["direct_path_certificate"][
            "middle_stable_to_cross_leakage_square"]
        self.assertEqual(square["states_P_H_UP_UH"],
                         [[3, 5, 4], [4, 5, 4], [3, 5, 5], [4, 5, 5]])
        self.assertEqual(square["orders_P_H_UP_UH"], [10, 10, 11, 11])
        self.assertEqual(square["words_P_H_UP_UH"], [
            "NNENEENNEENNEENENENE", "NNENEENENNENEENENENE",
            "NNENEENNEENNEENENENENE", "NNENEENENNENEENENENENE"])
        self.assertEqual(square["layers_by_rule"], {"middle": [8, 8, 8, 9]})
        self.assertEqual(square["Tj_jump_before_after_NE_by_rule"],
                         {"middle": [0, 1]})
        self.assertEqual(bbs.observed_tj_age_change(bbs.middle_layer, (3, 5, 4)), 1)
        self.assertEqual(hai.horizontal_age_change(bbs.middle_layer, "T_g",
                                                    (3, 5, 4)), 1)

    def test_08_zero_spike_alternating_rule_and_strict_chain(self) -> None:
        square = self.main["direct_path_certificate"][
            "zero_spike_alternating_internal_failure_square"]
        self.assertEqual(square["states_P_H_UP_UH"],
                         [[3, 5, 2], [4, 5, 2], [3, 5, 3], [4, 5, 3]])
        self.assertEqual(square["orders_P_H_UP_UH"], [8, 8, 9, 9])
        self.assertEqual(square["layers_by_rule"], {"alternating": [8, 9, 7, 7]})
        self.assertEqual(square["Tj_jump_before_after_NE_by_rule"],
                         {"alternating": [1, 0]})
        self.assertEqual(hai.boundary_spike(2, bbs.alternating_omega,
                                            bbs.alternating_alpha), 0)
        self.assertNotEqual(bbs.observed_tj_age_change(bbs.alternating_layer,
                                                       (3, 5, 2)), 0)
        self.assertTrue(self.main["arbitrary_order_theorems"][
            "strict_full_overflow_zero_spike_Ti_chain"])
        self.assertTrue(self.main["arbitrary_order_theorems"][
            "zero_spikes_are_weaker_than_overflow_contained_symmetry"])
        self.assertTrue(self.main["evidence_boundary"][
            "old_round144_obstruction_logically_covers_zero_spike_subclasses"])

    def test_09_formula_and_actual_path_censuses(self) -> None:
        tri = self.main["trichotomy_certificate"]
        self.assertEqual(tri["squares_by_kind"],
                         {"interior": 16618, "last": 756, "cross": 729, "stable": 12753})
        self.assertEqual(tri["nonzero_changes_by_rule_and_kind"], {
            "spike": {"interior": 0, "last": 756, "cross": 729, "stable": 0},
            "middle": {"interior": 0, "last": 0, "cross": 729, "stable": 0},
            "alternating": {"interior": 16618, "last": 756, "cross": 378, "stable": 0},
            "full": {"interior": 0, "last": 0, "cross": 0, "stable": 0}})
        self.assertEqual(tri["signed_changes_by_rule_and_kind"]["alternating"], {
            "interior": [-1, 1], "last": [-1, 1], "cross": [0, 1], "stable": [0]})
        family = self.main["family_certificate"]
        self.assertEqual(family["family_states_checked"], 130036)
        self.assertEqual(family["family_Tj_squares_checked"], 123424)
        self.assertEqual(family["family_Tg_squares_checked"], 130036)
        self.assertEqual(family["three_point_parameter_recoveries"], 52)
        self.assertEqual(family["cross_nonzero_changes_by_family"], [0, 729, 729, 729])
        counts = {kind: 0 for kind in bbs.KINDS}
        paths = 0
        for n in range(3, 13):
            census = asow.pair_census(n, direct=True, include_records=True)
            for record in census["records"]:
                state = record["pair_i"], record["pair_j"], record["age"]
                self.assertEqual(hnc.order(state), n)
                self.assertEqual(len(record["path_word"]), 2 * n)
                paths += 1
                if state[1] >= state[0] + 2:
                    counts[bbs.tj_square_kind(*state)] += 1
        self.assertEqual(paths, 165)
        self.assertEqual(counts, {"interior": 86, "last": 12, "cross": 9, "stable": 13})
        self.assertEqual(self.main["direct_path_certificate"]["actual_Tj_squares_by_kind"],
                         counts)

    def test_10_standard_library_replay_normal_optimized_and_tamper(self) -> None:
        for optimized in (False, True):
            result = run_replay(optimized)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('"field_by_field_replay": true', result.stdout)
            self.assertIn('"byte_for_byte_replay": true', result.stdout)
            self.assertIn('"project_module_imported": false', result.stdout)
            self.assertIn('"saved_target_read": false', result.stdout)
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_cross_Tj_squares"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(bbs.VerificationError):
                bbs.verify_witness(bad)
            rejected = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(rejected.returncode, 0)
            with self.assertRaises(bbs.VerificationError):
                bbs.write_new({}, bad)

    def test_11_project_verify_optimized_refusal_and_invalid_inputs(self) -> None:
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"formula_cross_Tj_squares": 729', result.stdout)
        optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                   env=environment(), text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        self.assertNotEqual(optimized.returncode, 0)
        invalid = [lambda: bbs.validate_early((0, 1)),
                   lambda: bbs.validate_alpha(1.0),
                   lambda: bbs.tj_square_kind(2, 3, 0),
                   lambda: bbs.tj_square_kind(1, 3, 0),
                   lambda: bbs.family_vertical_formula(0, (0, 1), 0),
                   lambda: bbs.alternating_omega(-1),
                   lambda: bbs.observed_tj_age_change(bbs.middle_layer, (2, 3, 0))]
        for call in invalid:
            with self.assertRaises(ValueError):
                call()

    def test_12_ast_no_solver_no_target_and_document_boundaries(self) -> None:
        for path in (MODULE, VERIFIER, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            imported = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    imported.update(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    imported.add(node.module)
                if path != Path(__file__):
                    self.assertFalse(isinstance(node, ast.Assert), f"assert in {path}")
            self.assertFalse(any(name.startswith(("scipy", "z3", "ortools", "pulp"))
                                 for name in imported))
        text = VERIFIER.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", text)
        self.assertNotIn("import typeb", text)
        self.assertNotIn("polynomials.json", text)

        def check(value) -> None:
            if isinstance(value, dict):
                for item in value.values():
                    check(item)
            elif isinstance(value, list):
                for item in value:
                    check(item)
            else:
                self.assertNotIsInstance(value, float)
        check(self.main)
        theorem = (ROOT / "文档" / "定理" /
                   "面积四越区横向边界对称.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第147轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理153.1", "定理153.2", "定理153.3", "153.11",
                       "稳定→越区", "零尖峰", "原问题仍未解决", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "开发纠错", "不读取保存目标",
                       "equal True", HASH):
            self.assertIn(phrase, log)
        meta = self.main["metadata"]
        self.assertTrue(meta["Tj_square_trichotomy_proved"])
        self.assertTrue(meta["overflow_contained_symmetry_family_classified_arbitrary_order"])
        self.assertTrue(meta["strict_four_level_symmetry_chain_proved"])
        self.assertFalse(meta["actual_target_assignment_identified"])
        self.assertFalse(meta["natural_area_partner_constructed"])
        self.assertFalse(meta["original_problem_solved"])

    def test_13_registration_navigation_and_quick_counts(self) -> None:
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T187", registry)
        self.assertIn("id: T188", registry)
        self.assertIn("第147轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区横向边界对称验证.py", test_readme)
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertEqual(digest(WITNESS), HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
