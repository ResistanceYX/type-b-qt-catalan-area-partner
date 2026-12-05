#!/usr/bin/env python3
"""第145轮：横向实际路径交换、自动跳量恒等式与正层号无限反例。"""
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

from typeb.core import research
from typeb.rowmotion import area_four_overflow_affine_ne_transport as ant
from typeb.rowmotion import area_four_overflow_horizontal_ne_commutation as hnc
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区横向NE交换.json"
VERIFIER = ROOT / "测试" / "只读面积四越区横向NE交换验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_horizontal_ne_commutation.py"
HASH = "bb7d8b8b65dedce71ce0d46dd30747de3ee2ce1bdfc365e42015116d5df346bc"
OLD_WITNESSES = {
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


class Round145Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = hnc.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 6781)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(self.main["metadata"]["round"], 145)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertFalse(self.main["metadata"]["saved_residual_audit_performed"])
        self.assertEqual(self.main["summary"], {
            "counterexample_nonzero_vertical_changes": 464,
            "counterexample_positions": 4640,
            "direct_actual_commuting_squares": 224,
            "direct_actual_shallow_paths": 165,
            "direct_positive_NE_squares": 147,
            "formula_commuting_squares": 95874,
            "formula_positive_NE_squares": 90972,
            "formula_shallow_states": 32509,
            "original_problem_solved": False,
            "saved_target_read": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_closed_factorization_and_actual_commuting_words(self) -> None:
        checked = 0
        for i in range(2, 8):
            for j in range(i + 1, i + 5):
                for age in range(4):
                    state = (i, j, age)
                    n = hnc.order(state)
                    birth = asow.birth_word(i, j)
                    suffix = "" if age == 0 else "EE" + "NE" * (age - 1)
                    vertical_suffix = hnc.vertical(state)[1]
                    word = asow.shallow_pair_word(i, j, age)
                    self.assertEqual(word, birth + suffix)
                    self.assertEqual(hnc.vertical(state)[1], "EE" if age == 0 else "NE")
                    for motion in hnc.MOTIONS:
                        if motion == "T_j" and i + 1 >= j:
                            continue
                        square = hnc.square_coordinates(motion, i, j, age)
                        p, u, h, end = (square[name] for name in ("P", "U", "H", "end"))
                        self.assertEqual(end, hnc.horizontal(motion, u))
                        self.assertEqual(end, hnc.vertical(h)[0])
                        end_word = asow.shallow_pair_word(*end)
                        self.assertEqual(asow.shallow_pair_word(*u),
                                         asow.shallow_pair_word(*p) + vertical_suffix)
                        self.assertEqual(end_word, asow.shallow_pair_word(*h) + vertical_suffix)
                        self.assertEqual(research.path_cells(end_word), asow.pair_cells(*end[:2]))
                        target = asf.cross_pair_target(hnc.order(end), *end[:2])
                        self.assertEqual(gsp.path_from_partition(hnc.order(end), target), end_word)
                        self.assertEqual(gsp.root_filter_partition(hnc.order(end), end_word), target)
                        checked += 1
        self.assertEqual(checked, 264)

    def test_03_jump_identity_holds_for_arbitrary_integer_rules(self) -> None:
        def unusual(i: int, j: int, age: int) -> int:
            return i * i * j - 3 * j * age + i * age * age + 7 * j

        rules = (hnc.naive_layer, hnc.two_bump_full_layer, hnc.c_layer, unusual)
        squares = 0
        for i in range(2, 8):
            for j in range(i + 1, i + 5):
                for age in range(4):
                    for motion in hnc.MOTIONS:
                        if motion == "T_j" and i + 1 >= j:
                            continue
                        for rule in rules:
                            row = hnc.jump_record(rule, motion, i, j, age)
                            self.assertEqual(row["holonomy"], 0)
                            self.assertEqual(row["vertical_jump_change"],
                                             row["horizontal_jump_change"])
                        squares += 1
        self.assertEqual(squares, 264)

    def test_04_j_independence_is_NE_invariant_horizontal_jump(self) -> None:
        nonzero_c = 0
        for i in range(2, 12):
            for j in range(i + 1, i + 8):
                for age in range(1, i + 3):
                    c_row = hnc.jump_record(hnc.c_layer, "T_i", i, j, age)
                    bump_row = hnc.jump_record(hnc.two_bump_full_layer, "T_i", i, j, age)
                    self.assertEqual(c_row["vertical_jump_change"],
                                     c_row["horizontal_jump_change"])
                    self.assertEqual(bump_row["vertical_jump_change"], 0)
                    self.assertEqual(bump_row["horizontal_jump_change"], 0)
                    nonzero_c += c_row["vertical_jump_change"] != 0
                    start = hnc.two_bump_full_layer(i, j, age)
                    end = hnc.two_bump_full_layer(i, j + 1, age)
                    self.assertEqual(end - start, 1)
        self.assertGreater(nonzero_c, 0)
        for i in range(2, 20):
            for age in range(1, i + 2):
                for j in (i + 1, i + 4):
                    self.assertEqual(hnc.two_bump_full_layer(i, j, age),
                                     ant.two_bump_layer(i, j, age))

    def test_05_c_family_positive_calibrated_uniform_and_closed_vertical(self) -> None:
        sequences = (lambda a: a % 2, lambda a: (a // 2) % 2, hnc.demo_c)
        positions = 0
        for c in sequences:
            for i in range(2, 14):
                for j in range(i + 1, i + 6):
                    y = j - i - 1
                    for age in range(i + 3):
                        k = hnc.c_layer(i, j, age, c)
                        h = hnc.c_correction(i, j, age, c)
                        if age <= i:
                            self.assertEqual(h, c(age) * y)
                            self.assertEqual(k, 2 * i + 1 + (1 - c(age)) * y)
                            self.assertGreaterEqual(k, 2 * i + 1)
                            self.assertEqual(hnc.c_layer(i, j, age + 1, c) - k,
                                             hnc.c_vertical_formula(i, j, age, c))
                        else:
                            self.assertEqual((h, k), (0, i + j))
                        positions += 1
                        for motion, expected in (("T_i", 1 - c(age)),
                                                 ("T_j", 1 + c(age)), ("T_g", 2)):
                            if motion == "T_j" and i + 1 >= j:
                                continue
                            if age <= i:
                                row = hnc.jump_record(lambda x, y, a: hnc.c_layer(x, y, a, c),
                                                      motion, i, j, age)
                                self.assertEqual(row["horizontal_before_after_vertical"][0], expected)
        self.assertEqual(positions, 1890)

    def test_06_exact_counterexample_and_actual_words(self) -> None:
        row = hnc.jump_record(hnc.c_layer, "T_i", 2, 4, 1)
        self.assertEqual(row["layers_P_U_H_end"], [6, 5, 7, 5])
        self.assertEqual(row["vertical_before_after_horizontal"], [-1, -2])
        self.assertEqual(row["horizontal_before_after_vertical"], [1, 0])
        self.assertEqual(row["vertical_jump_change"], -1)
        example = self.main["direct_path_certificate"]["examples"]["T_i"]
        self.assertEqual(example["words_P_U_H_end"], [
            "NNENENEENNEE", "NNENENEENNEENE",
            "NNENENEENENNEE", "NNENENEENENNEENE",
        ])
        self.assertEqual(example["orders_P_U_H_end"], [6, 7, 7, 8])
        for state in (row["P"], row["U"], row["H"], row["end"]):
            self.assertTrue(hnc.overflow(state))
            self.assertGreaterEqual(hnc.c_layer(*state), 1)

    def test_07_formula_counts_independent_small_census_and_deep_distinction(self) -> None:
        formula = self.main["formula_certificate"]
        self.assertEqual(formula["squares_by_motion"],
                         {"T_i": 32509, "T_j": 30856, "T_g": 32509})
        self.assertEqual(formula["positive_squares_by_motion"],
                         {"T_i": 30856, "T_j": 29260, "T_g": 30856})
        self.assertEqual(formula["c_rule_nonzero_T_i_vertical_jump_changes"], 2380)
        for max_order in range(3, 11):
            counts = {motion: [0, 0] for motion in hnc.MOTIONS}
            states = 0
            for n in range(3, max_order + 1):
                for i in range(2, n - 1):
                    for j in range(i + 1, n):
                        age = n - j - 1
                        states += 1
                        for motion in hnc.MOTIONS:
                            if motion == "T_j" and i + 1 >= j:
                                continue
                            counts[motion][0] += 1
                            counts[motion][1] += age >= 1
            if max_order == 10:
                self.assertEqual(states, 84)
                self.assertEqual(counts, {"T_i": [84, 56], "T_j": [56, 35],
                                          "T_g": [84, 56]})
        deep = self.main["counterexample_certificate"]["deep_horizontal_pair_lift_example"]
        self.assertEqual(deep["deep_partition"], [6, 4, 2, 1])
        self.assertEqual(deep["shallow_birth_partition"], [6, 4, 2])
        self.assertEqual((deep["deep_size"], deep["shallow_size"]), (13, 12))

    def test_08_direct_path_certificate_and_examples(self) -> None:
        direct = self.main["direct_path_certificate"]
        self.assertEqual(direct["actual_squares_by_motion"],
                         {"T_i": 84, "T_j": 56, "T_g": 84})
        self.assertEqual((direct["actual_positive_NE_squares_checked"],
                          direct["actual_birth_EE_squares_checked"]), (147, 77))
        self.assertEqual(set(direct["examples"]), set(hnc.MOTIONS))
        for example in direct["examples"].values():
            wp, wu, wh, we = example["words_P_U_H_end"]
            suffix = example["vertical_suffix"]
            self.assertEqual(wu, wp + suffix)
            self.assertEqual(we, wh + suffix)
            self.assertEqual(example["area_cells_P_H_end"][1],
                             example["area_cells_P_H_end"][2])

    def test_09_standard_library_replay_normal_optimized_and_tamper(self) -> None:
        for optimized in (False, True):
            result = run_replay(optimized)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('"field_by_field_replay": true', result.stdout)
            self.assertIn('"byte_for_byte_replay": true', result.stdout)
            self.assertIn('"project_module_imported": false', result.stdout)
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_commuting_squares"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(hnc.VerificationError):
                hnc.verify_witness(bad)
            rejected = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(rejected.returncode, 0)
            with self.assertRaises(hnc.VerificationError):
                hnc.write_new({}, bad)

    def test_10_project_verify_optimized_refusal_and_invalid_inputs(self) -> None:
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"formula_commuting_squares": 95874', result.stdout)
        optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                   env=environment(), text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        self.assertNotEqual(optimized.returncode, 0)
        invalid = [lambda: hnc.validate_state(1, 2, 0),
                   lambda: hnc.horizontal("bad", (2, 3, 0)),
                   lambda: hnc.horizontal("T_j", (2, 3, 0)),
                   lambda: hnc.c_correction(2, 3, -1),
                   lambda: hnc.c_overflow_layer_formula(2, 3, 3),
                   lambda: hnc.demo_c(-1)]
        for call in invalid:
            with self.assertRaises(ValueError):
                call()

    def test_11_ast_no_solver_no_target_and_integer_witness(self) -> None:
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

    def test_12_theorem_log_and_evidence_boundaries(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区横向NE交换.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第145轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理151.1", "定理151.2", "定理151.3", "151.9", "151.13",
                       "6, 5, 7, 5", "不增加数值约束", "额外对称性", HASH,
                       "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "显式无限反例族", "开发中纠错", HASH):
            self.assertIn(phrase, log)
        meta = self.main["metadata"]
        self.assertTrue(meta["arbitrary_order_actual_path_commutation_proved"])
        self.assertTrue(meta["positive_stable_calibrated_uniform_counterexample_constructed"])
        self.assertTrue(meta["stable_i_plus_j_calibration_remains_an_assumption"])
        self.assertFalse(meta["actual_target_assignment_identified"])
        self.assertFalse(meta["natural_area_partner_constructed"])
        self.assertFalse(meta["original_problem_solved"])

    def test_13_registration_navigation_and_quick_counts(self) -> None:
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T183", registry)
        self.assertIn("id: T184", registry)
        self.assertIn("第147轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区横向NE交换验证.py", test_readme)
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
