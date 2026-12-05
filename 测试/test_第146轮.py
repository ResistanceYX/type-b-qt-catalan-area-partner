#!/usr/bin/env python3
"""第146轮：横向年龄不变分类、最后越区尖峰与完整对称坍缩。"""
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

from typeb.rowmotion import area_four_overflow_horizontal_age_invariance as hai
from typeb.rowmotion import area_four_overflow_horizontal_ne_commutation as hnc
from typeb.rowmotion import area_four_shallow_overflow_window as asow

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区横向年龄不变.json"
VERIFIER = ROOT / "测试" / "只读面积四越区横向年龄不变验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_horizontal_age_invariance.py"
HASH = "da1b4bd2ae9759f17fc10b22bfda389c6fabf6c8563e61e89e134b991f9c65a1"
OLD_WITNESSES = {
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


class Round146Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = hai.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 6005)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(self.main["metadata"]["round"], 146)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertFalse(self.main["metadata"]["saved_residual_audit_performed"])
        self.assertFalse(self.main["metadata"]["solver_used"])
        self.assertEqual(self.main["summary"], {
            "direct_actual_shallow_paths": 165,
            "direct_nonaffine_NE_jumps": [2, 1, 1],
            "formula_full_Tj_age_invariant_squares": 30856,
            "formula_interior_NE_edges": 17487,
            "formula_last_overflow_edges": 784,
            "formula_nonzero_demo_spikes": 784,
            "formula_overflow_states": 18271,
            "formula_shallow_states": 32509,
            "formula_spiked_Tj_age_changes": 1485,
            "original_problem_solved": False,
            "saved_target_read": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_three_point_recovery_and_general_normal_form(self) -> None:
        def omega(age: int) -> int:
            return age * age - 5 * age + 2

        def alpha(age: int) -> int:
            return (-1) ** age * (age + 2)

        def beta(age: int) -> int:
            return age % 3 - 1

        def rule(i: int, j: int, age: int) -> int:
            return hai.layer(i, j, age, omega, alpha, beta)

        positions = 0
        for age in range(11):
            self.assertEqual(hai.recovered_parameters(rule, age),
                             (omega(age), alpha(age), beta(age)))
            r = hai.anchor(age)
            for i in range(r, r + 5):
                for j in range(i + 1, r + 8):
                    observed = i + j - rule(i, j, age)
                    expected = (omega(age) + alpha(age) * (i - r) +
                                beta(age) * (j - r - 1))
                    self.assertEqual(observed, expected)
                    positions += 1
        self.assertEqual(positions, 275)
        normal = self.main["normal_form_certificate"]
        self.assertEqual(normal["ages_with_three_point_parameter_recovery"], 13)
        self.assertEqual(normal["normal_form_positions_checked"], 546)
        self.assertEqual(normal["interior_affine_NE_edges_checked"], 80)
        self.assertEqual(normal["last_overflow_boundary_edges_checked"], 11)

    def test_03_Ti_age_invariance_and_nonzero_beta_failure(self) -> None:
        checked = 0
        for rule in (hai.general_layer, hai.spike_layer, hai.full_layer):
            for i in range(2, 11):
                for j in range(i + 1, i + 5):
                    for age in range(i + 3):
                        state = i, j, age
                        self.assertEqual(hai.horizontal_jump(rule, "T_i", state), 1)
                        self.assertEqual(hai.horizontal_age_change(rule, "T_i", state), 0)
                        checked += 1
        self.assertEqual(checked, 972)

        def bad_beta(age: int) -> int:
            return int(age == 2)

        def bad_rule(i: int, j: int, age: int) -> int:
            return hai.layer(i, j, age, hai.zero, hai.zero, bad_beta)

        state = (2, 3, 2)
        before = hai.horizontal_jump(bad_rule, "T_i", state)
        after = hai.horizontal_jump(bad_rule, "T_i", (2, 3, 3))
        self.assertEqual((before, after), (0, 1))
        self.assertEqual(hai.horizontal_age_change(bad_rule, "T_i", state), 1)
        self.assertEqual(hai.recovered_parameters(bad_rule, 2), (0, 0, 1))

    def test_04_positivity_criterion_positive_and_negative_examples(self) -> None:
        def negative_parameters(age: int) -> int:
            return -7 - age

        def valid_rule(i: int, j: int, age: int) -> int:
            return hai.layer(i, j, age, negative_parameters, negative_parameters,
                             hai.zero)

        for i in range(2, 12):
            for j in range(i + 1, i + 5):
                for age in range(i + 3):
                    self.assertGreaterEqual(valid_rule(i, j, age), 1)

        def bad_omega(age: int) -> int:
            return 11 if age == 5 else 0

        def bad_omega_rule(i: int, j: int, age: int) -> int:
            return hai.layer(i, j, age, bad_omega, hai.zero, hai.zero)

        self.assertEqual(bad_omega_rule(5, 6, 5), 0)

        def bad_alpha(age: int) -> int:
            return 3

        def bad_alpha_omega(age: int) -> int:
            return 2 * hai.anchor(age)

        def bad_alpha_rule(i: int, j: int, age: int) -> int:
            return hai.layer(i, j, age, bad_alpha_omega, bad_alpha, hai.zero)

        self.assertEqual(bad_alpha_rule(5, 6, 4), 0)
        for age in range(31):
            r = hai.anchor(age)
            self.assertGreaterEqual(2 * r + 1 - hai.spike_omega(age), 1)
            self.assertLessEqual(hai.spike_omega(age), 2 * r)

    def test_05_interior_affine_boundary_spike_and_zero_spike_subclass(self) -> None:
        checked = interior = boundary = 0
        for age in range(10):
            r = hai.anchor(age)
            u, v = hai.interior_update_parameters(age, hai.general_omega,
                                                  hai.general_alpha)
            for i in range(r, r + 7):
                state = (i, i + 1, age)
                observed = hai.vertical_jump(hai.general_layer, state)
                self.assertEqual(observed, hai.vertical_closed_formula(
                    i, i + 1, age, hai.general_omega, hai.general_alpha))
                if age < i:
                    self.assertEqual(observed, u + i * v)
                    interior += 1
                else:
                    spike = hai.boundary_spike(age, hai.general_omega,
                                               hai.general_alpha)
                    self.assertEqual(observed, u + i * v + spike)
                    self.assertEqual(observed, hai.general_omega(age))
                    boundary += 1
                checked += 1
        self.assertEqual((checked, interior, boundary), (70, 62, 8))

        def omega(age: int) -> int:
            return (0, -2, 5)[age] if age < 3 else 1

        def alpha(age: int) -> int:
            return 1

        def rule(i: int, j: int, age: int) -> int:
            return hai.layer(i, j, age, omega, alpha, hai.zero)

        for age in range(1, 9):
            u, v = hai.interior_update_parameters(age, omega, alpha)
            for i in range(max(2, age), age + 5):
                observed = hai.vertical_jump(rule, (i, i + 1, age))
                self.assertEqual(observed, u + i * v)
                if age >= 2:
                    self.assertEqual(hai.boundary_spike(age, omega, alpha), 0)
        for age in range(2, 12):
            self.assertEqual(hai.boundary_spike(age, hai.spike_omega, hai.zero), 1)

    def test_06_nonaffine_actual_path_triple_and_words(self) -> None:
        direct = self.main["direct_path_certificate"]
        triple = direct["nonaffine_age2_NE_triple"]
        self.assertEqual([row["old_layer"] for row in triple], [6, 7, 8])
        self.assertEqual([row["new_layer"] for row in triple], [8, 8, 9])
        self.assertEqual([row["NE_jump"] for row in triple], [2, 1, 1])
        self.assertEqual([row["old_is_last_overflow"] for row in triple],
                         [True, False, False])
        self.assertEqual(direct["age2_interior_affine_parameters_u_v"], [1, 0])
        self.assertEqual(direct["age2_last_overflow_spike"], 1)
        expected_words = [
            ("NNENENEENENENNEENE", "NNENENEENENENNEENENE"),
            ("NNENEENNEENENNEENE", "NNENEENNEENENNEENENE"),
            ("NNENEENENNEENNEENE", "NNENEENENNEENNEENENE"),
        ]
        for row, words in zip(triple, expected_words):
            self.assertEqual((row["old_word"], row["new_word"]), words)
            self.assertEqual(row["new_word"], row["old_word"] + "NE")
            self.assertEqual((row["old_order"], row["new_order"]), (9, 10))
        # The two interior jumps force u=1,v=0; that line predicts 1, not 2, at i=2.
        v = triple[2]["NE_jump"] - triple[1]["NE_jump"]
        u = triple[1]["NE_jump"] - 3 * v
        self.assertEqual((u, v), (1, 0))
        self.assertNotEqual(u + 2 * v, triple[0]["NE_jump"])

    def test_07_Tj_counterexample_and_arbitrary_full_early_rules(self) -> None:
        example = self.main["direct_path_certificate"]["Tj_age_variance_example"]
        self.assertEqual(example["orders_P_H_UP_UH"], [7, 7, 8, 8])
        self.assertEqual(example["layers_P_H_UP_UH"], [4, 5, 6, 6])
        self.assertEqual(example["Tj_jump_before_after_NE"], [1, 0])
        self.assertEqual(hai.horizontal_age_change(hai.spike_layer, "T_j",
                                                    (2, 4, 2)), -1)

        for early in ((0, 1, 2), (4, 4, 4), (-3, 2, -8)):
            def omega(age: int, values=early) -> int:
                return values[age] if age < 3 else 0

            def rule(i: int, j: int, age: int) -> int:
                return hai.layer(i, j, age, omega, hai.zero, hai.zero)

            for i in range(2, 10):
                for j in range(i + 1, i + 4):
                    for age in range(i + 3):
                        state = i, j, age
                        self.assertGreaterEqual(rule(*state), 1)
                        for motion in hai.MOTIONS:
                            if motion == "T_j" and i + 1 >= j:
                                continue
                            naive = 2 if motion == "T_g" else 1
                            self.assertEqual(hai.horizontal_jump(rule, motion, state), naive)
                            self.assertEqual(hai.horizontal_age_change(rule, motion, state), 0)
                        observed = hai.vertical_jump(rule, state)
                        expected = (early[0] - early[1] if age == 0 else
                                    early[1] - early[2] if age == 1 else
                                    early[2] if age == 2 and age <= i else 0)
                        self.assertEqual(observed, expected)
            for age, value in enumerate(early):
                self.assertEqual(rule(2, 3, age), 5 - value)

        def too_large(age: int) -> int:
            return 5 if age == 0 else 0

        self.assertEqual(hai.layer(2, 3, 0, too_large, hai.zero, hai.zero), 0)

    def test_08_formula_counts_and_independent_small_census(self) -> None:
        formula = self.main["formula_certificate"]
        self.assertEqual(formula["shallow_states_checked"], 32509)
        self.assertEqual(formula["overflow_states_checked"], 18271)
        self.assertEqual(formula["stable_states_checked"], 14238)
        self.assertEqual(formula["interior_affine_NE_edges_checked"], 17487)
        self.assertEqual(formula["last_overflow_boundary_edges_checked"], 784)
        self.assertEqual(formula["nonzero_demo_boundary_spikes_checked"], 784)
        self.assertEqual(formula["spike_rule_nonzero_Tj_horizontal_age_changes"], 1485)
        self.assertEqual(formula["full_rule_Tj_age_invariant_squares"], 30856)
        states = 0
        for n in range(3, 13):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    states += 1
                    word = asow.shallow_pair_word(i, j, age)
                    self.assertEqual(hnc.order((i, j, age)), n)
                    self.assertEqual(hai.spike_layer(i, j, age) >= 1, True)
                    self.assertEqual(hai.full_layer(i, j, age) >= 1, True)
                    self.assertEqual(len(word), 2 * n)
        self.assertEqual(states, 165)
        self.assertEqual(self.main["direct_path_certificate"]["actual_shallow_paths_checked"],
                         states)

    def test_09_standard_library_replay_normal_optimized_and_tamper(self) -> None:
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
            raw["summary"]["formula_last_overflow_edges"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(hai.VerificationError):
                hai.verify_witness(bad)
            rejected = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(rejected.returncode, 0)
            with self.assertRaises(hai.VerificationError):
                hai.write_new({}, bad)

    def test_10_project_verify_optimized_refusal_and_invalid_inputs(self) -> None:
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"formula_last_overflow_edges": 784', result.stdout)
        optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                   env=environment(), text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        self.assertNotEqual(optimized.returncode, 0)
        invalid = [lambda: hai.validate_age(-1),
                   lambda: hai.validate_state(1, 2, 0),
                   lambda: hai.horizontal_jump(hai.spike_layer, "bad", (2, 3, 0)),
                   lambda: hai.horizontal_jump(hai.spike_layer, "T_j", (2, 3, 0)),
                   lambda: hai.boundary_spike(1, hai.spike_omega, hai.zero),
                   lambda: hai.correction(2, 3, 0, lambda age: 1.0,
                                          hai.zero, hai.zero),
                   lambda: hai.full_omega(-1)]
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
        theorem = (ROOT / "文档" / "定理" /
                   "面积四越区横向年龄不变与边界尖峰.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第146轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理152.1", "定理152.2", "定理152.3", "152.11", "152.16",
                       "稳定到越区的跨界方块", "(2,1,1)", "原问题仍未解决", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "开发中纠错", "稳定→越区", "不读取保存目标", HASH):
            self.assertIn(phrase, log)
        meta = self.main["metadata"]
        self.assertTrue(meta["Ti_age_invariance_classified_arbitrary_order"])
        self.assertTrue(meta["positive_nonaffine_explicit_rule_constructed"])
        self.assertTrue(meta["full_Ti_Tj_age_invariance_collapses_to_early_ages"])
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
        self.assertIn("id: T185", registry)
        self.assertIn("id: T186", registry)
        self.assertIn("第147轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区横向年龄不变验证.py", test_readme)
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
