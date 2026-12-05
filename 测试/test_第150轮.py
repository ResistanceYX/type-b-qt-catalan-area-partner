#!/usr/bin/env python3
"""第150轮：后缀控制超额、正性与输运、北步激活及非仿射机制。"""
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

from typeb.rowmotion import area_four_overflow_boundary_symmetry as obs
from typeb.rowmotion import area_four_overflow_horizontal_age_invariance as hai
from typeb.rowmotion import area_four_overflow_nonaffine_saturation_envelope as nse
from typeb.rowmotion import area_four_overflow_suffix_north_activation as sna

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区后缀北步激活.json"
VERIFIER = ROOT / "测试" / "只读面积四越区后缀北步激活验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_suffix_north_activation.py"
HASH = "45306b16c02944f2ae67b09e032112d70e66fc87bab2fb0837057bd0b406436a"
OLD_WITNESSES = {
    "面积四越区非仿射饱和包络.json": "59708a4b79de49b746ffb3a3fdc375a3a1c38f32abd49545fd56f005943b228a",
    "面积四越区顶层饱和几何.json": "a8401a5b092f7b604d15b8eaf235bf95b18329ef48b96a2bb73233f56e572073",
    "面积四越区横向边界对称.json": "ad3af8be296208b39453a9599b37d8c1d3e21aace5faf8bd57429473f021ae6d",
    "面积四越区横向年龄不变.json": "da1b4bd2ae9759f17fc10b22bfda389c6fabf6c8563e61e89e134b991f9c65a1",
    "面积四越区仿射NE输运.json": "44dae94ed390945cf32d0384d8fab2f499febe749759dcfa093a5ae505b4074e",
    "面积四越区仿射NE输运有限审计.json": "e51f884ad0c62be72248bab6d118789ad545fecf56f10ef5b8c5e59a3ca3e1c8",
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


class Round150Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = sna.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 9525)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(self.main["metadata"]["round"], 150)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertFalse(self.main["metadata"]["saved_target_compared"])
        self.assertFalse(self.main["metadata"]["saved_residual_audit_performed"])
        self.assertFalse(self.main["metadata"]["solver_used"])
        self.assertEqual(self.main["summary"], {
            "direct_actual_complete_Tj_squares": 84,
            "direct_actual_shallow_paths": 165,
            "direct_north_activated_paths": 50,
            "formula_nonaffine_age_triples": 27,
            "formula_north_activated_support_states": 15022,
            "formula_states": 32509,
            "generic_sequence_state_checks": 1365,
            "original_problem_solved": False,
            "saved_target_read": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_suffix_control_envelope_positivity_and_stable_calibration(self) -> None:
        checked = 0
        for n in range(3, 17):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    suffix = sna.suffix_text(age)
                    self.assertEqual(suffix, "" if age == 0 else "EE" + "NE" * (age - 1))
                    self.assertEqual(sna.suffix_has_north(age), age >= 2)
                    self.assertEqual(sna.north_c(age), int(age >= 2))
                    correction = (0 if age > i else i - age + 1 + sna.north_c(age))
                    value = sna.north_layer(*state)
                    self.assertEqual(sna.north_correction(*state), correction)
                    self.assertEqual(value, i + j - correction)
                    self.assertEqual(value, sna.north_direct_layer(*state))
                    self.assertEqual(value, nse.envelope_layer(
                        i, j, age, sna.north_omega, sna.one))
                    self.assertGreaterEqual(value, 1)
                    self.assertEqual(hai.horizontal_jump(sna.north_layer, "T_i", state), 1)
                    if age > i:
                        self.assertEqual((value, correction), (i + j, 0))
                    checked += 1
        self.assertEqual(checked, 455)
        self.assertEqual([sna.north_omega(a) for a in range(8)], [3, 2, 2, 2, 2, 2, 2, 2])
        for age in range(31):
            bound = hai.anchor(age) + age - 1
            self.assertEqual(sna.positivity_age_bound(age, sna.north_c), bound)
            self.assertTrue(sna.positive_at_age(age, sna.north_c))
            maximal = lambda a, b=bound: b if a == age else 0
            self.assertTrue(sna.positive_at_age(age, maximal))
            self.assertEqual(sna.controlled_layer(hai.anchor(age), hai.anchor(age) + 1,
                                                  age, maximal), 1)
        bad = lambda age: 4 if age == 2 else 0
        self.assertFalse(sna.positive_at_age(2, bad))
        self.assertEqual(sna.controlled_layer(2, 3, 2, bad), 0)

    def test_03_generic_transport_and_four_region_formulas(self) -> None:
        checked = squares = 0
        sequences = (sna.north_c, sna.only_two_c, sna.only_three_c)
        for c in sequences:
            for n in range(3, 17):
                for i in range(2, n - 1):
                    for j in range(i + 1, n):
                        age = n - j - 1
                        state = i, j, age
                        rule = lambda x, y, a, fun=c: sna.controlled_layer(x, y, a, fun)
                        omega = lambda a, fun=c: sna.base_omega(a, fun)
                        self.assertEqual(hai.vertical_jump(rule, state),
                                         sna.vertical_formula(i, j, age, c))
                        self.assertEqual(hai.vertical_jump(rule, state),
                                         nse.generic_vertical_formula(i, j, age, omega, sna.one))
                        self.assertEqual(hai.horizontal_jump(rule, "T_i", state), 1)
                        self.assertEqual(hai.horizontal_jump(rule, "T_g", state),
                                         sna.horizontal_formula("T_g", i, j, age, c))
                        if j >= i + 2:
                            self.assertEqual(hai.horizontal_jump(rule, "T_j", state),
                                             sna.horizontal_formula("T_j", i, j, age, c))
                            change = obs.observed_tj_age_change(rule, state)
                            self.assertEqual(change, sna.tj_age_change_formula(i, j, age, c))
                            self.assertEqual(change, nse.generic_tj_age_change(
                                i, j, age, omega, sna.one))
                            self.assertEqual(hai.horizontal_age_change(rule, "T_g", state), change)
                            squares += 1
                        checked += 1
        self.assertEqual((checked, squares), (1365, 1092))

    def test_04_round144_membership_criterion_and_boundary_examples(self) -> None:
        self.assertEqual([sna.round144_affine_age(a, sna.north_c) for a in range(9)],
                         [True, True, False, False, False, False, False, False, False])
        self.assertTrue(all(sna.round144_affine_age(a, sna.only_two_c) for a in range(20)))
        self.assertFalse(sna.round144_affine_age(2, sna.only_three_c))
        self.assertTrue(sna.round144_affine_age(3, sna.only_three_c))
        for c in (sna.north_c, sna.only_two_c, sna.only_three_c):
            for age in range(2, 15):
                j = age + 3
                triple = [sna.vertical_formula(i, j, age, c)
                          for i in (age, age + 1, age + 2)]
                self.assertEqual(triple[0] - 2 * triple[1] + triple[2],
                                 sna.c_value(c, age + 1))
                self.assertEqual(sna.round144_affine_age(age, c), triple[1] == triple[0])
        self.assertEqual([sna.vertical_formula(i, 6, 2, sna.north_c) for i in (2, 3, 4)],
                         [2, 1, 1])
        self.assertEqual([sna.vertical_formula(i, 6, 2, sna.only_two_c) for i in (2, 3, 4)],
                         [2, 2, 2])
        self.assertEqual([sna.vertical_formula(i, 6, 2, sna.only_three_c) for i in (2, 3, 4)],
                         [1, 0, 0])

    def test_05_north_vertical_formula_and_arbitrary_age_triples(self) -> None:
        for n in range(3, 23):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    if age > i:
                        expected = 0
                    elif age == 0:
                        expected = 1
                    elif age == 1:
                        expected = 0
                    elif age == i:
                        expected = 2
                    else:
                        expected = 1
                    self.assertEqual(hai.vertical_jump(sna.north_layer, state), expected)
                    self.assertEqual(sna.north_vertical_formula(*state), expected)
        triples = self.main["formula_certificate"]["north_nonaffine_triples"]
        self.assertEqual(len(triples), 27)
        for age, record in zip(range(2, 29), triples):
            self.assertEqual(record, {"age": age, "j": age + 3,
                                      "vertical_jumps": [2, 1, 1]})

    def test_06_north_horizontal_jumps_and_symmetry_regions(self) -> None:
        checked = squares = 0
        for n in range(3, 17):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    expected_tg = 1 if age <= i else 0 if age == i + 1 else 2
                    self.assertEqual(hai.horizontal_jump(sna.north_layer, "T_g", state),
                                     expected_tg)
                    self.assertEqual(sna.north_horizontal_formula("T_g", *state), expected_tg)
                    if j >= i + 2:
                        kind = obs.tj_square_kind(*state)
                        expected_tj = {"interior": 0, "last": 0,
                                       "cross": -1, "stable": 1}[kind]
                        expected_change = {"interior": 0, "last": -1,
                                           "cross": 2, "stable": 0}[kind]
                        self.assertEqual(hai.horizontal_jump(sna.north_layer, "T_j", state),
                                         expected_tj)
                        self.assertEqual(sna.north_horizontal_formula("T_j", *state), expected_tj)
                        self.assertEqual(obs.observed_tj_age_change(sna.north_layer, state),
                                         expected_change)
                        self.assertEqual(sna.north_tj_age_change_formula(*state), expected_change)
                        squares += 1
                    checked += 1
        self.assertEqual((checked, squares), (455, 364))

    def test_07_formula_census_counts_and_generic_samples(self) -> None:
        formula = self.main["formula_certificate"]
        self.assertEqual(formula["source_orders"], [3, 60])
        self.assertEqual((formula["states"], formula["overflow_states"],
                          formula["stable_states"], formula["north_activated_support_states"]),
                         (32509, 18271, 14238, 15022))
        self.assertEqual((formula["envelope_layer_checks"], formula["stable_calibration_checks"],
                          formula["vertical_edges_checked"], formula["Ti_edges_checked"],
                          formula["Tj_squares_checked"], formula["Tg_squares_checked"]),
                         (32509, 14238, 32509, 32509, 30856, 32509))
        self.assertEqual(formula["vertical_jump_counts"], {"0": 15834, "1": 15891, "2": 784})
        self.assertEqual(formula["Tj_jump_counts"], {"-1": 729, "0": 17374, "1": 12753})
        self.assertEqual(formula["Tg_jump_counts"], {"0": 756, "1": 18271, "2": 13482})
        self.assertEqual(formula["Tj_age_changes_by_kind"], {
            "interior": {"0": 16618}, "last": {"-1": 756},
            "cross": {"2": 729}, "stable": {"0": 12753}})
        self.assertEqual(formula["generic_sequence_state_checks"], 1365)
        self.assertEqual(formula["generic_sequence_Tj_square_checks"], 1092)
        self.assertEqual(formula["generic_sequence_positivity_age_checks"], 183)
        self.assertEqual(formula["generic_sequence_affine_classification_age_checks"], 27)
        self.assertEqual(formula["sample_age2_vertical_triples"], {
            "north": [2, 1, 1], "only_two": [2, 2, 2], "only_three": [1, 0, 0]})
        self.assertEqual(formula["positivity_bound_sharp_nonpositive_example"],
                         {"state": [2, 3, 2], "c2": 4, "layer": 0})

    def test_08_actual_paths_words_squares_and_vertical_certificate(self) -> None:
        direct = self.main["direct_path_certificate"]
        self.assertEqual(direct["path_orders_validated"], [3, 12])
        self.assertEqual(direct["square_source_orders"], [3, 11])
        self.assertEqual(direct["actual_shallow_paths_checked"], 165)
        self.assertEqual(direct["actual_north_activated_paths"], 50)
        self.assertEqual(direct["actual_vertical_jump_counts"], {"0": 70, "1": 79, "2": 16})
        self.assertEqual(direct["actual_complete_Tj_squares_checked"], 84)
        self.assertEqual((direct["actual_birth_EE_squares"], direct["actual_positive_NE_squares"]),
                         (28, 56))
        self.assertEqual(direct["actual_squares_by_kind"],
                         {"interior": 62, "last": 9, "cross": 6, "stable": 7})
        self.assertEqual(direct["actual_Tj_age_changes_by_kind"], {
            "interior": {"0": 62}, "last": {"-1": 9},
            "cross": {"2": 6}, "stable": {"0": 7}})
        triple = direct["north_nonaffine_vertical_actual_path_triple"]
        self.assertEqual([item["vertical_jump"] for item in triple], [2, 1, 1])
        self.assertEqual([item["layers_before_after"] for item in triple],
                         [[6, 8], [6, 7], [6, 7]])
        self.assertEqual(len({item["source"]["word"] for item in triple}), 3)
        self.assertTrue(direct["path_word_suffix_area_cells_and_partition_inverse_checked"])
        self.assertTrue(direct["finite_replay_is_not_the_arbitrary_order_proof"])

    def test_09_representative_squares_and_round149_separation(self) -> None:
        direct = self.main["direct_path_certificate"]
        interior = direct["north_interior_invariant_square"]
        last = direct["north_last_overflow_failure_square"]
        cross = direct["north_cross_change_two_square"]
        self.assertEqual(interior["layers_P_H_UP_UH"], [4, 4, 4, 4])
        self.assertEqual(interior["Tj_age_change"], 0)
        self.assertEqual(last["layers_P_H_UP_UH"], [4, 4, 6, 5])
        self.assertEqual(last["Tj_age_change"], -1)
        self.assertEqual(cross["layers_P_H_UP_UH"], [6, 5, 6, 7])
        self.assertEqual(cross["Tj_age_change"], 2)
        self.assertEqual(direct["round149_spike_interior_layers_for_contrast"], [4, 4, 4, 5])
        self.assertEqual([nse.spike_composite_layer(*state) for state in
                          ((2, 4, 1), (3, 4, 1), (2, 4, 2), (3, 4, 2))], [4, 4, 4, 5])
        self.assertEqual(obs.observed_tj_age_change(nse.spike_composite_layer, (2, 4, 1)), 1)
        meta = self.main["metadata"]
        self.assertTrue(meta["north_support_selected_by_actual_suffix_geometry"])
        self.assertFalse(meta["unit_amplitude_forced_by_actual_geometry"])
        self.assertTrue(meta["north_rule_inside_round146_fixed_age_affine_class"])
        self.assertTrue(meta["north_rule_outside_round144_longitudinal_affine_class"])
        self.assertFalse(meta["round149_symmetric_collapse_hypotheses_hold_for_north_rule"])
        self.assertFalse(meta["old_round144_order9_obstruction_covers_north_rule"])

    def test_10_independent_normal_optimized_replay_and_tamper_rejection(self) -> None:
        for optimized in (False, True):
            result = run_replay(optimized)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(HASH, result.stdout)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_states"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False, sort_keys=True,
                                      separators=(",", ":")) + "\n", encoding="utf-8")
            result = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("mismatch", result.stderr)
            wrong_hash = run_replay(witness=WITNESS, hashes=True)
            self.assertEqual(wrong_hash.returncode, 0, wrong_hash.stderr)

    def test_11_project_verify_optimized_refusal_and_invalid_inputs(self) -> None:
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"formula_states": 32509', result.stdout)
        optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                   env=environment(), text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        self.assertNotEqual(optimized.returncode, 0)
        invalid = [lambda: sna.suffix_text(-1),
                   lambda: sna.c_value(lambda age: -1, 0),
                   lambda: sna.controlled_layer(1, 3, 0, sna.north_c),
                   lambda: sna.horizontal_formula("bad", 2, 3, 0, sna.north_c),
                   lambda: sna.horizontal_formula("T_j", 2, 3, 0, sna.north_c),
                   lambda: sna.tj_age_change_formula(2, 3, 0, sna.north_c)]
        for call in invalid:
            with self.assertRaises(ValueError):
                call()
        with self.assertRaises(sna.VerificationError):
            sna.write_new({}, WITNESS)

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
                   "面积四越区后缀北步激活.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第150轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理156.1", "定理156.2", "定理156.3", "定理156.4",
                       "156.19", "最后越区稳定截断", "原问题", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "开发纠错", "不读取保存目标",
                       "equal True", HASH):
            self.assertIn(phrase, log)
        meta = self.main["metadata"]
        self.assertTrue(meta["suffix_controlled_positivity_criterion_proved_arbitrary_order"])
        self.assertTrue(meta["suffix_controlled_transport_proved_arbitrary_order"])
        self.assertTrue(meta["round144_membership_criterion_proved_arbitrary_order"])
        self.assertFalse(meta["actual_target_assignment_identified"])
        self.assertFalse(meta["actual_individual_target_exponents_identified"])
        self.assertFalse(meta["natural_area_partner_constructed"])
        self.assertFalse(meta["original_problem_solved"])

    def test_13_registration_navigation_and_quick_counts(self) -> None:
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T193", registry)
        self.assertIn("id: T194", registry)
        self.assertIn("第150轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区后缀北步激活验证.py", test_readme)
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
