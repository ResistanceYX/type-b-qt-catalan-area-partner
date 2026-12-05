#!/usr/bin/env python3
"""第151轮：可加北步计数、层号坍缩、纵向末边集中及四区域输运。"""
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
from typeb.rowmotion import area_four_overflow_suffix_north_count as snc

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区后缀北步计数.json"
VERIFIER = ROOT / "测试" / "只读面积四越区后缀北步计数验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_suffix_north_count.py"
HASH = "7288364be42e62b38b72b46ee2d57a6e519b9d3225655bcf50453fc0b74c61f9"
OLD_WITNESSES = {
    "面积四越区后缀北步激活.json": "45306b16c02944f2ae67b09e032112d70e66fc87bab2fb0837057bd0b406436a",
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
               expected_hash: str | None = HASH) -> subprocess.CompletedProcess:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += [str(VERIFIER), "--witness", str(witness)]
    if expected_hash is not None:
        command += ["--sha256", expected_hash]
    return subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)


class Round151Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = snc.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 12112)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(self.main["metadata"]["round"], 151)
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
            "formula_overflow_north_excess_sum": 113680,
            "formula_states": 32509,
            "formula_unit_activation_differing_states": 13482,
            "original_problem_solved": False,
            "saved_target_read": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_additive_suffix_count_collapse_and_envelope(self) -> None:
        for age in range(41):
            suffix = snc.suffix_text(age)
            self.assertEqual(suffix, "" if age == 0 else "EE" + "NE" * (age - 1))
            self.assertEqual(snc.suffix_north_count(age), max(0, age - 1))
            self.assertEqual(snc.count_c(age), suffix.count("N"))
            self.assertTrue(sna.positive_at_age(age, snc.count_c))
        self.assertEqual([snc.count_omega(age) for age in range(9)],
                         [3, 2, 2, 3, 4, 5, 6, 7, 8])
        checked = 0
        for n in range(3, 23):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    correction = 0 if age > i else i + 1 if age == 0 else i
                    value = i + j if age > i else j - int(age == 0)
                    self.assertEqual(snc.count_correction(*state), correction)
                    self.assertEqual(snc.collapsed_correction(*state), correction)
                    self.assertEqual(snc.count_layer(*state), value)
                    self.assertEqual(snc.collapsed_layer(*state), value)
                    self.assertEqual(value, nse.envelope_layer(
                        i, j, age, snc.count_omega, sna.one))
                    self.assertGreaterEqual(value, 1)
                    self.assertEqual(hai.horizontal_jump(snc.count_layer, "T_i", state), 1)
                    self.assertEqual(value - sna.north_layer(*state),
                                     snc.unit_contrast(*state))
                    self.assertEqual(snc.unit_contrast(*state),
                                     2 - age if 2 <= age <= i else 0)
                    checked += 1
        self.assertEqual(checked, 1330)

    def test_03_vertical_concentration_and_arbitrary_age_triples(self) -> None:
        checked = 0
        for n in range(3, 24):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    expected = 1 if age == 0 else age if age == i and age >= 2 else 0
                    self.assertEqual(hai.vertical_jump(snc.count_layer, state), expected)
                    self.assertEqual(snc.count_vertical_formula(*state), expected)
                    self.assertEqual(snc.concentrated_vertical_formula(*state), expected)
                    self.assertEqual(expected, nse.generic_vertical_formula(
                        i, j, age, snc.count_omega, sna.one))
                    checked += 1
        self.assertEqual(checked, 1540)
        triples = self.main["formula_certificate"]["north_count_nonaffine_triples"]
        self.assertEqual(len(triples), 27)
        for age, record in zip(range(2, 29), triples):
            j = age + 3
            triple = [snc.count_vertical_formula(i, j, age)
                      for i in (age, age + 1, age + 2)]
            self.assertEqual(triple, [age, 0, 0])
            self.assertEqual(triple[0] - 2 * triple[1] + triple[2], age)
            self.assertEqual(record, {"age": age, "j": j,
                                      "vertical_jumps": [age, 0, 0],
                                      "layers_before_after": [[j, j + age], [j, j], [j, j]]})
        self.assertEqual([sna.round144_affine_age(age, snc.count_c)
                          for age in range(9)],
                         [True, True, False, False, False, False, False, False, False])

    def test_04_horizontal_jumps_and_four_region_age_changes(self) -> None:
        checked = squares = 0
        for n in range(3, 18):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    expected_tg = 1 if age <= i else 2 - age if age == i + 1 else 2
                    self.assertEqual(hai.horizontal_jump(snc.count_layer, "T_g", state),
                                     expected_tg)
                    self.assertEqual(snc.count_horizontal_formula("T_g", *state), expected_tg)
                    if j >= i + 2:
                        kind = obs.tj_square_kind(*state)
                        expected_tj = (0 if age <= i else 1 - age
                                       if age == i + 1 else 1)
                        expected_change = {"interior": 0, "last": -age,
                                           "cross": age, "stable": 0}[kind]
                        self.assertEqual(hai.horizontal_jump(snc.count_layer, "T_j", state),
                                         expected_tj)
                        self.assertEqual(snc.count_horizontal_formula("T_j", *state), expected_tj)
                        self.assertEqual(obs.observed_tj_age_change(snc.count_layer, state),
                                         expected_change)
                        self.assertEqual(snc.count_tj_age_change_formula(*state), expected_change)
                        self.assertEqual(hai.horizontal_age_change(
                            snc.count_layer, "T_g", state), expected_change)
                        squares += 1
                    checked += 1
        self.assertEqual((checked, squares), (560, 455))

    def test_05_formula_census_and_complete_jump_counts(self) -> None:
        formula = self.main["formula_certificate"]
        self.assertEqual(formula["source_orders"], [3, 60])
        self.assertEqual((formula["states"], formula["overflow_states"],
                          formula["stable_states"], formula["north_activated_support_states"]),
                         (32509, 18271, 14238, 15022))
        self.assertEqual((formula["overflow_north_excess_sum"],
                          formula["unit_activation_differing_states"]), (113680, 13482))
        self.assertEqual((formula["envelope_layer_checks"], formula["stable_calibration_checks"],
                          formula["vertical_edges_checked"], formula["Ti_edges_checked"],
                          formula["Tj_squares_checked"], formula["Tg_squares_checked"]),
                         (32509, 14238, 32509, 32509, 30856, 32509))
        vertical = {"0": 30072, "1": 1653}
        vertical.update({str(age): 59 - 2 * age for age in range(2, 30)})
        tj = {"0": 17374, "1": 12753}
        tj.update({str(1 - age): 59 - 2 * age for age in range(3, 30)})
        tg = {"1": 18271, "2": 13482}
        tg.update({str(2 - age): 60 - 2 * age for age in range(3, 30)})
        self.assertEqual(formula["vertical_jump_counts"], vertical)
        self.assertEqual(formula["Tj_jump_counts"], tj)
        self.assertEqual(formula["Tg_jump_counts"], tg)
        self.assertEqual(formula["Tj_age_changes_by_kind"], {
            "interior": {"0": 16618},
            "last": {str(-age): 58 - 2 * age for age in range(2, 29)},
            "cross": {str(age): 59 - 2 * age for age in range(3, 30)},
            "stable": {"0": 12753}})
        self.assertEqual(formula["round146_omega_ages_0_through_7"],
                         [3, 2, 2, 3, 4, 5, 6, 7])
        self.assertFalse(formula["saved_target_read"])

    def test_06_actual_paths_words_squares_and_vertical_certificate(self) -> None:
        direct = self.main["direct_path_certificate"]
        self.assertEqual(direct["path_orders_validated"], [3, 12])
        self.assertEqual(direct["square_source_orders"], [3, 11])
        self.assertEqual(direct["actual_shallow_paths_checked"], 165)
        self.assertEqual(direct["actual_north_activated_paths"], 50)
        self.assertEqual(direct["actual_overflow_north_excess_sum"], 80)
        self.assertEqual(direct["actual_vertical_jump_counts"],
                         {"0": 104, "1": 45, "2": 7, "3": 5, "4": 3, "5": 1})
        self.assertEqual(direct["actual_complete_Tj_squares_checked"], 84)
        self.assertEqual((direct["actual_birth_EE_squares"],
                          direct["actual_positive_NE_squares"]), (28, 56))
        self.assertEqual(direct["actual_squares_by_kind"],
                         {"interior": 62, "last": 9, "cross": 6, "stable": 7})
        self.assertEqual(direct["actual_Tj_age_changes_by_kind"], {
            "interior": {"0": 62}, "last": {"-2": 5, "-3": 3, "-4": 1},
            "cross": {"3": 4, "4": 2}, "stable": {"0": 7}})
        triple = direct["north_count_nonaffine_vertical_actual_path_triple"]
        self.assertEqual([item["vertical_jump"] for item in triple], [2, 0, 0])
        self.assertEqual([item["layers_before_after"] for item in triple],
                         [[6, 8], [6, 6], [6, 6]])
        self.assertEqual(len({item["source"]["word"] for item in triple}), 3)
        self.assertTrue(direct["path_word_suffix_area_cells_and_partition_inverse_checked"])
        self.assertTrue(direct["finite_replay_is_not_the_arbitrary_order_proof"])
        self.assertFalse(direct["saved_target_read"])

    def test_07_representative_squares_and_unit_activation_separation(self) -> None:
        direct = self.main["direct_path_certificate"]
        interior = direct["north_count_interior_invariant_square"]
        last = direct["north_count_last_overflow_failure_square"]
        cross = direct["north_count_cross_change_three_square"]
        self.assertEqual(interior["layers_P_H_UP_UH"], [4, 4, 4, 4])
        self.assertEqual(interior["round150_unit_layers_P_H_UP_UH"], [4, 4, 4, 4])
        self.assertEqual(interior["Tj_age_change"], 0)
        self.assertEqual(last["layers_P_H_UP_UH"], [4, 4, 6, 4])
        self.assertEqual(last["round150_unit_layers_P_H_UP_UH"], [4, 4, 6, 5])
        self.assertEqual(last["Tj_age_change"], -2)
        self.assertEqual(cross["layers_P_H_UP_UH"], [6, 4, 6, 7])
        self.assertEqual(cross["round150_unit_layers_P_H_UP_UH"], [6, 5, 6, 7])
        self.assertEqual(cross["Tj_age_change"], 3)
        meta = self.main["metadata"]
        self.assertTrue(meta["north_count_amplitude_defined_by_actual_suffix_geometry"])
        self.assertFalse(meta["north_count_amplitude_unique_or_target_forced"])
        self.assertTrue(meta["round150_unit_activation_is_not_the_additive_north_count"])
        self.assertTrue(meta["positive_overflow_correction_is_i_and_layer_is_j"])
        self.assertTrue(meta["all_positive_age_interior_NE_jumps_vanish"])
        self.assertTrue(meta["last_overflow_jump_at_age_a_is_a"])
        self.assertTrue(meta["north_count_rule_inside_round146_fixed_age_affine_class"])
        self.assertTrue(meta["north_count_rule_outside_round144_longitudinal_affine_class"])
        self.assertFalse(meta["round149_symmetric_collapse_hypotheses_hold_for_count_rule"])
        self.assertFalse(meta["old_round144_order9_obstruction_covers_count_rule"])

    def test_08_independent_normal_optimized_replay_and_tamper_rejection(self) -> None:
        for optimized in (False, True):
            result = run_replay(optimized)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(HASH, result.stdout)
        wrong_hash = run_replay(expected_hash="0" * 64)
        self.assertNotEqual(wrong_hash.returncode, 0)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_states"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False, sort_keys=True,
                                      separators=(",", ":")) + "\n", encoding="utf-8")
            result = run_replay(witness=bad, expected_hash=None)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("mismatch", result.stderr)

    def test_09_project_verify_optimized_refusal_and_invalid_inputs(self) -> None:
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"formula_states": 32509', result.stdout)
        optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                   env=environment(), text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        self.assertNotEqual(optimized.returncode, 0)
        invalid = [lambda: snc.suffix_text(-1),
                   lambda: snc.count_c(-1),
                   lambda: snc.collapsed_layer(1, 3, 0),
                   lambda: snc.count_horizontal_formula("bad", 2, 3, 0),
                   lambda: snc.count_horizontal_formula("T_j", 2, 3, 0),
                   lambda: snc.count_tj_age_change_formula(2, 3, 0)]
        for call in invalid:
            with self.assertRaises(ValueError):
                call()
        with self.assertRaises(snc.VerificationError):
            snc.write_new({}, WITNESS)

    def test_10_ast_no_solver_no_target_and_json_integer_discipline(self) -> None:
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
        for path in (MODULE, VERIFIER):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("polynomials.json", text)
            self.assertNotIn("data/polynomials", text)
        verifier = VERIFIER.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", verifier)
        self.assertNotIn("import typeb", verifier)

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

    def test_11_theorem_log_and_evidence_boundaries(self) -> None:
        theorem = (ROOT / "文档" / "定理" /
                   "面积四越区后缀北步计数.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第151轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理157.1", "定理157.2", "定理157.3", "157.13",
                       "末边集中", "后续不得继续用近义字母统计量替换", "原问题", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "开发纠错", "不读取保存目标",
                       "equal True", "不开始第152轮", HASH):
            self.assertIn(phrase, log)
        meta = self.main["metadata"]
        self.assertFalse(meta["actual_target_assignment_identified"])
        self.assertFalse(meta["actual_individual_target_exponents_identified"])
        self.assertFalse(meta["natural_area_partner_constructed"])
        self.assertFalse(meta["arbitrary_order_actual_target_completion_constructed"])
        self.assertFalse(meta["original_problem_solved"])
        boundary = self.main["evidence_boundary"]
        self.assertTrue(boundary["unit_N_weight_is_an_additive_path_statistic_not_a_target_fit"])
        self.assertTrue(boundary["additive_count_is_not_claimed_to_be_the_unique_natural_amplitude"])
        self.assertTrue(boundary["no_saved_target_viability_or_residual_match_claim"])
        self.assertTrue(boundary["finite_replay_ranges_are_not_theorem_bounds"])

    def test_12_registration_and_navigation(self) -> None:
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T195", registry)
        self.assertIn("id: T196", registry)
        self.assertIn(HASH, registry)
        self.assertIn("第151轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 157 | [面积四越区后缀北步计数]", theorem_index)
        self.assertIn("第151轮", (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区后缀北步计数验证.py", test_readme)
        self.assertIn("test_第151轮.py", test_readme)

    def test_13_quick_entry_counts_and_final_hashes(self) -> None:
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertIn("152、153、154、155、156、157、158、159、160轮", quick)
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertIn('run("测试/只读面积四越区后缀北步计数验证.py")', quick)
        self.assertIn('run("src/typeb/rowmotion/area_four_overflow_suffix_north_count.py", "--verify")',
                      quick)
        self.assertEqual(digest(WITNESS), HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
