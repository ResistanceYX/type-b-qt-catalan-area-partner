#!/usr/bin/env python3
"""第148轮：去年龄核心障碍、截顶族与顶层饱和几何。"""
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
from typeb.rowmotion import area_four_overflow_horizontal_ne_commutation as hnc
from typeb.rowmotion import area_four_overflow_top_layer_saturation as sat
from typeb.rowmotion import area_four_shallow_overflow_window as asow

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区顶层饱和几何.json"
VERIFIER = ROOT / "测试" / "只读面积四越区顶层饱和几何验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_top_layer_saturation.py"
HASH = "a8401a5b092f7b604d15b8eaf235bf95b18329ef48b96a2bb73233f56e572073"
OLD_WITNESSES = {
    "面积四越区横向边界对称.json": "ad3af8be296208b39453a9599b37d8c1d3e21aace5faf8bd57429473f021ae6d",
    "面积四越区横向年龄不变.json": "da1b4bd2ae9759f17fc10b22bfda389c6fabf6c8563e61e89e134b991f9c65a1",
    "面积四越区横向NE交换.json": "bb7d8b8b65dedce71ce0d46dd30747de3ee2ce1bdfc365e42015116d5df346bc",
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


class Round148Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = sat.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 7673)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(self.main["metadata"]["round"], 148)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertFalse(self.main["metadata"]["saved_residual_audit_performed"])
        self.assertFalse(self.main["metadata"]["solver_used"])
        self.assertEqual(self.main["summary"], {
            "direct_actual_complete_Tj_squares": 84,
            "direct_actual_shallow_paths": 165,
            "direct_saturation_cross_changes": 6,
            "formula_age_stripped_Tj_cores": 30856,
            "formula_cap_Tj_squares": 154280,
            "formula_cap_parameters": 5,
            "formula_cap_state_checks": 162545,
            "formula_saturation_cross_changes": 729,
            "formula_saturation_states": 32509,
            "original_problem_solved": False,
            "saved_target_read": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_cap_min_correction_vertical_and_horizontal_formulas(self) -> None:
        checked = squares = 0
        for n in range(3, 16):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    for cap in sat.CAP_PARAMETERS:
                        rule = lambda x, y, a, value=cap: sat.cap_layer(x, y, a, value)
                        value = sat.cap_layer(*state, cap)
                        self.assertEqual(value, min(i + j, n - cap))
                        self.assertEqual(value, i + j - max(0, i - age + cap - 1))
                        self.assertEqual(hai.vertical_jump(rule, state),
                                         sat.cap_vertical_formula(i, j, age, cap))
                        self.assertEqual(hai.horizontal_jump(rule, "T_i", state), 1)
                        self.assertEqual(hai.horizontal_age_change(rule, "T_i", state), 0)
                        self.assertEqual(hai.horizontal_jump(rule, "T_g", state),
                                         sat.cap_horizontal_formula("T_g", i, j, age, cap))
                        self.assertEqual(hai.horizontal_age_change(rule, "T_g", state),
                                         int(age == i + cap - 1))
                        checked += 1
                        if j >= i + 2:
                            self.assertEqual(hai.horizontal_jump(rule, "T_j", state),
                                             sat.cap_horizontal_formula("T_j", i, j, age, cap))
                            self.assertEqual(obs.observed_tj_age_change(rule, state),
                                             sat.cap_age_change_formula(i, j, age, cap))
                            squares += 1
        self.assertEqual((checked, squares), (1820, 1430))

    def test_03_cap_threshold_regions_and_unique_intersection(self) -> None:
        self.assertEqual(sat.cap_age_change_formula(3, 5, 2, 0), 1)
        self.assertEqual(obs.tj_square_kind(3, 5, 2), "interior")
        self.assertEqual(sat.cap_age_change_formula(3, 5, 3, 1), 1)
        self.assertEqual(obs.tj_square_kind(3, 5, 3), "last")
        self.assertEqual(sat.cap_age_change_formula(3, 5, 4, 2), 1)
        self.assertEqual(obs.tj_square_kind(3, 5, 4), "cross")
        self.assertEqual(sat.cap_age_change_formula(3, 5, 5, 3), 1)
        self.assertEqual(obs.tj_square_kind(3, 5, 5), "stable")
        for state in ((3, 5, 2), (3, 5, 3), (3, 5, 5)):
            self.assertEqual(sat.cap_age_change_formula(*state, 2), 0)
        self.assertEqual(sat.cap_layer(2, 3, 0, 3), 1)
        self.assertEqual(sat.cap_layer(2, 3, 0, 4), 0)
        self.assertEqual(sat.cap_layer(2, 3, 3, 2), 5)
        self.assertEqual(sat.cap_layer(2, 3, 3, 3), 4)
        self.assertTrue(self.main["arbitrary_order_theorems"][
            "cap2_is_unique_stable_positive_overflow_symmetric_cap"])

    def test_04_saturation_parameters_family_vertical_and_spikes(self) -> None:
        for age in range(20):
            expected_omega = 3 - age if age < 3 else 1
            self.assertEqual(sat.saturated_omega(age), expected_omega)
            self.assertEqual(sat.saturated_parameters(age), (expected_omega, 1, 0))
            self.assertEqual(hai.recovered_parameters(sat.saturated_layer, age),
                             (expected_omega, 1, 0))
        for age in range(2, 61):
            self.assertEqual(hai.boundary_spike(age, sat.saturated_omega, obs.one), 0)
        checked = 0
        for n in range(3, 16):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    expected = min(i + j, n - 2)
                    self.assertEqual(sat.saturated_layer(*state), expected)
                    self.assertEqual(obs.family_layer(i, j, age, (3, 2, 1), 1), expected)
                    self.assertGreaterEqual(expected, 1)
                    self.assertEqual(hai.vertical_jump(sat.saturated_layer, state),
                                     int(age <= i))
                    self.assertEqual(hai.horizontal_age_change(sat.saturated_layer,
                                                               "T_g", state),
                                     int(age == i + 1))
                    checked += 1
        self.assertEqual(checked, 364)

    def test_05_age_stripped_core_and_root_filter_move(self) -> None:
        checked = 0
        for n in range(4, 16):
            for i in range(2, n - 1):
                for j in range(i + 2, n):
                    source = asow.birth_word(i, j)
                    target = asow.birth_word(i + 1, j)
                    for age in (0, 1, 4):
                        suffix = "" if age == 0 else "EE" + "NE" * (age - 1)
                        self.assertEqual(asow.shallow_pair_word(i, j, age), source + suffix)
                        self.assertEqual(asow.shallow_pair_word(i + 1, j, age), target + suffix)
                    losses = sat.partition_losses(n, i, j)
                    moved = sat.partition_losses(n, i + 1, j)
                    self.assertEqual([r for r, value in enumerate(losses, 1) if value],
                                     [1, i, j])
                    self.assertEqual([r for r, value in enumerate(moved, 1) if value],
                                     [1, i + 1, j])
                    self.assertEqual(sat.partition_losses(n + 1, i, j)[i - 1], 1)
                    checked += 1
        self.assertGreater(checked, 200)
        self.assertTrue(self.main["core_certificate"][
            "core_only_Tj_transport_implies_full_age_invariance"])
        cylinder = self.main["direct_path_certificate"][
            "same_core_different_global_order_cylinder"]
        self.assertEqual(len(set(cylinder["source_birth_word_repeated"])), 1)
        self.assertEqual(cylinder["saturated_Tj_jumps"], [0, 0, 1])

    def test_06_actual_cap_failure_and_cross_squares(self) -> None:
        direct = self.main["direct_path_certificate"]
        internal = direct["cap0_internal_failure_square"]
        self.assertEqual(internal["layers_by_cap"],
                         {"0": [8, 8, 8, 9], "2": [6, 6, 7, 7]})
        self.assertEqual(internal["Tj_jump_before_after_U_by_cap"],
                         {"0": [0, 1], "2": [0, 0]})
        last = direct["cap1_last_failure_square"]
        self.assertEqual(last["layers_by_cap"],
                         {"1": [8, 8, 8, 9], "2": [7, 7, 8, 8]})
        self.assertEqual(last["Tj_jump_before_after_U_by_cap"],
                         {"1": [0, 1], "2": [0, 0]})
        cross = direct["cap2_only_cross_leakage_square"]
        self.assertEqual(cross["words_P_H_UP_UH"], [
            "NNENEENNEENNEENENENE", "NNENEENENNENEENENENE",
            "NNENEENNEENNEENENENENE", "NNENEENENNENEENENENENE"])
        self.assertEqual(cross["layers_by_cap"], {"2": [8, 8, 8, 9]})
        self.assertEqual(cross["Tj_jump_before_after_U_by_cap"], {"2": [0, 1]})
        self.assertEqual(cross["words_P_H_UP_UH"][2], cross["words_P_H_UP_UH"][0] + "NE")

    def test_07_birth_orbit_and_core_cylinder(self) -> None:
        birth = self.main["direct_path_certificate"]["saturation_birth_orbit"]
        self.assertEqual(birth["orders"], [4, 5, 6, 7])
        self.assertEqual(birth["words"], ["NNENENEN", "NNENENENEE",
                                          "NNENENENEENE", "NNENENENEENENE"])
        self.assertEqual(birth["saturated_layers"], [2, 3, 4, 5])
        self.assertEqual(birth["corrections"], [3, 2, 1, 0])
        self.assertEqual(birth["vertical_jumps"], [1, 1, 1])
        cylinder = self.main["direct_path_certificate"][
            "same_core_different_global_order_cylinder"]
        self.assertEqual(cylinder["source_birth_word_repeated"],
                         ["NNENEENNEENN"] * 3)
        self.assertEqual(cylinder["target_birth_word_repeated"],
                         ["NNENEENENNEN"] * 3)
        self.assertEqual(cylinder["global_orders"], [9, 10, 11])
        self.assertEqual(cylinder["saturated_Tj_jumps"], [0, 0, 1])

    def test_08_formula_census_counts_and_saturation_transport(self) -> None:
        cap = self.main["cap_certificate"]
        self.assertEqual(cap["cap_state_and_min_formula_checks"], 162545)
        self.assertEqual(cap["cap_Tj_squares_checked"], 154280)
        self.assertEqual(cap["nonzero_Tj_changes_by_cap_and_kind"], {
            "0": {"interior": 784, "last": 0, "cross": 0, "stable": 0},
            "1": {"interior": 0, "last": 756, "cross": 0, "stable": 0},
            "2": {"interior": 0, "last": 0, "cross": 729, "stable": 0},
            "3": {"interior": 0, "last": 0, "cross": 0, "stable": 702},
            "4": {"interior": 0, "last": 0, "cross": 0, "stable": 676}})
        self.assertEqual(cap["stable_calibration_failures_by_cap"],
                         {"0": 0, "1": 0, "2": 0, "3": 756, "4": 1485})
        self.assertEqual(cap["nonpositive_layers_by_cap"],
                         {"0": 0, "1": 0, "2": 0, "3": 0, "4": 1})
        self.assertEqual(cap["minimum_layers_by_cap"],
                         {"0": 4, "1": 3, "2": 2, "3": 1, "4": 0})
        self.assertEqual(cap["saturation_vertical_jump_counts"], {"0": 14238, "1": 18271})
        self.assertEqual(cap["saturation_Tj_jump_counts"], {"0": 18103, "1": 12753})
        self.assertEqual(cap["saturation_Tg_jump_counts"], {"1": 19027, "2": 13482})
        self.assertEqual(cap["saturation_nonzero_Tg_age_changes"], 756)
        self.assertEqual(self.main["core_certificate"]["age_stripped_Tj_cores_checked"], 30856)

    def test_09_actual_path_and_square_census(self) -> None:
        paths = 0
        states = set()
        for n in range(3, 13):
            census = asow.pair_census(n, direct=True, include_records=True)
            for record in census["records"]:
                state = record["pair_i"], record["pair_j"], record["age"]
                self.assertEqual(hnc.order(state), n)
                self.assertEqual(len(record["path_word"]), 2 * n)
                self.assertEqual(sat.saturated_layer(*state), min(state[0] + state[1], n - 2))
                states.add(state)
                paths += 1
        counts = {kind: 0 for kind in sat.KINDS}
        changes = {str(c): {kind: 0 for kind in sat.KINDS} for c in sat.CAP_PARAMETERS}
        for i, j, age in states:
            if j < i + 2 or hnc.order((i, j, age)) > 11:
                continue
            kind = obs.tj_square_kind(i, j, age)
            counts[kind] += 1
            for cap in sat.CAP_PARAMETERS:
                change = sat.cap_age_change_formula(i, j, age, cap)
                changes[str(cap)][kind] += change != 0
        direct = self.main["direct_path_certificate"]
        self.assertEqual(paths, 165)
        self.assertEqual(counts, {"interior": 62, "last": 9, "cross": 6, "stable": 7})
        self.assertEqual(direct["actual_squares_by_kind"], counts)
        self.assertEqual(direct["actual_nonzero_changes_by_cap_and_kind"], changes)
        self.assertEqual((direct["actual_birth_EE_squares"],
                          direct["actual_positive_NE_squares"]), (28, 56))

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
            raw["summary"]["formula_saturation_cross_changes"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(sat.VerificationError):
                sat.verify_witness(bad)
            rejected = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(rejected.returncode, 0)
            with self.assertRaises(sat.VerificationError):
                sat.write_new({}, bad)

    def test_11_project_verify_optimized_refusal_and_invalid_inputs(self) -> None:
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"formula_saturation_cross_changes": 729', result.stdout)
        optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                   env=environment(), text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        self.assertNotEqual(optimized.returncode, 0)
        invalid = [lambda: sat.validate_cap(2.0),
                   lambda: sat.cap_layer(1, 3, 0, 2),
                   lambda: sat.cap_horizontal_formula("bad", 2, 3, 0, 2),
                   lambda: sat.cap_horizontal_formula("T_j", 2, 3, 0, 2),
                   lambda: sat.cap_age_change_formula(2, 3, 0, 2),
                   lambda: sat.saturated_omega(-1),
                   lambda: sat.partition_losses(4, 3, 2)]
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
                   "面积四越区顶层饱和几何.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第148轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理154.1", "定理154.2", "定理154.3", "154.16",
                       "去年龄核心", "最高稳定层", "原问题仍未解决", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "开发纠错", "不读取保存目标",
                       "equal True", HASH):
            self.assertIn(phrase, log)
        meta = self.main["metadata"]
        self.assertTrue(meta["age_stripped_Tj_core_cylinder_proved"])
        self.assertTrue(meta["unique_stable_positive_overflow_symmetric_cap_proved"])
        self.assertTrue(meta["saturation_is_round147_family_member_proved"])
        self.assertFalse(meta["actual_target_assignment_identified"])
        self.assertFalse(meta["natural_area_partner_constructed"])
        self.assertFalse(meta["original_problem_solved"])

    def test_13_registration_navigation_and_quick_counts(self) -> None:
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T189", registry)
        self.assertIn("id: T190", registry)
        self.assertIn("第148轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区顶层饱和几何验证.py", test_readme)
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
