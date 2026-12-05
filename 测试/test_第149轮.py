#!/usr/bin/env python3
"""第149轮：非仿射饱和包络、吸收判据与对称纵向坍缩。"""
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

from typeb.rowmotion import area_four_overflow_adaptive_terminal_decoding as aat
from typeb.rowmotion import area_four_overflow_boundary_symmetry as obs
from typeb.rowmotion import area_four_overflow_horizontal_age_invariance as hai
from typeb.rowmotion import area_four_overflow_nonaffine_saturation_envelope as nse
from typeb.rowmotion import area_four_overflow_top_layer_saturation as sat

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区非仿射饱和包络.json"
VERIFIER = ROOT / "测试" / "只读面积四越区非仿射饱和包络验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_nonaffine_saturation_envelope.py"
HASH = "59708a4b79de49b746ffb3a3fdc375a3a1c38f32abd49545fd56f005943b228a"
OLD_WITNESSES = {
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


class Round149Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = nse.build_analysis()

    def test_01_witness_old_hashes_metadata_and_summary(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 7743)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(self.main["metadata"]["round"], 149)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertFalse(self.main["metadata"]["saved_residual_audit_performed"])
        self.assertFalse(self.main["metadata"]["solver_used"])
        self.assertEqual(self.main["summary"], {
            "direct_actual_complete_Tj_squares": 84,
            "direct_actual_shallow_paths": 165,
            "formula_delayed_positive_age_affine_identities": 16618,
            "formula_round138_absorption_states": 32509,
            "formula_states_per_rule": 32509,
            "formula_two_rule_Tj_squares": 61712,
            "formula_two_rule_state_checks": 65018,
            "original_problem_solved": False,
            "saved_target_read": False,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_envelope_excess_min_identity_and_preservation(self) -> None:
        specifications = ((hai.spike_omega, hai.zero, hai.spike_layer),
                          (nse.delayed_omega, nse.delayed_alpha, nse.delayed_base_layer))
        checked = 0
        for n in range(3, 16):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    d = max(0, i - age + 1)
                    self.assertEqual(nse.clock(*state), d)
                    for omega, alpha, base in specifications:
                        h = nse.base_correction(i, j, age, omega, alpha)
                        f = max(0, h - d)
                        self.assertEqual(nse.excess(i, j, age, omega, alpha), f)
                        self.assertEqual(nse.envelope_correction(i, j, age, omega, alpha), d + f)
                        value = nse.envelope_layer(i, j, age, omega, alpha)
                        self.assertEqual(value, min(base(*state), j + age - 1))
                        self.assertGreaterEqual(value, 1)
                        if age > i:
                            self.assertEqual(value, i + j)
                        self.assertEqual(hai.horizontal_jump(
                            lambda x, y, a: nse.envelope_layer(x, y, a, omega, alpha),
                            "T_i", state), 1)
                        checked += 1
        self.assertEqual(checked, 728)

    def test_03_absorption_criterion_and_round138_direct_inequality(self) -> None:
        for age in range(30):
            r = hai.anchor(age)
            for omega, alpha in ((hai.general_omega, hai.general_alpha),
                                 (hai.spike_omega, hai.zero),
                                 (nse.delayed_omega, nse.delayed_alpha)):
                expected = alpha(age) <= 1 and omega(age) <= r - age + 1
                self.assertEqual(nse.absorption_criterion(age, omega, alpha), expected)
        self.assertFalse(nse.absorption_criterion(2, hai.spike_omega, hai.zero))
        self.assertTrue(nse.absorption_criterion(3, hai.spike_omega, hai.zero))
        for n in range(3, 21):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    self.assertLessEqual(aat.uniform_correction(i, j, age),
                                         nse.clock(*state))
                    self.assertEqual(min(nse.uniform_base_layer(*state), j + age - 1),
                                     sat.saturated_layer(*state))

    def test_04_generic_transport_and_four_region_excess_formulas(self) -> None:
        checked = squares = 0
        for n in range(3, 17):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    for omega, alpha, rule, vertical, change in (
                            (hai.spike_omega, hai.zero, nse.spike_composite_layer,
                             nse.spike_vertical_formula, nse.spike_tj_age_change_formula),
                            (nse.delayed_omega, nse.delayed_alpha,
                             nse.delayed_composite_layer, nse.delayed_vertical_formula,
                             nse.delayed_tj_age_change_formula)):
                        self.assertEqual(hai.vertical_jump(rule, state),
                                         nse.generic_vertical_formula(i, j, age, omega, alpha))
                        self.assertEqual(hai.vertical_jump(rule, state), vertical(i, j, age))
                        self.assertEqual(hai.horizontal_jump(rule, "T_i", state), 1)
                        self.assertEqual(hai.horizontal_jump(rule, "T_g", state),
                                         nse.generic_horizontal_formula(
                                             "T_g", i, j, age, omega, alpha))
                        if j >= i + 2:
                            self.assertEqual(hai.horizontal_jump(rule, "T_j", state),
                                             nse.generic_horizontal_formula(
                                                 "T_j", i, j, age, omega, alpha))
                            self.assertEqual(obs.observed_tj_age_change(rule, state),
                                             nse.generic_tj_age_change(i, j, age, omega, alpha))
                            self.assertEqual(obs.observed_tj_age_change(rule, state),
                                             change(i, j, age))
                            squares += 1
                        checked += 1
        self.assertEqual((checked, squares), (910, 728))

    def test_05_symmetric_collapse_delayed_C_and_round144_membership(self) -> None:
        self.assertEqual([nse.delayed_C(a) for a in range(10)],
                         [0, 0, 0, 0, 1, 1, 1, 1, 1, 1])
        for n in range(3, 25):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    expected = 0 if age > i else 1 if age <= 3 else 2
                    self.assertEqual(nse.delayed_vertical_formula(i, j, age), expected)
                    if 1 <= age <= i:
                        h = sum(nse.delayed_u(ell) for ell in range(age, i + 1))
                        self.assertEqual(nse.delayed_composite_correction(i, j, age), h)
                    if j >= i + 2:
                        kind = obs.tj_square_kind(i, j, age)
                        change = obs.observed_tj_age_change(nse.delayed_composite_layer,
                                                            (i, j, age))
                        if kind in ("interior", "last", "stable"):
                            self.assertEqual(change, 0)
                        else:
                            self.assertEqual(change, 1 if age == 3 else 2)

    def test_06_spike_exact_vertical_nonaffinity_and_symmetry_failures(self) -> None:
        for n in range(3, 22):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    age = n - j - 1
                    state = i, j, age
                    expected = i + j - max(0, i - age + 1) - int((i, age) == (2, 2))
                    self.assertEqual(nse.spike_composite_layer(*state), expected)
                    self.assertEqual(hai.vertical_jump(nse.spike_composite_layer, state),
                                     nse.spike_vertical_formula(i, j, age))
        triple = [hai.vertical_jump(nse.spike_composite_layer, (i, 6, 1))
                  for i in range(2, 5)]
        self.assertEqual(triple, [0, 1, 1])
        self.assertEqual(triple[0] - 2 * triple[1] + triple[2], -1)
        self.assertEqual(obs.observed_tj_age_change(nse.spike_composite_layer, (2, 4, 1)), 1)
        self.assertEqual(obs.observed_tj_age_change(nse.spike_composite_layer, (2, 4, 2)), -1)
        self.assertEqual(obs.observed_tj_age_change(nse.spike_composite_layer, (2, 4, 3)), 1)

    def test_07_delayed_horizontal_kink_and_cross_only_leakage(self) -> None:
        self.assertEqual([nse.delayed_composite_correction(i, 8, 2)
                          for i in range(2, 7)], [1, 2, 4, 6, 8])
        self.assertEqual([nse.delayed_base_layer(i, 6, 2) for i in range(2, 5)],
                         [8, 7, 6])
        self.assertEqual([nse.delayed_composite_layer(i, 6, 2) for i in range(2, 5)],
                         [7, 7, 6])
        direct = self.main["direct_path_certificate"]
        self.assertEqual(direct["delayed_cross_age3_square"]["layers_P_H_UP_UH"],
                         [6, 6, 6, 7])
        self.assertEqual(direct["delayed_cross_age4_square"]["layers_P_H_UP_UH"],
                         [8, 7, 8, 9])
        self.assertTrue(self.main["metadata"][
            "delayed_rule_strictly_outside_round146_fixed_age_affine_class"])
        self.assertTrue(self.main["metadata"][
            "delayed_rule_inside_round144_longitudinal_affine_class"])

    def test_08_formula_census_counts_and_old_obstruction_boundary(self) -> None:
        formula = self.main["formula_certificate"]
        self.assertEqual(formula["min_envelope_identity_checks"], 65018)
        self.assertEqual(formula["Tj_squares_checked"], 61712)
        self.assertEqual(formula["stable_calibration_checks"], 28476)
        self.assertEqual(formula["round138_uniform_absorption_checks"], 32509)
        self.assertEqual(formula["delayed_positive_age_affine_identities"], 16618)
        self.assertEqual(formula["vertical_jump_counts"]["spike"],
                         {"0": 14294, "1": 18160, "2": 55})
        self.assertEqual(formula["vertical_jump_counts"]["delayed"],
                         {"0": 14238, "1": 6220, "2": 12051})
        changes = formula["Tj_age_changes_by_rule_and_kind"]
        self.assertEqual(changes["spike"]["interior"], {"0": 16563, "1": 55})
        self.assertEqual(changes["spike"]["last"], {"-1": 54, "0": 702})
        self.assertEqual(changes["delayed"]["cross"], {"1": 53, "2": 676})
        self.assertTrue(self.main["arbitrary_order_theorems"][
            "old_round144_order9_obstruction_still_covers_every_symmetric_composite"])

    def test_09_actual_paths_squares_and_separation_records(self) -> None:
        direct = self.main["direct_path_certificate"]
        self.assertEqual(direct["actual_shallow_paths_checked"], 165)
        self.assertEqual(direct["actual_complete_Tj_squares_checked"], 84)
        self.assertEqual(direct["actual_squares_by_kind"],
                         {"interior": 62, "last": 9, "cross": 6, "stable": 7})
        triple = direct["spike_nonaffine_vertical_actual_path_triple"]
        self.assertEqual([item["vertical_jump"] for item in triple], [0, 1, 1])
        self.assertEqual(len({item["source"]["word"] for item in triple}), 3)
        self.assertEqual(direct["spike_internal_failure_square"]["Tj_age_change"], 1)
        self.assertEqual(direct["spike_last_failure_square"]["Tj_age_change"], -1)
        self.assertEqual(direct["actual_Tj_age_changes_by_rule_and_kind"]["delayed"]["cross"],
                         {"1": 4, "2": 2})

    def test_10_independent_normal_optimized_replay_and_tamper_rejection(self) -> None:
        for optimized in (False, True):
            result = run_replay(optimized)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(HASH, result.stdout)
        wrong_hash = run_replay(hashes=False)
        self.assertEqual(wrong_hash.returncode, 0, wrong_hash.stderr)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_states_per_rule"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False, sort_keys=True,
                                      separators=(",", ":")) + "\n", encoding="utf-8")
            result = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("mismatch", result.stderr)
        result = run_replay(hashes=True, witness=WITNESS)
        self.assertEqual(result.returncode, 0)

    def test_11_project_verify_optimized_refusal_and_invalid_inputs(self) -> None:
        result = subprocess.run([sys.executable, str(MODULE), "--verify"], cwd=ROOT,
                                env=environment(), text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"formula_two_rule_Tj_squares": 61712', result.stdout)
        optimized = subprocess.run([sys.executable, "-O", str(MODULE), "--verify"], cwd=ROOT,
                                   env=environment(), text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE)
        self.assertNotEqual(optimized.returncode, 0)
        invalid = [lambda: nse.clock(1, 3, 0),
                   lambda: nse.delayed_delay(-1),
                   lambda: nse.delayed_u(0),
                   lambda: nse.generic_horizontal_formula("bad", 2, 3, 0,
                                                           hai.spike_omega, hai.zero),
                   lambda: nse.generic_horizontal_formula("T_j", 2, 3, 0,
                                                           hai.spike_omega, hai.zero),
                   lambda: nse.generic_tj_age_change(2, 3, 0, hai.spike_omega, hai.zero)]
        for call in invalid:
            with self.assertRaises(ValueError):
                call()
        with self.assertRaises(nse.VerificationError):
            nse.write_new({}, WITNESS)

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
                   "面积四越区非仿射饱和包络.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第149轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理155.1", "定理155.2", "定理155.3", "推论155.4",
                       "155.24", "横向折点", "原问题仍未解决", HASH):
            self.assertIn(phrase, theorem)
        for phrase in ("问题产生的本质", "开发纠错", "不读取保存目标",
                       "equal True", HASH):
            self.assertIn(phrase, log)
        meta = self.main["metadata"]
        self.assertTrue(meta["symmetric_composite_vertical_affine_collapse_proved_arbitrary_order"])
        self.assertTrue(meta["spike_composite_outside_round144_longitudinal_affine_class"])
        self.assertFalse(meta["actual_target_assignment_identified"])
        self.assertFalse(meta["natural_area_partner_constructed"])
        self.assertFalse(meta["original_problem_solved"])

    def test_13_registration_navigation_and_quick_counts(self) -> None:
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮",
                      (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T191", registry)
        self.assertIn("id: T192", registry)
        self.assertIn("第149轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区非仿射饱和包络验证.py", test_readme)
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
