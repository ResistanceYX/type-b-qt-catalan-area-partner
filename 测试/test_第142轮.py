#!/usr/bin/env python3
"""第142轮：锚点cohort分裂、条件签名生成与有限识别力审计。"""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from unittest import mock

from typeb.rowmotion import area_four_overflow_anchor_cohort_birth as ac
from typeb.rowmotion import area_four_overflow_separable_cohorts as sc
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp
from typeb.core import research

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区锚点cohort分裂.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区锚点cohort分裂有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区锚点cohort分裂验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_anchor_cohort_birth.py"
HASH = "e37a3ad5dcb7ab59ebeb55ff5be80cb2996c95e55569870ce38fd341064e4978"
AUDIT_HASH = "bbd5ea4807280a991aa8b44b0c20766f8cdee8d73b4ad44315084de9b6f791ad"
OLD_WITNESSES = {
    "面积四越区一般可分cohort.json": "145e1de9488fe3e3f99491d6b1bfb0c0c2d415fc6970f65bc9776b437b108ece",
    "面积四越区一般可分残差有限审计.json": "239421070eea6a66884125552026fe245a019daedf0a5815dc2296e18f353a17",
    "面积四越区双对角阈值族.json": "bd96e657d7af1c330406ba8bb3430cc827f6f170b5feec5039a135bdf9dd3197",
    "面积四越区双对角阈值残差有限审计.json": "1593b78e61f8c884d5807c1beb2e93b367da20a2906a1238abe51b868772fcdc",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def environment() -> dict[str, str]:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    return env


def run_replay(optimized: bool = False, witness: Path = WITNESS,
               audit: Path = AUDIT, hashes: bool = True) -> subprocess.CompletedProcess:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += [str(VERIFIER), "--witness", str(witness), "--audit-witness", str(audit)]
    if hashes:
        command += ["--sha256", HASH, "--audit-sha256", AUDIT_HASH]
    return subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)


class Round142Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = ac.build_analysis()
        cls.audit = ac.build_saved_target_audit()

    def test_01_dual_witnesses_and_old_hashes(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 4099)
        self.assertEqual(AUDIT.stat().st_size, 12539)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(json.loads(AUDIT.read_text(encoding="utf-8")), self.audit)
        self.assertEqual(self.main["metadata"]["round"], 142)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertTrue(self.audit["metadata"]["target_file_read"])
        self.assertFalse(self.audit["metadata"]["used_in_main_construction"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_arbitrary_order_anchor_coordinates_finite_replay(self) -> None:
        checked = 0
        for age in range(3, 16):
            for z in range(9):
                split = ac.anchor_split(age, z)
                N = 2 * age + 2 + z
                self.assertEqual((split["old_order"], split["new_order"]), (N - 1, N))
                self.assertEqual(len(split["records"]), z + 2)
                for s, record in enumerate(split["records"]):
                    self.assertEqual((record["pair_i"], record["pair_j"]),
                                     (age - 1 + s, age + z + 1))
                    self.assertEqual((record["old_age"], record["old_x"], record["old_z"]),
                                     (age - 1, s, z + 1))
                    self.assertEqual(record["word_suffix"], "NE")
                    self.assertEqual(record["new_stable"], s == 0)
                    self.assertEqual(record["new_overflow"], s > 0)
                    if s == 0:
                        self.assertEqual(record["pair_i"] + record["pair_j"], N - 2)
                        self.assertIsNone(record["new_x"])
                    else:
                        self.assertEqual(record["new_x"], s - 1)
                        self.assertEqual(record["new_z"], z)
                    checked += 1
        self.assertEqual(checked, 702)
        formula = self.main["formula_anchor_certificate"]
        self.assertEqual(formula["anchor_splits_checked"], 110)
        self.assertEqual(formula["old_paths_checked"], 770)
        self.assertEqual(formula["new_overflow_positions_checked"], 660)
        self.assertFalse(formula["numerical_jump_forced_by_geometry"])

    def test_03_actual_words_area_cells_and_partition_inverse(self) -> None:
        direct = self.main["direct_anchor_certificate"]
        self.assertEqual(direct["anchor_splits_checked"], 42)
        self.assertEqual(direct["actual_old_paths_checked"], 210)
        self.assertEqual(direct["actual_old_and_new_words_checked"], 420)
        self.assertEqual(direct["stable_destinations_checked"], 42)
        self.assertEqual(direct["overflow_destinations_checked"], 168)
        for age in range(3, 9):
            for z in range(7):
                for record in ac.anchor_split(age, z)["records"]:
                    i, j = record["pair_i"], record["pair_j"]
                    old = asow.shallow_pair_word(i, j, age - 1)
                    new = asow.shallow_pair_word(i, j, age)
                    self.assertEqual(new, old + "NE")
                    for n, word in ((record["old_order"], old), (record["new_order"], new)):
                        target = asf.cross_pair_target(n, i, j)
                        self.assertEqual(research.area(word), 4)
                        self.assertEqual(research.path_cells(word), asow.pair_cells(i, j))
                        self.assertEqual(gsp.path_from_partition(n, target), word)
                        self.assertEqual(gsp.root_filter_partition(n, word), target)

    def test_04_conditional_calibrated_signature_generation(self) -> None:
        checked = 0
        for age in range(3, 10):
            old_w = 3 - age
            old_c = [(-1) ** h * (age + h) for h in range(1, 13)]
            for z in range(9):
                old = sc.signature_row(age - 1, z + 1,
                                       [age + q * q for q in range(z + 2)], old_w, old_c)
                direct = ac.calibrated_row(old["layers"], age, z)
                new = ac.generated_signature(age, z, old_w, old_c)
                self.assertEqual(new["layers"], direct)
                self.assertEqual(new["u"], 2 * age + z + old_w)
                self.assertEqual(new["B"], [1 - old_w] * (z + 1))
                if z:
                    self.assertEqual(new["w"], old_w + old_c[0])
                    self.assertEqual(new["curvatures"], old_c[1:z])
                for x, layer in enumerate(direct):
                    self.assertEqual(sc.layer_from_AB(age, x, z, new["A"], new["B"]), layer)
                checked += z + 1
        self.assertEqual(checked, 315)
        synthetic = self.main["synthetic_signature_certificate"]
        self.assertEqual(synthetic["generated_rows_checked"], 80)
        self.assertEqual(synthetic["generated_positions_checked"], 440)
        self.assertEqual(synthetic["canonical_AB_inverse_evaluations"], 440)
        self.assertTrue(synthetic["all_inputs_are_target_free_synthetic_signatures"])

    def test_05_age3_birth_and_first_step_formulas(self) -> None:
        birth, row = ac.predicted_age3_rows(ac.ANCHOR_HISTORY[8])
        self.assertEqual((birth, row), (7, (8, 8)))
        parent = {0: (), 1: (), 2: (10, 11, 7), 3: (7,)}
        self.assertEqual(ac.predicted_age3_rows(parent), (7, (8, 4)))
        for k0 in range(-2, 3):
            for w in range(-3, 4):
                for c in range(-2, 3):
                    old = (k0, k0 + w, k0 + 2 * w + c)
                    parent = {0: (), 1: (), 2: old, 3: (6 + w,)}
                    birth, row = ac.predicted_age3_rows(parent)
                    self.assertEqual(birth, 6 + w)
                    self.assertEqual(row, (7 + w, 7 + 2 * w + c))
                    self.assertEqual(row, (7 + old[1] - old[0], 7 + old[2] - old[0]))

    def test_06_global_anchor_audit_two_algorithms_and_census(self) -> None:
        audit = self.audit["global_anchor_order9_audit"]
        self.assertEqual(audit["order8_reachable_current_states"], 84025)
        self.assertEqual(audit["anchor_birth_compatible_current_states"], 8055)
        self.assertEqual(audit["birth_layer_census"], [[7, 6540], [8, 1356], [9, 159]])
        self.assertEqual(audit["predicted_age3_row_contained_in_residual_parents"], 1464)
        self.assertEqual(audit["parents_with_at_least_one_exact_completion"], 574)
        self.assertEqual(audit["parents_by_exact_completion_count"],
                         [[3, 171], [6, 269], [9, 76], [12, 58]])
        self.assertEqual(171 * 3 + 269 * 6 + 76 * 9 + 58 * 12, 3507)
        self.assertEqual(audit["cartesian_candidates_checked"], 1497412)
        self.assertEqual(audit["direct_full_cartesian_exact_completions"], 3507)
        self.assertEqual(audit["recursive_capacity_exact_completions"], 3507)
        self.assertEqual(audit["unique_order9_current_states"], 3507)
        self.assertEqual(audit["age3_row_census"], [
            {"layers": [8, 8], "first_step_difference": 0, "exact_completion_count": 3144},
            {"layers": [8, 10], "first_step_difference": 2, "exact_completion_count": 327},
            {"layers": [10, 8], "first_step_difference": -2, "exact_completion_count": 36},
        ])
        self.assertFalse(audit["whole_order9_general_separable_class_exhausted"])

    def test_07_explicit_history_and_all_49_actual_paths(self) -> None:
        explicit = self.audit["explicit_anchor_completion"]
        records = explicit["actual_path_records"]
        self.assertEqual(len(records), 49)
        self.assertEqual(explicit["total_actual_overflow_paths_represented"], 49)
        self.assertEqual(explicit["age3_birth_row"], [7])
        self.assertEqual(explicit["age3_next_row"], [8, 8])
        self.assertEqual(explicit["canonical_signatures"]["3"],
                         {"birth_order": 8, "max_z": 1, "u": [7, 8], "w": 0,
                          "newborn_curvatures": [], "A": [0, 1], "B": [0, 0]})
        residual = Counter()
        for record in records:
            n, i, j = record["order"], record["pair_i"], record["pair_j"]
            word, target = record["path_word"], tuple(record["target"])
            self.assertEqual(research.area(word), 4)
            self.assertEqual(research.path_cells(word), asow.pair_cells(i, j))
            self.assertEqual(gsp.path_from_partition(n, target), word)
            self.assertEqual(gsp.root_filter_partition(n, word), target)
            signature = explicit["canonical_signatures"][str(record["age"])]
            self.assertEqual(sc.layer_from_AB(record["age"], record["x"], record["z"],
                                              signature["A"], signature["B"]),
                             record["layer"])
            residual[record["layer"]] += 1
        saved = Counter()
        for rows in self.audit["saved_residual_layers"].values():
            for layer, multiplicity in rows:
                saved[int(layer)] += multiplicity
        self.assertEqual(residual, saved)
        self.assertTrue(explicit["orders7_through9_are_conditional_saved_targets"])
        self.assertTrue(explicit["history_is_one_completion_not_the_identified_actual_rule"])

    def test_08_round141_fixed_parent_contrast(self) -> None:
        contrast = self.audit["round141_fixed_parent_contrast"]
        self.assertEqual(contrast["parent_age2_layers"], [10, 11, 7])
        self.assertEqual(contrast["calibrated_birth_layer"], 7)
        self.assertEqual(contrast["forced_order9_age3_row"], [8, 4])
        self.assertEqual(contrast["round141_cartesian_candidates"], 51000)
        self.assertEqual(contrast["round141_exact_completions"], 90)
        self.assertEqual(contrast["old_completions_retained_by_new_anchor_subclass"], 0)
        self.assertEqual(contrast["old_first_two_age3_rows"], [[13, 14], [14, 13]])
        self.assertTrue(contrast["forced_second_value_4_absent_from_order9_residual_support"])
        self.assertFalse(contrast["general_separable_class_falsified"])
        self.assertFalse(contrast["actual_target_excluded"])
        self.assertFalse(contrast["whole_order9_general_separable_class_exhausted"])

    def test_09_saved_source_and_evidence_boundaries(self) -> None:
        metadata = self.audit["metadata"]
        self.assertIn("conditional SL2-string completions n=7,8,9",
                      self.audit["saved_target_source"])
        self.assertTrue(metadata["orders7_through9_conditional_saved_targets_used"])
        self.assertFalse(metadata["whole_order9_general_separable_class_exhausted"])
        self.assertFalse(metadata["whole_order9_current_state_census_performed"])
        self.assertFalse(metadata["order10_saved_residual_available"])
        for result in (self.main, self.audit):
            meta = result["metadata"]
            self.assertTrue(meta["stable_i_plus_j_calibration_is_an_explicit_assumption"])
            self.assertTrue(meta["common_age_jump_is_an_explicit_naturalness_assumption"])
            self.assertFalse(meta["path_geometry_alone_forces_common_age_jump"])
            self.assertFalse(meta["actual_target_assignment_identified"])
            self.assertFalse(meta["actual_individual_target_exponents_identified"])
            self.assertFalse(meta["arbitrary_order_actual_target_completion_constructed"])
            self.assertFalse(meta["natural_area_partner_constructed"])
            self.assertFalse(meta["C002_proved"])
            self.assertFalse(meta["Z_n_equals_one_proved"])
            self.assertFalse(meta["original_problem_solved"])
        self.assertEqual(self.audit["conclusion"]["exact_age3_first_step_differences"], [-2, 0, 2])
        self.assertTrue(self.audit["conclusion"]["3507_is_not_a_count_of_actual_candidate_rules"])

    def test_10_main_build_isolated_from_saved_target_and_audit(self) -> None:
        with mock.patch.object(ac.sc, "saved_residuals",
                               side_effect=AssertionError("target residual called")), \
             mock.patch.object(ac, "build_saved_target_audit",
                               side_effect=AssertionError("audit called")), \
             mock.patch.object(ac.research, "load_targets",
                               side_effect=AssertionError("target read")):
            rebuilt = ac.build_analysis()
        self.assertEqual(rebuilt, self.main)
        self.assertFalse(rebuilt["summary"]["saved_target_read"])
        self.assertFalse(rebuilt["metadata"]["finite_saved_target_audit_in_main_witness"])

    def test_11_field_byte_determinism_and_project_cli(self) -> None:
        self.assertEqual(WITNESS.read_bytes(), serialized(self.main))
        self.assertEqual(AUDIT.read_bytes(), serialized(self.audit))
        self.assertEqual(ac.verify_witness()["formula_anchor_splits"], 110)
        audit_summary = ac.verify_audit_witness()
        self.assertEqual(audit_summary["anchor_exact_transitions_or_current_states"], 3507)
        self.assertFalse(audit_summary["whole_order9_general_separable_class_exhausted"])
        for option in ("--verify", "--verify-audit"):
            result = subprocess.run([sys.executable, "-m",
                                     "typeb.rowmotion.area_four_overflow_anchor_cohort_birth", option],
                                    cwd=ROOT, env=environment(), text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            self.assertEqual(result.returncode, 0, result.stderr)
            output = json.loads(result.stdout)
            self.assertFalse(output["original_problem_solved"])

    def test_12_standard_library_replay_normal_mode(self) -> None:
        result = run_replay()
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertTrue(output["field_identical"] and output["byte_identical"])
        self.assertTrue(output["audit_field_identical"] and output["audit_byte_identical"])
        self.assertEqual(output["main_sha256"], HASH)
        self.assertEqual(output["audit_sha256"], AUDIT_HASH)
        self.assertEqual(output["anchor_exact_transitions_or_current_states"], 3507)
        self.assertEqual(output["parents_with_solutions"], 574)
        self.assertFalse(output["whole_order9_general_separable_class_exhausted"])
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])

    def test_13_optimized_refusal_and_optimized_independent_replay(self) -> None:
        refused = subprocess.run([sys.executable, "-O", "-m",
                                  "typeb.rowmotion.area_four_overflow_anchor_cohort_birth", "--verify"],
                                 cwd=ROOT, env=environment(), text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("optimized mode is refused", refused.stderr)
        result = run_replay(optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["explicit_actual_overflow_paths"], 49)
        self.assertEqual(output["round141_old_completions_retained"], 0)
        self.assertFalse(output["path_geometry_alone_forces_common_age_jump"])
        self.assertFalse(output["target_file_read"])

    def test_14_tamper_overwrite_invalid_ast_json_types_and_no_solver(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bad = root / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_anchor_splits"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(ac.VerificationError):
                ac.verify_witness(bad)
            with self.assertRaises(ac.VerificationError):
                ac.write_new({}, bad)
            rejected = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("replay failed", rejected.stderr)
        invalid = [lambda: ac.anchor_split(2, 0), lambda: ac.anchor_split(3, -1),
                   lambda: ac.calibrated_row((1, 2), 3, 1),
                   lambda: ac.calibrated_row((1, 2.0), 3, 0),
                   lambda: ac.generated_signature(3, 2, 0, []),
                   lambda: ac.predicted_age3_rows({0: (), 1: (), 2: (1, 2), 3: (7,)}),
                   lambda: ac.global_anchor_audit({8: []}, Counter())]
        for call in invalid:
            with self.assertRaises(ValueError):
                call()
        for path in (MODULE, VERIFIER, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8")); imported = set()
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
        self.assertNotIn("from typeb", text); self.assertNotIn("import typeb", text)
        self.assertNotIn("polynomials.json", text)
        def check(value) -> None:
            if isinstance(value, dict):
                for item in value.values(): check(item)
            elif isinstance(value, list):
                for item in value: check(item)
            else:
                self.assertNotIsInstance(value, float)
        check(self.main); check(self.audit)

    def test_15_theorem_log_registration_navigation_and_quick_counts(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区锚点cohort分裂.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第142轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理148.1", "定理148.2", "有限审计148.3", "有限计算148.4",
                       "8055", "1497412", "3507", "共同跳量", HASH, AUDIT_HASH,
                       "whole_order9_general_separable_class_exhausted=false", "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        self.assertIn("第143轮", log)
        self.assertIn("共同跳量", log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮", (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T177", registry); self.assertIn("id: T178", registry)
        self.assertIn("第147轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区锚点cohort分裂验证.py", test_readme)
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertEqual(digest(WITNESS), HASH); self.assertEqual(digest(AUDIT), AUDIT_HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
