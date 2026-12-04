#!/usr/bin/env python3
from __future__ import annotations

import ast
import hashlib
import json
import math
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from unittest import mock

from typeb.core import research
from typeb.rowmotion import area_four_deep_rank_geometry as adrg
from typeb.rowmotion import area_four_overflow_arbitrary_age as aoaa
from typeb.rowmotion import area_four_overflow_joint_registers as aojr
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区联合寄存器.json"
VERIFIER = ROOT / "测试" / "只读面积四越区联合寄存器验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_joint_registers.py"
HASH = "19e7bc0d0e2bde8582fd5af4fb93ffdd7895f93b8621901850ee1515fc7783c4"
OLD125 = ROOT / "见证" / "行运动" / "面积四越区任意年龄函数.json"
OLD125_HASH = "344dfd81457f05f40eed978cdc26025248bef5b056c6d39be07183db0d1277d0"
OLD124 = ROOT / "见证" / "行运动" / "面积四越区年龄曲率.json"
OLD124_HASH = "a65bff26648b2e53f2a7e5679883397fce628ef23e0c95bac99889b7c73276c5"
OLD123 = ROOT / "见证" / "行运动" / "面积四越区年龄斜率.json"
OLD123_HASH = "70090a3776904c8f9a8891872e22c86393eff897fee647dec783b3e2a44b3530"
OLD122 = ROOT / "见证" / "行运动" / "面积四越区寄存器可分性.json"
OLD122_HASH = "edb0730f8b1ebb4b65286397ad039e58301a30888455a1db336dc108ce7ed8fb"
OLD121 = ROOT / "见证" / "行运动" / "面积四浅层越区窗口.json"
OLD121_HASH = "e099f00838c61e5346c3832a25b6a4e0991d833771fc82b04ead20c79d9712a7"
OLD120 = ROOT / "见证" / "行运动" / "面积四深层秩解码.json"
OLD120_HASH = "d8ba2fdfa3d6ea6843e64fec1d8bd9dc7c3238bc01ba4632cde7b24b355e5996"
OLD119 = ROOT / "见证" / "行运动" / "面积四局部行几何.json"
OLD119_HASH = "c2e00289e9c6385c97cb02766b9d2bbe873406c067d55ed37bf405afb119900c"
OLD113 = ROOT / "见证" / "行运动" / "面积四全覆盖分配积压.json"
OLD113_HASH = "c28fa4e6947c38fae897b057885720c02d2c6c9f5ee1cadcac42a6d5ca34fdc7"
RESIDUAL = {
    4: Counter({3: 1}),
    5: Counter({4: 2, 5: 1}),
    6: Counter({5: 3, 6: 2, 7: 1}),
    7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
    8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}),
    9: Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1}),
}
EXPECTED_A = {
    (2, 0): 0, (3, 0): 0, (4, 0): 1, (5, 0): 1, (6, 0): 2, (7, 0): 2,
    (2, 1): 0, (3, 1): 1, (4, 1): 0, (5, 1): 0, (6, 1): 0,
    (2, 2): -2, (3, 2): -1, (4, 2): 0, (5, 2): 0,
    (3, 3): 0, (4, 3): -2,
}
EXPECTED_B = {
    (3, 0): 2, (4, 0): 2, (5, 0): 2, (6, 0): 2, (7, 0): 0, (8, 0): -1,
    (3, 1): 1, (4, 1): 1, (5, 1): 0, (6, 1): 1, (7, 1): 1,
    (3, 2): 0, (4, 2): 0, (5, 2): 0, (6, 2): -1,
    (4, 3): -1, (5, 3): 0,
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_overflow_joint_registers", *args]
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


class Round126Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = aojr.build_analysis()
        cls.audit = aojr.saved_target_audit()

    def test_01_frozen_hash_metadata_and_eight_old_witnesses(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 322808)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        self.assertEqual(metadata["round"], 126)
        for key in ("two_register_additive_rule_class_defined",
                    "zero_mixed_rectangle_identity_proved",
                    "cartesian_product_converse_proved", "age_wise_gauge_freedom_proved",
                    "joint_translation_increment_formulas_proved"):
            self.assertTrue(metadata[key], key)
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "actual_nonrectangular_domain_converse_claimed",
                    "finite_saved_target_completion_in_main_witness",
                    "arbitrary_order_joint_rule_constructed",
                    "nonzero_mixed_rectangle_rule_constructed",
                    "general_nonseparable_rules_excluded", "actual_target_assignment_identified",
                    "actual_individual_target_exponents_proved", "natural_area_partner_constructed",
                    "C002_proved", "Z_n_equals_one_proved", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for path, expected in ((OLD125, OLD125_HASH), (OLD124, OLD124_HASH),
                               (OLD123, OLD123_HASH), (OLD122, OLD122_HASH),
                               (OLD121, OLD121_HASH), (OLD120, OLD120_HASH),
                               (OLD119, OLD119_HASH), (OLD113, OLD113_HASH)):
            self.assertEqual(digest(path), expected)

    def test_02_formula_census_and_242905_symbolic_translations(self) -> None:
        rows = self.rebuilt["formula_orders"]
        self.assertEqual([row["n"] for row in rows], list(range(4, 101)))
        self.assertEqual(sum(row["overflow_pair_count"] for row in rows), 84281)
        for row in rows:
            n = row["n"]
            expected = math.comb(n - 2, 2) - max(n - 5, 0) ** 2 // 4
            self.assertEqual(row["overflow_pair_count"], expected)
            self.assertFalse(row["saved_target_read"])
        translations = self.rebuilt["formula_translation_orders"]
        self.assertEqual([row["n"] for row in translations], list(range(4, 100)))
        totals = Counter()
        expected_formulas = {
            "i": ["1-(B(j+1,a)-B(j,a))"],
            "j": ["1-(A(i+1,a)-A(i,a))"],
            "gap": ["2-(A(i+1,a)-A(i,a)+B(j+1,a)-B(j,a))"],
        }
        for row in translations:
            self.assertFalse(row["direct_actual_paths_checked"])
            self.assertFalse(row["saved_target_read"])
            self.assertTrue(row["candidate_layer_shifts_are_not_forced_to_be_constant"])
            expected_shifts = {"i": [1], "j": [1], "gap": [2]}
            formulas = dict(expected_formulas)
            if row["n"] == 4:
                expected_shifts["j"] = []
                formulas["j"] = []
            self.assertEqual(row["naive_layer_shifts"], expected_shifts)
            self.assertEqual(row["candidate_layer_shift_formulas"], formulas)
            for motion in aojr.MOTIONS:
                totals[motion] += row["translation_counts"][motion]
        self.assertEqual(dict(totals), {"i": 81784, "j": 79337, "gap": 81784})
        self.assertEqual(sum(totals.values()), 242905)
        summary = self.rebuilt["summary"]
        self.assertEqual(summary["formula_total_translations"], 242905)
        self.assertEqual(summary["formula_joint_coordinate_translations"], dict(totals))

    def test_03_direct_131_paths_and_267_actual_translations(self) -> None:
        orders = self.rebuilt["direct_orders"]
        self.assertEqual([row["n"] for row in orders], list(range(4, 13)))
        checked = 0
        for order in orders:
            n = order["n"]
            for row in order["records"]:
                i, j, age = row["pair_i"], row["pair_j"], row["age"]
                word = asow.shallow_pair_word(i, j, age)
                self.assertEqual(word, row["path_word"])
                gsp.validate_word(n, word)
                self.assertEqual(research.area(word), 4)
                self.assertEqual(research.path_cells(word), asow.pair_cells(i, j))
                partition = asf.cross_pair_target(n, i, j)
                self.assertEqual(gsp.path_from_partition(n, partition), word)
                self.assertEqual(gsp.root_filter_partition(n, word), partition)
                decoded = adrg.decode_word(word)
                self.assertEqual((decoded["pair_i"], decoded["pair_j"]), (i, j))
                self.assertFalse(decoded["in_stable_range"])
                checked += 1
        self.assertEqual(checked, 131)
        translations = self.rebuilt["direct_translation_orders"]
        totals = Counter()
        count = 0
        for order in translations:
            self.assertTrue(order["direct_actual_paths_checked"])
            self.assertFalse(order["saved_target_read"])
            for motion in aojr.MOTIONS:
                totals[motion] += order["translation_counts"][motion]
            for row in order["records"]:
                start = asow.shallow_pair_word(row["start_i"], row["start_j"], row["age"])
                end = asow.shallow_pair_word(row["end_i"], row["end_j"], row["age"])
                self.assertEqual((row["start_word"], row["end_word"]), (start, end))
                for n, word in ((row["start_n"], start), (row["end_n"], end)):
                    gsp.validate_word(n, word)
                    self.assertEqual(research.area(word), 4)
                self.assertEqual(row["end_naive_layer"] - row["start_naive_layer"],
                                 row["naive_layer_shift"])
                self.assertTrue(row["age_preserved"])
                count += 1
        self.assertEqual(count, 267)
        self.assertEqual(dict(totals), {"i": 98, "j": 71, "gap": 98})

    def test_04_joint_evaluation_and_all_422_zero_defect_rectangles(self) -> None:
        A = {(2, 0): 7, (3, 0): -4}
        B = {(4, 0): 5, (5, 0): 11}
        self.assertEqual(aojr.joint_layer(6, 2, 5, A, B), -11)
        self.assertEqual(aojr.mixed_rectangle_defect(2, 4, 3, 5, 0, A, B), 0)
        certificate = self.rebuilt["rectangle_certificate"]
        self.assertEqual(certificate["actual_coordinate_rectangles_checked"], 422)
        self.assertEqual(self.rebuilt["summary"]["actual_fixed_age_rectangles"], 422)
        self.assertTrue(certificate["identity_proved_by_cancellation"])
        self.assertTrue(certificate["converse_limited_to_cartesian_product_domain"])
        self.assertFalse(certificate["converse_asserted_on_actual_nonrectangular_domain"])
        self.assertFalse(certificate["saved_target_read"])
        for example in certificate["examples"]:
            self.assertEqual(example["mixed_rectangle_defect"], 0)

    def test_05_cartesian_reconstruction_and_age_wise_gauge(self) -> None:
        age = 0
        i0, j0 = 2, 4
        H = {(i, j): i * i + 3 * j - 2 for i in (2, 3) for j in (4, 5)}
        A = {(i, age): H[i, j0] - H[i0, j0] for i in (2, 3)}
        B = {(j, age): H[i0, j] for j in (4, 5)}
        for (i, j), value in H.items():
            defect = (H[i, j] - H[i0, j] - H[i, j0] + H[i0, j0])
            self.assertEqual(defect, 0)
            self.assertEqual(A[i, age] + B[j, age], value)
        self.assertEqual(aojr.mixed_rectangle_defect(2, 4, 3, 5, age, A, B), 0)
        gauge = self.rebuilt["gauge_certificate"]
        self.assertEqual(gauge["actual_paths_checked"], 131)
        self.assertTrue(gauge["one_independent_gauge_function_for_each_age"])
        self.assertTrue(gauge["H_and_candidate_layer_are_invariant"])
        for row in gauge["examples"]:
            self.assertEqual(row["H_before"], row["H_after"])
        self.assertFalse(gauge["saved_target_read"])

    def test_06_three_joint_translation_formulas_and_numeric_instance(self) -> None:
        expected_endpoints = {"i": (8, 2, 6), "j": (7, 3, 5), "gap": (8, 3, 6)}
        for motion, endpoint in expected_endpoints.items():
            row = aojr.translation_coordinates(motion, 7, 2, 5)
            self.assertEqual((row["end_n"], row["end_i"], row["end_j"]), endpoint)
            self.assertEqual(row["age"], 1)
            self.assertTrue(row["age_preserved"])
            self.assertFalse(row["saved_target_read"])
        numeric = self.rebuilt["translation_numeric_certificate"]
        self.assertEqual(numeric["start_n_i_j"], [7, 2, 5])
        self.assertEqual(numeric["demo_A"], "A(i,a)=i-3a")
        self.assertEqual(numeric["demo_B"], "B(j,a)=2j+a")
        self.assertEqual([row["motion"] for row in numeric["records"]],
                         ["i", "j", "gap"])
        self.assertEqual([row["numeric_candidate_layer_shift"]
                          for row in numeric["records"]], [-1, 0, -1])
        self.assertEqual(self.rebuilt["summary"]["numeric_candidate_layer_shifts"],
                         [-1, 0, -1])
        for row in numeric["records"]:
            self.assertEqual(row["end_layer"] - row["start_layer"],
                             row["numeric_candidate_layer_shift"])
        self.assertTrue(numeric["shows_old_constant_single_register_shifts_need_not_hold"])
        self.assertTrue(numeric["demo_is_not_a_natural_area_partner"])
        with self.assertRaises(ValueError):
            aojr.translation_coordinates("j", 4, 2, 3)

    def test_07_deterministic_rebuild_and_frozen_byte_identity(self) -> None:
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
        self.assertEqual(json.loads(verified.stdout)["formula_total_translations"], 242905)
        self.assertEqual(json.loads(verified.stdout)["actual_fixed_age_rectangles"], 422)
        self.assertEqual(digest(WITNESS), HASH)

    def test_08_main_build_isolated_from_saved_targets(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")), \
             mock.patch.object(asow, "saved_target_audit", side_effect=AssertionError("old audit")), \
             mock.patch.object(aoaa, "saved_target_audit", side_effect=AssertionError("round125 audit")), \
             mock.patch.object(aojr, "saved_target_audit", side_effect=AssertionError("new audit")):
            after = json.dumps(aojr.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        self.assertFalse(self.rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("explicit_joint_completion", self.rebuilt)

    def test_09_tamper_replay_and_overwrite_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["actual_fixed_age_rectangles"] += 1
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(aojr.VerificationError):
                aojr.verify_witness(bad)
            replay = run_replay(bad, with_hash=False)
            self.assertNotEqual(replay.returncode, 0)
            self.assertIn("replay failed", replay.stderr)
        refused = run_module("--output", str(WITNESS))
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("refusing to overwrite", refused.stderr)
        self.assertEqual(digest(WITNESS), HASH)

    def test_10_optimized_refusal_and_independent_replay_both_modes(self) -> None:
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
            self.assertEqual(output["formula_overflow_positions"], 84281)
            self.assertEqual(output["formula_total_translations"], 242905)
            self.assertEqual(output["formula_joint_coordinate_translations"],
                             {"i": 81784, "j": 79337, "gap": 81784})
            self.assertEqual(output["direct_overflow_paths"], 131)
            self.assertEqual(output["direct_total_translations"], 267)
            self.assertEqual(output["direct_joint_coordinate_translations"],
                             {"i": 98, "j": 71, "gap": 98})
            self.assertEqual(output["actual_fixed_age_rectangles"], 422)
            self.assertEqual(output["gauge_paths_checked"], 131)
            self.assertEqual(output["numeric_candidate_layer_shifts"], [-1, 0, -1])
            self.assertEqual(output["exhaustive_actual_path_crosscheck"],
                             {"path_orders": [4, 7], "actual_overflow_paths_checked": 19})
            for key in ("project_module_imported", "target_file_read", "solver_used",
                        "writes_files", "arbitrary_order_joint_rule_constructed",
                        "nonzero_mixed_rectangle_rule_constructed",
                        "actual_target_assignment_identified", "original_problem_solved"):
                self.assertFalse(output[key], key)

    def test_11_invalid_inputs_ast_and_no_solver_backdoor(self) -> None:
        calls = (
            lambda: aojr.validate_order(3),
            lambda: aojr.validate_pair(2, 2),
            lambda: aojr.validate_motion("age"),
            lambda: aojr.joint_layer(4, 2, 3, {}, {}),
            lambda: aojr.joint_layer(4, 2, 3, {(2, 0): 2.0}, {(3, 0): 2}),
            lambda: aojr.joint_layer(4, 2, 3, {(2, -1): 2}, {(3, 0): 2}),
            lambda: aojr.mixed_rectangle_defect(3, 4, 2, 5, 0, {}, {}),
            lambda: aojr.mixed_rectangle_defect(2, 4, 3, 5, -1, {}, {}),
            lambda: aojr.translation_coordinates("age", 4, 2, 3),
            lambda: aojr.translation_coordinates("j", 4, 2, 3),
            lambda: aojr.saved_target_audit(ROOT / "不存在的保存目标.json"),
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
            self.assertNotIn("milp(", path.read_text(encoding="utf-8"))

    def test_12_saved_target_residual_and_exact_explicit_tables(self) -> None:
        self.assertEqual(self.audit["certificate_orders"], [4, 9])
        self.assertEqual(self.audit["residual_layers"], {
            str(n): [[key, RESIDUAL[n][key]] for key in sorted(RESIDUAL[n])]
            for n in range(4, 10)
        })
        completion = self.audit["explicit_joint_completion"]
        A, B = aojr.explicit_joint_values()
        self.assertEqual(A, EXPECTED_A)
        self.assertEqual(B, EXPECTED_B)
        self.assertEqual(completion["explicit_A"],
                         [[i, age, EXPECTED_A[i, age]] for i, age in sorted(EXPECTED_A)])
        self.assertEqual(completion["explicit_B"],
                         [[j, age, EXPECTED_B[j, age]] for j, age in sorted(EXPECTED_B)])
        self.assertEqual((completion["A_value_count"], completion["B_value_count"]), (17, 17))
        self.assertTrue(completion["every_listed_value_is_used"])
        self.assertEqual(completion["round125_minimum_failure_orders"],
                         {"i": 7, "j": 7, "gap": 9})
        self.assertTrue(self.audit["target_file_read"])
        for key in ("used_in_main_construction", "solver_used",
                    "saved_target_provenance_independently_recomputed",
                    "arbitrary_order_joint_completion_constructed",
                    "general_nonseparable_pair_age_rule_excluded",
                    "general_shallow_only_repair_excluded",
                    "actual_individual_target_exponents_identified",
                    "oldest_first_deep_assignment_actual_status_identified",
                    "arbitrary_order_actual_target_theorem", "natural_area_partner_constructed",
                    "original_problem_solved"):
            self.assertFalse(self.audit[key], key)

    def test_13_all_49_assignments_recomputed_without_assignment_variables(self) -> None:
        completion = self.audit["explicit_joint_completion"]
        rows = completion["low_order_assignments"]
        self.assertEqual(completion["orders_with_exact_residual_match"], [4, 5, 6, 7, 8, 9])
        self.assertEqual(completion["path_counts_by_order"],
                         {"4": 1, "5": 3, "6": 6, "7": 9, "8": 13, "9": 17})
        self.assertEqual(completion["total_actual_paths"], 49)
        self.assertEqual(len(rows), 49)
        self.assertEqual(len({row["path_word"] for row in rows}), 49)
        expected_rows = []
        for n in range(4, 10):
            actual = aors.overflow_records(n, direct=True)
            self.assertEqual(len(actual), sum(RESIDUAL[n].values()))
            for path in actual:
                i, j, age = path["pair_i"], path["pair_j"], path["age"]
                h = EXPECTED_A[i, age] + EXPECTED_B[j, age]
                layer = i + j - h
                expected_rows.append((n, i, j, age, h, layer, path["path_word"]))
                gsp.validate_word(n, path["path_word"])
                self.assertEqual(research.area(path["path_word"]), 4)
        observed = [(row["n"], row["pair_i"], row["pair_j"], row["age"],
                     row["H_value"], row["forced_layer"], row["path_word"])
                    for row in rows]
        self.assertEqual(observed, expected_rows)
        for n in range(4, 10):
            order_rows = [row for row in rows if row["n"] == n]
            self.assertEqual(Counter(row["forced_layer"] for row in order_rows), RESIDUAL[n])
            self.assertEqual(completion["layer_distributions"][str(n)],
                             [[key, RESIDUAL[n][key]] for key in sorted(RESIDUAL[n])])
        representatives = {(row["n"], row["pair_i"], row["pair_j"]): row["forced_layer"]
                           for row in rows}
        self.assertEqual([representatives[key] for key in
                          ((4, 2, 3), (7, 2, 6), (7, 3, 6), (7, 5, 6),
                           (9, 2, 8), (9, 3, 5), (9, 4, 5), (9, 7, 8))],
                         [3, 6, 7, 8, 11, 8, 11, 14])
        for key in ("solver_used", "binary_assignment_variables_used",
                    "artificial_coefficient_bound_used", "arbitrary_order_completion_constructed",
                    "natural_area_partner_constructed", "actual_individual_target_exponents_identified"):
            self.assertFalse(completion[key], key)

    def test_14_finite_completion_separability_and_nondegeneracy_boundaries(self) -> None:
        completion = self.audit["explicit_joint_completion"]
        self.assertEqual(completion["mixed_rectangle_defect_for_this_entire_rule_class"], 0)
        self.assertTrue(completion["completion_is_additively_separable_not_a_mixed_coupling"])
        self.assertTrue(completion["nontrivial_A_and_B_values_are_used"])
        self.assertTrue(completion[
            "degenerate_i_only_or_j_only_completion_through_order_9_is_excluded_by_round125"])
        self.assertTrue(self.audit[
            "two_register_additive_class_has_explicit_completion_through_order_9"])
        for key in ("old_single_register_obstructions_extend_to_this_joint_class",
                    "saved_target_requires_nonzero_mixed_rectangle_defect_through_order_9",
                    "joint_reading_is_equated_with_nonseparability"):
            self.assertFalse(self.audit[key], key)
        previous = aoaa.saved_target_audit()
        self.assertTrue(previous["all_three_arbitrary_register_age_function_classes_falsified"])
        self.assertEqual(previous["minimum_failure_orders_in_this_saved_target"],
                         {"i": 7, "j": 7, "gap": 9})

    def test_15_theorem_log_registration_and_navigation(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区联合寄存器.md").read_text(encoding="utf-8")
        for phrase in ("定理132.1", "定理132.2", "定理132.3", "有限完成132.4",
                       "笛卡尔积", "422", "49", "322808", HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第126轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in (HASH, "证据分级", "保存目标", "有限完成", "任意阶",
                       "scratch", "-20", "27.000000000000163", "联合寄存器不等于不可分离"):
            self.assertIn(phrase, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 130", registry)
        self.assertIn("id: T149", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("126", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for path, expected in ((OLD125, OLD125_HASH), (OLD124, OLD124_HASH),
                               (OLD123, OLD123_HASH), (OLD122, OLD122_HASH),
                               (OLD121, OLD121_HASH), (OLD120, OLD120_HASH),
                               (OLD119, OLD119_HASH), (OLD113, OLD113_HASH)):
            self.assertEqual(digest(path), expected)


if __name__ == "__main__":
    unittest.main()
