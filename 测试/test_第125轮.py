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
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区任意年龄函数.json"
VERIFIER = ROOT / "测试" / "只读面积四越区任意年龄函数验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_arbitrary_age.py"
HASH = "344dfd81457f05f40eed978cdc26025248bef5b056c6d39be07183db0d1277d0"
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


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_overflow_arbitrary_age", *args]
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


class Round125Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = aoaa.build_analysis()
        cls.audit = aoaa.saved_target_audit()

    def test_01_frozen_hash_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 271984)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        self.assertEqual(metadata["round"], 125)
        for key in ("arbitrary_register_age_function_class_defined",
                    "register_age_translation_shifts_proved",
                    "finite_age_table_newton_interpolation_proved"):
            self.assertTrue(metadata[key], key)
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "finite_saved_target_falsifications_in_main_witness",
                    "arbitrary_age_rule_constructed", "general_multi_register_rules_excluded",
                    "actual_target_assignment_identified",
                    "actual_individual_target_exponents_proved",
                    "natural_area_partner_constructed", "C002_proved",
                    "Z_n_equals_one_proved", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for path, expected in ((OLD124, OLD124_HASH), (OLD123, OLD123_HASH),
                               (OLD122, OLD122_HASH), (OLD121, OLD121_HASH),
                               (OLD120, OLD120_HASH), (OLD119, OLD119_HASH),
                               (OLD113, OLD113_HASH)):
            self.assertEqual(digest(path), expected)

    def test_02_formula_census_and_all_242905_translations(self) -> None:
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
        for row in translations:
            self.assertFalse(row["direct_actual_paths_checked"])
            self.assertFalse(row["saved_target_read"])
            for register in aoaa.REGISTERS:
                totals[register] += row["translation_counts"][register]
            expected_shifts = {"i": [1], "j": [1], "gap": [2]}
            if row["n"] == 4:
                expected_shifts["j"] = []
            self.assertEqual(row["candidate_layer_shifts"], expected_shifts)
        self.assertEqual(dict(totals), {"i": 81784, "j": 79337, "gap": 81784})
        self.assertEqual(sum(totals.values()), 242905)
        summary = self.rebuilt["summary"]
        self.assertEqual(summary["formula_total_translations"], 242905)
        self.assertEqual(summary["formula_register_age_translations"], dict(totals))

    def test_03_direct_paths_and_all_267_actual_translations(self) -> None:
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
        self.assertEqual([row["n"] for row in translations], list(range(4, 12)))
        totals = Counter()
        count = 0
        for order in translations:
            self.assertTrue(order["direct_actual_paths_checked"])
            self.assertFalse(order["saved_target_read"])
            for register in aoaa.REGISTERS:
                totals[register] += order["translation_counts"][register]
            for row in order["records"]:
                register = row["register"]
                start = asow.shallow_pair_word(row["start_i"], row["start_j"], row["age"])
                end = asow.shallow_pair_word(row["end_i"], row["end_j"], row["age"])
                self.assertEqual((row["start_word"], row["end_word"]), (start, end))
                for n, word in ((row["start_n"], start), (row["end_n"], end)):
                    gsp.validate_word(n, word)
                    self.assertEqual(research.area(word), 4)
                expected_shift = 2 if register == "gap" else 1
                self.assertEqual(row["candidate_layer_shift"], expected_shift)
                self.assertEqual(row["end_naive_layer"] - row["start_naive_layer"],
                                 expected_shift)
                count += 1
        self.assertEqual(count, 267)
        self.assertEqual(dict(totals), {"i": 98, "j": 71, "gap": 98})

    def test_04_arbitrary_age_evaluation_and_three_coordinate_orbits(self) -> None:
        values = {(2, 0): 9, (2, 1): -7, (2, 2): 31,
                  (3, 0): -4, (3, 1): 12}
        self.assertEqual(aoaa.age_function_layer(4, 2, 3, "i", values), -4)
        self.assertEqual(aoaa.age_function_layer(5, 2, 3, "i", values), 12)
        self.assertEqual(aoaa.age_function_layer(6, 2, 3, "i", values), -26)
        self.assertEqual(aoaa.age_function_layer(5, 2, 4, "j", {(4, 0): 8}), -2)
        self.assertEqual(aoaa.age_function_layer(5, 2, 4, "gap", {(2, 0): 8}), -2)
        samples = {
            "i": (7, 2, 5, (8, 2, 6), 1),
            "j": (7, 2, 5, (7, 3, 5), 1),
            "gap": (7, 2, 5, (8, 3, 6), 2),
        }
        for register, (n, i, j, endpoint, shift) in samples.items():
            row = aoaa.translation_coordinates(register, n, i, j)
            self.assertEqual((row["end_n"], row["end_i"], row["end_j"]), endpoint)
            start = aors.overflow_coordinates(n, i, j)
            end = aors.overflow_coordinates(*endpoint)
            self.assertEqual(start["age"], end["age"])
            self.assertEqual(aoaa.register_value(register, i, j),
                             aoaa.register_value(register, endpoint[1], endpoint[2]))
            table = {(row["register_value"], row["age"]): -13}
            start_layer = aoaa.age_function_layer(n, i, j, register, table)
            end_layer = aoaa.age_function_layer(*endpoint, register, table)
            self.assertEqual(end_layer - start_layer, shift)
        with self.assertRaises(ValueError):
            aoaa.translation_coordinates("j", 4, 2, 3)

    def test_05_newton_interpolation_for_arbitrary_finite_integer_tables(self) -> None:
        sample_sets = [[7], [3, -2], [5, -2, 7, 7, 11],
                       [3, 4, 1, 8, -3, 0], [9, -8, 14, 0, 0, 22, -5]]
        for samples in sample_sets:
            coefficients = aoaa.newton_coefficients(samples)
            self.assertEqual(len(coefficients), len(samples))
            for age, expected in enumerate(samples):
                explicit = sum(
                    sum((-1) ** (r - ell) * math.comb(r, ell) * samples[ell]
                        for ell in range(r + 1)) * math.comb(age, r)
                    for r in range(len(samples))
                )
                self.assertEqual(explicit, expected)
                self.assertEqual(aoaa.integer_valued_polynomial_value(coefficients, age),
                                 expected)
            for age in range(len(samples), len(samples) + 5):
                self.assertIs(type(aoaa.integer_valued_polynomial_value(coefficients, age)), int)
        certificate = self.rebuilt["interpolation_certificate"]
        self.assertTrue(certificate[
            "finite_arbitrary_integer_age_tables_have_integer_valued_polynomial_interpolants"])
        self.assertTrue(certificate["finite_replay_is_not_the_algebraic_proof"])
        self.assertFalse(certificate["saved_target_read"])
        self.assertEqual(len(certificate["examples"]), 2)

    def test_06_deterministic_rebuild_and_frozen_byte_identity(self) -> None:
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
        self.assertEqual(digest(WITNESS), HASH)

    def test_07_main_build_isolated_from_saved_targets(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")), \
             mock.patch.object(asow, "saved_target_audit", side_effect=AssertionError("old audit")), \
             mock.patch.object(aoaa, "saved_target_audit", side_effect=AssertionError("new audit")):
            after = json.dumps(aoaa.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        self.assertFalse(self.rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("finite_saved_target_audit", self.rebuilt)

    def test_08_tamper_replay_and_overwrite_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["direct_total_translations"] += 1
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(aoaa.VerificationError):
                aoaa.verify_witness(bad)
            replay = run_replay(bad, with_hash=False)
            self.assertNotEqual(replay.returncode, 0)
            self.assertIn("replay failed", replay.stderr)
        refused = run_module("--output", str(WITNESS))
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("refusing to overwrite", refused.stderr)
        self.assertEqual(digest(WITNESS), HASH)

    def test_09_optimized_refusal_and_independent_replay_both_modes(self) -> None:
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
            self.assertEqual(output["formula_register_age_translations"],
                             {"i": 81784, "j": 79337, "gap": 81784})
            self.assertEqual(output["direct_overflow_paths"], 131)
            self.assertEqual(output["direct_total_translations"], 267)
            self.assertEqual(output["direct_register_age_translations"],
                             {"i": 98, "j": 71, "gap": 98})
            self.assertEqual(output["exhaustive_actual_path_crosscheck"],
                             {"path_orders": [4, 7], "actual_overflow_paths_checked": 19})
            for key in ("project_module_imported", "target_file_read", "solver_used",
                        "writes_files", "general_multi_register_rules_excluded",
                        "actual_target_assignment_identified", "original_problem_solved"):
                self.assertFalse(output[key], key)

    def test_10_invalid_inputs_ast_and_no_solver_backdoor(self) -> None:
        calls = (
            lambda: aoaa.validate_order(3),
            lambda: aoaa.validate_pair(2, 2),
            lambda: aoaa.validate_register("age"),
            lambda: aoaa.register_value("i", 2, 2),
            lambda: aoaa.age_function_layer(4, 2, 3, "i", {}),
            lambda: aoaa.age_function_layer(4, 2, 3, "i", {(2, 0): 2.0}),
            lambda: aoaa.age_function_layer(4, 2, 3, "i", {(2, -1): 2}),
            lambda: aoaa.newton_coefficients([]),
            lambda: aoaa.newton_coefficients([2.0]),
            lambda: aoaa.integer_valued_polynomial_value([], 0),
            lambda: aoaa.integer_valued_polynomial_value([2], -1),
            lambda: aoaa.translation_coordinates("age", 4, 2, 3),
            lambda: aoaa.translation_coordinates("j", 4, 2, 3),
            lambda: aoaa.explicit_values("i"),
            lambda: aoaa.explicit_values("j", "unexpected"),
            lambda: aoaa.explicit_values("gap", "unexpected"),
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

    def test_11_saved_target_residual_and_four_arbitrary_function_certificates(self) -> None:
        self.assertEqual(self.audit["certificate_orders"], [4, 9])
        self.assertEqual(self.audit["residual_layers"], {
            str(n): [[key, RESIDUAL[n][key]] for key in sorted(RESIDUAL[n])]
            for n in range(4, 10)
        })
        self.assertEqual(len(self.audit["certificates"]), 4)
        self.assertTrue(self.audit["all_three_arbitrary_register_age_function_classes_falsified"])
        self.assertTrue(self.audit["all_finite_degree_polynomial_age_subclasses_falsified"])
        self.assertTrue(self.audit["nonpolynomial_age_subclasses_also_falsified"])
        self.assertEqual(self.audit["minimum_failure_orders_in_this_saved_target"],
                         {"i": 7, "j": 7, "gap": 9})
        for certificate in self.audit["certificates"]:
            self.assertTrue(certificate["class_falsified_by_this_finite_certificate"])
            self.assertFalse(certificate["solver_used"])
            self.assertFalse(certificate["general_multi_register_rules_excluded"])
            self.assertFalse(certificate["arbitrary_order_actual_target_theorem"])
            completion = certificate.get(
                "explicit_degree_3_completion_through_order_8", certificate)
            for n in completion["low_order_exact_matches"]:
                rows = [row for row in completion["low_order_assignments"] if row["n"] == n]
                self.assertEqual(Counter(row["forced_layer"] for row in rows), RESIDUAL[n])
        self.assertTrue(self.audit["target_file_read"])
        for key in ("used_in_main_construction", "solver_used",
                    "saved_target_provenance_independently_recomputed",
                    "general_multi_register_rules_excluded", "general_shallow_only_repair_excluded",
                    "actual_individual_target_exponents_identified",
                    "oldest_first_deep_assignment_actual_status_identified",
                    "arbitrary_order_actual_target_theorem", "natural_area_partner_constructed",
                    "original_problem_solved"):
            self.assertFalse(self.audit[key], key)

    def test_12_i_two_branches_and_j_continuous_layer_obstacle(self) -> None:
        first, second, third = self.audit["certificates"][:3]
        self.assertEqual((first["branch"], second["branch"]), ("A", "B"))
        self.assertEqual(first["order_4_and_5_forced_values"],
                         {"H(2,0)": 2, "H(3,0)": 2, "H(2,1)": 1})
        self.assertEqual(second["order_4_and_5_forced_values"],
                         {"H(2,0)": 2, "H(3,0)": 3, "H(2,1)": 0})
        self.assertEqual([[(row["pair_i"], row["pair_j"]) for row in first["collision"]],
                          [(row["pair_i"], row["pair_j"]) for row in second["collision"]]],
                         [[(2, 5), (2, 6)], [(2, 6), (3, 6)]])
        for branch, expected6 in (("A", [5, 5, 5, 7, 6, 6]),
                                  ("B", [7, 6, 5, 6, 5, 5])):
            values = aoaa.explicit_values("i", branch)
            for n in (4, 5, 6):
                rows = aoaa.assignment_rows(n, "i", values)
                self.assertEqual(aoaa.layer_distribution(rows), RESIDUAL[n])
                if n == 6:
                    self.assertEqual([row["forced_layer"] for row in rows], expected6)
        for certificate in (first, second):
            self.assertEqual(certificate["collision_order"], 7)
            self.assertEqual(certificate["forced_collision_layer"], 6)
            self.assertEqual(certificate["residual_capacity_at_collision_layer"], 1)
            self.assertTrue(certificate["uses_no_age_above_one_in_the_obstruction"])
            self.assertTrue(certificate[
                "all_higher_age_values_and_all_polynomial_degrees_are_irrelevant"])

        self.assertEqual(third["register"], "j")
        self.assertEqual(third["low_order_exact_matches"], [4, 5, 6])
        self.assertEqual(third["orders_4_through_6_unique_forced_values"], {
            "H(3,0)": 2, "H(3,1)": 1, "H(3,2)": 0,
            "H(4,0)": 2, "H(4,1)": 1, "H(5,0)": 2,
        })
        self.assertEqual(third["order_7_forced_H6_0"], 2)
        self.assertEqual(third["order_7_age_zero_pairs_with_j6"],
                         [[2, 6], [3, 6], [4, 6], [5, 6]])
        self.assertEqual(third["order_7_age_one_pairs_with_j5"],
                         [[2, 5], [3, 5], [4, 5]])
        self.assertEqual(third["remaining_residual_after_j6"], [[7, 3], [8, 2]])
        self.assertEqual(third["layers_with_t_equal_H5_1"], ["7-t", "8-t", "9-t"])
        self.assertTrue(third["three_layers_are_distinct_consecutive_integers"])
        self.assertTrue(third["no_choice_of_any_age_function_value_can_avoid_the_obstacle"])
        values = aoaa.explicit_values("j")
        for n in (4, 5, 6):
            self.assertEqual(aoaa.layer_distribution(aoaa.assignment_rows(n, "j", values)),
                             RESIDUAL[n])

    def test_13_gap_order_nine_translation_capacity_obstruction(self) -> None:
        certificate = self.audit["certificates"][3]
        self.assertEqual(certificate["register"], "gap")
        self.assertEqual(certificate["early_unique_forced_values"], {
            "H(1,0)": 2, "H(1,1)": 1, "H(1,2)": 0,
            "H(2,0)": 2, "H(2,1)": 1, "H(3,0)": 2,
        })
        self.assertEqual(certificate["order_7_P_pairs"], [[2, 4], [2, 5], [2, 6]])
        self.assertEqual(certificate["order_7_fixed_distribution_without_P"],
                         [[7, 3], [8, 2], [9, 1]])
        self.assertEqual(certificate["order_7_P_residual_layers"], [[6, 1], [7, 1], [8, 1]])
        self.assertEqual(certificate["order_8_translated_P_pairs"],
                         [[3, 5], [3, 6], [3, 7]])
        self.assertEqual(certificate["order_8_translated_P_distribution"],
                         [[8, 1], [9, 1], [10, 1]])
        self.assertEqual(certificate["order_8_old_fixed_distribution"],
                         [[9, 3], [10, 2], [11, 1]])
        self.assertEqual(certificate["order_8_Q_pairs"],
                         [[2, 5], [2, 6], [2, 7], [3, 4]])
        self.assertEqual(certificate["order_8_Q_residual_layers"], [[7, 2], [9, 1], [11, 1]])
        self.assertEqual(certificate["order_9_translated_Q_pairs"],
                         [[3, 6], [3, 7], [3, 8], [4, 5]])
        self.assertTrue(certificate["order_8_exactly_two_Q_paths_at_layer_7"])
        self.assertTrue(certificate["order_9_each_translated_Q_layer_is_its_order_8_layer_plus_2"])
        self.assertEqual(certificate["order_9_forced_layer_9_path_count_at_least"], 2)
        self.assertEqual(certificate["order_9_residual_capacity_at_layer_9"], 0)
        self.assertEqual(RESIDUAL[9][9], 0)
        self.assertTrue(certificate["no_choice_of_Q_or_any_higher_age_value_can_avoid_the_obstacle"])
        self.assertTrue(self.audit["gap_order_9_obstruction_is_independent_of_all_polynomial_degrees"])

    def test_14_explicit_cubic_completion_through_order_eight(self) -> None:
        certificate = self.audit["certificates"][3]
        cubic = certificate["explicit_degree_3_completion_through_order_8"]
        self.assertEqual(cubic["maximum_degree"], 3)
        self.assertEqual(cubic["low_order_exact_matches"], [4, 5, 6, 7, 8])
        self.assertTrue(cubic["shows_that_the_quadratic_order_8_obstruction_is_not_universal"])
        self.assertEqual([row["samples"] for row in cubic["samples"]],
                         [[2, 1, 0, 0], [2, 1, 0], [2, 0, 0], [0, -1], [-2]])
        self.assertEqual([row["newton_coefficients"] for row in cubic["samples"]],
                         [[2, -1, 0, 1], [2, -1, 0], [2, -2, 2], [0, -1], [-2]])
        values = aoaa.explicit_values("gap", "cubic")
        for n in range(4, 9):
            self.assertEqual(aoaa.layer_distribution(aoaa.assignment_rows(n, "gap", values)),
                             RESIDUAL[n])
        p = [row for row in cubic["low_order_assignments"]
             if row["n"] == 7 and (row["pair_i"], row["pair_j"]) in {(2, 4), (2, 5), (2, 6)}]
        q = [row for row in cubic["low_order_assignments"]
             if row["n"] == 8 and (row["pair_i"], row["pair_j"]) in {(2, 5), (2, 6), (2, 7), (3, 4)}]
        self.assertEqual([row["forced_layer"] for row in p], [6, 7, 8])
        self.assertEqual([row["forced_layer"] for row in q], [7, 9, 11, 7])

    def test_15_theorem_log_registration_and_navigation(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区任意年龄函数.md").read_text(encoding="utf-8")
        for phrase in ("定理131.1", "定理131.2", "有限证伪131.3", "有限证伪131.4",
                       "有限证伪131.5", "84281", "242905", "131", "267", "271984", HASH,
                       "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第125轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in (HASH, "证据分级", "保存目标", "有限证伪", "任意阶",
                       "scratch MILP", "-100", "三次八阶完成"):
            self.assertIn(phrase, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 128", registry)
        self.assertIn("id: T148", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("125", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for path, expected in ((OLD124, OLD124_HASH), (OLD123, OLD123_HASH),
                               (OLD122, OLD122_HASH), (OLD121, OLD121_HASH),
                               (OLD120, OLD120_HASH), (OLD119, OLD119_HASH),
                               (OLD113, OLD113_HASH)):
            self.assertEqual(digest(path), expected)


if __name__ == "__main__":
    unittest.main()
