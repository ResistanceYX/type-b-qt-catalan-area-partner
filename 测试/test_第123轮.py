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
from typeb.rowmotion import area_four_overflow_age_slope as aofs
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区年龄斜率.json"
VERIFIER = ROOT / "测试" / "只读面积四越区年龄斜率验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_age_slope.py"
HASH = "70090a3776904c8f9a8891872e22c86393eff897fee647dec783b3e2a44b3530"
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
    4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
    6: Counter({5: 3, 6: 2, 7: 1}),
    7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
    8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}),
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_overflow_age_slope", *args]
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


class Round123Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = aofs.build_analysis()
        cls.audit = aofs.saved_target_audit()

    def test_01_frozen_hash_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 291206)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("closed_overflow_paths_and_age_transitions_replayed",
                    "constant_register_controlled_age_increment_proved",
                    "rectangle_defect_factorization_proved"):
            self.assertTrue(metadata[key], key)
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "finite_saved_target_falsifications_in_main_witness",
                    "age_slope_rule_constructed", "general_nonseparable_rules_excluded",
                    "actual_target_assignment_identified",
                    "actual_individual_target_exponents_proved",
                    "natural_area_partner_constructed", "C002_proved",
                    "Z_n_equals_one_proved", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for path, expected in ((OLD122, OLD122_HASH), (OLD121, OLD121_HASH),
                               (OLD120, OLD120_HASH), (OLD119, OLD119_HASH),
                               (OLD113, OLD113_HASH)):
            self.assertEqual(digest(path), expected)

    def test_02_formula_census_and_all_79528_transitions(self) -> None:
        rows = self.rebuilt["formula_orders"]
        self.assertEqual([row["n"] for row in rows], list(range(4, 101)))
        self.assertEqual(sum(row["overflow_pair_count"] for row in rows), 84281)
        transitions = self.rebuilt["formula_transition_orders"]
        self.assertEqual([row["n"] for row in transitions], list(range(4, 100)))
        self.assertEqual(sum(row["transition_count"] for row in transitions), 79528)
        for row in rows:
            n = row["n"]
            expected = math.comb(n - 2, 2) - max(n - 5, 0) ** 2 // 4
            self.assertEqual(row["overflow_pair_count"], expected)
            self.assertFalse(row["saved_target_read"])
        for row in transitions:
            n = row["n"]
            expected_records = []
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    coordinates = asow.pair_coordinates(n, i, j)
                    if coordinates["overflow"] and coordinates["age"] < i:
                        expected_records.append((i, j, coordinates["age"]))
            self.assertEqual(row["transition_count"], len(expected_records))
            suffixes = Counter("EE" if age == 0 else "NE"
                               for _, _, age in expected_records)
            self.assertEqual(row["by_suffix"],
                             [[key, suffixes[key]] for key in ("EE", "NE")])
            for register in aofs.REGISTERS:
                values = Counter(aofs.register_value(register, i, j)
                                 for i, j, _ in expected_records)
                self.assertEqual(row["by_register"][register],
                                 [[key, values[key]] for key in sorted(values)])
            self.assertFalse(row["direct_actual_suffix_and_area_cells_checked"])
            self.assertFalse(row["saved_target_read"])

    def test_03_direct_paths_transitions_and_partition_inverses(self) -> None:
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
        transitions = self.rebuilt["direct_transition_orders"]
        self.assertEqual([row["n"] for row in transitions], list(range(4, 12)))
        suffixes = Counter()
        count = 0
        for order in transitions:
            self.assertTrue(order["direct_actual_suffix_and_area_cells_checked"])
            self.assertFalse(order["saved_target_read"])
            for row in order["records"]:
                n, i, j, age = row["n"], row["pair_i"], row["pair_j"], row["age"]
                start, end = row["start_word"], row["end_word"]
                self.assertEqual(start, asow.shallow_pair_word(i, j, age))
                self.assertEqual(end, asow.shallow_pair_word(i, j, age + 1))
                self.assertEqual(end, start + row["suffix"])
                self.assertEqual(row["suffix"], "EE" if age == 0 else "NE")
                gsp.validate_word(n, start)
                gsp.validate_word(n + 1, end)
                self.assertEqual(research.area(start), 4)
                self.assertEqual(research.area(end), 4)
                self.assertEqual(research.path_cells(start), asow.pair_cells(i, j))
                self.assertEqual(research.path_cells(end), asow.pair_cells(i, j))
                suffixes[row["suffix"]] += 1
                count += 1
        self.assertEqual(count, 86)
        self.assertEqual(suffixes, Counter({"EE": 36, "NE": 50}))

    def test_04_arbitrary_order_age_slope_algebra(self) -> None:
        f = {2: 7, 5: -3}
        g = {2: -4, 5: 9}
        a, b = 2, 6
        h = lambda x, age: f[x] + age * g[x]
        defect = h(2, a) + h(5, b) - h(2, b) - h(5, a)
        self.assertEqual(defect, (a - b) * (g[2] - g[5]))
        equal = {2: -3, 5: -3}
        h2 = lambda x, age: f[x] + age * equal[x]
        self.assertEqual(h2(2, a) + h2(5, b) - h2(2, b) - h2(5, a), 0)
        values = [aofs.age_slope_layer(n, 4, 7, "i", {4: 3}, {4: -2})
                  for n in (10, 11, 12)]
        self.assertEqual(values[1] - values[0], 2)
        self.assertEqual(values[2] - values[1], 2)
        self.assertEqual(values[2] - 2 * values[1] + values[0], 0)
        self.assertEqual(aofs.age_slope_layer(4, 2, 3, "i", {2: 2}, {}), 3)
        self.assertTrue(self.rebuilt["arbitrary_order_theorems"][
            "equal_register_slopes_give_zero_defect_and_round122_linear_age_subclass"])
        self.assertNotIn("round122_zero_rectangle_class_is_the_constant_slope_subclass",
                         self.rebuilt["arbitrary_order_theorems"])

    def test_05_normalized_values_and_explicit_layer_evaluation(self) -> None:
        expected = {
            ("i", "g2_minus_one"): ({2: 2, 3: 2, 4: 3}, {2: -1, 3: -2}),
            ("i", "g2_minus_two"): ({2: 2, 3: 3, 4: 4}, {2: -2, 3: -2}),
            ("j", ""): ({3: 2, 4: 2, 5: 2}, {3: -1, 4: -1}),
            ("gap", "g3_minus_two_f4_zero"):
                ({1: 2, 2: 2, 3: 2, 4: 0}, {1: -1, 2: -1, 3: -2}),
            ("gap", "g3_minus_three_f4_one"):
                ({1: 2, 2: 2, 3: 2, 4: 1}, {1: -1, 2: -1, 3: -3}),
        }
        for key, values in expected.items():
            self.assertEqual(aofs.normalized_values(*key), values)
        f, g = expected[("j", "")]
        collision_f = dict(f)
        collision_f[6] = 2
        self.assertEqual(aofs.age_slope_layer(7, 2, 4, "j", collision_f, g), 6)
        self.assertEqual(aofs.age_slope_layer(7, 2, 6, "j", collision_f, g), 6)

    def test_06_deterministic_rebuild_and_frozen_byte_identity(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            first = Path(folder) / "first.json"
            second = Path(folder) / "second.json"
            for output in (first, second):
                result = run_module("--output", str(output))
                self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(first.read_bytes(), second.read_bytes())
            self.assertEqual(first.read_bytes(), WITNESS.read_bytes())
        self.assertEqual(digest(WITNESS), HASH)

    def test_07_main_build_isolated_from_saved_targets(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")), \
             mock.patch.object(asow, "saved_target_audit", side_effect=AssertionError("old audit")), \
             mock.patch.object(aofs, "saved_target_audit", side_effect=AssertionError("new audit")):
            after = json.dumps(aofs.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        self.assertFalse(self.rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("finite_saved_target_audit", self.rebuilt)

    def test_08_tamper_replay_and_overwrite_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["direct_adjacent_age_transitions"] += 1
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(aofs.VerificationError):
                aofs.verify_witness(bad)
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
            self.assertEqual(output["formula_adjacent_age_transitions"], 79528)
            self.assertEqual(output["direct_overflow_paths"], 131)
            self.assertEqual(output["direct_adjacent_age_transitions"], 86)
            self.assertEqual((output["direct_EE_transitions"],
                              output["direct_NE_transitions"]), (36, 50))
            self.assertEqual(output["exhaustive_actual_path_crosscheck"],
                             {"path_orders": [4, 7], "actual_overflow_paths_checked": 19})
            for key in ("project_module_imported", "target_file_read", "solver_used",
                        "writes_files", "general_nonseparable_rules_excluded",
                        "actual_target_assignment_identified", "original_problem_solved"):
                self.assertFalse(output[key], key)

    def test_10_invalid_inputs_ast_and_no_solver_backdoor(self) -> None:
        calls = (
            lambda: aofs.validate_order(3),
            lambda: aofs.validate_pair(2, 2),
            lambda: aofs.validate_register("age"),
            lambda: aofs.register_value("i", 2, 2),
            lambda: aofs.transition_coordinates(6, 2, 3),
            lambda: aofs.age_slope_layer(4, 2, 3, "i", {}, {}),
            lambda: aofs.age_slope_layer(5, 2, 3, "i", {2: 2}, {}),
            lambda: aofs.age_slope_layer(4, 2, 3, "i", {2: 2.0}, {}),
            lambda: aofs.normalized_values("i"),
            lambda: aofs.normalized_values("j", "unexpected"),
            lambda: aofs.normalized_values("gap", "unexpected"),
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

    def test_11_saved_target_residual_and_five_isolated_certificates(self) -> None:
        self.assertEqual(self.audit["certificate_orders"], [4, 8])
        self.assertEqual(self.audit["residual_layers"], {
            str(n): [[key, RESIDUAL[n][key]] for key in sorted(RESIDUAL[n])]
            for n in range(4, 9)
        })
        self.assertEqual(len(self.audit["certificates"]), 5)
        self.assertTrue(self.audit["all_three_register_controlled_age_slope_classes_falsified"])
        self.assertEqual(self.audit["minimum_failure_orders_in_this_saved_target"],
                         {"i": 7, "j": 7, "gap": 8})
        for certificate in self.audit["certificates"]:
            self.assertTrue(certificate["class_falsified_by_this_finite_certificate"])
            self.assertEqual(certificate["residual_capacity_at_collision_layer"], 1)
            self.assertFalse(certificate["solver_used"])
            self.assertFalse(certificate["general_nonseparable_rules_excluded"])
            self.assertFalse(certificate["arbitrary_order_actual_target_theorem"])
            for n in certificate["low_order_exact_matches"]:
                rows = [row for row in certificate["low_order_assignments"]
                        if row["n"] == n]
                self.assertEqual(Counter(row["forced_layer"] for row in rows), RESIDUAL[n])
        self.assertTrue(self.audit["target_file_read"])
        for key in ("used_in_main_construction", "solver_used",
                    "saved_target_provenance_independently_recomputed",
                    "general_nonseparable_pair_age_rule_excluded",
                    "general_shallow_only_repair_excluded",
                    "actual_individual_target_exponents_identified",
                    "oldest_first_deep_assignment_actual_status_identified",
                    "arbitrary_order_actual_target_theorem",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(self.audit[key], key)

    def test_12_i_and_j_register_collisions(self) -> None:
        first, second, third = self.audit["certificates"][:3]
        self.assertEqual((first["branch"], second["branch"]),
                         ("g2_minus_one", "g2_minus_two"))
        self.assertEqual(first["normalized_f"], [[2, 2], [3, 2], [4, 3]])
        self.assertEqual(first["normalized_g"], [[2, -1], [3, -2]])
        self.assertEqual(second["normalized_f"], [[2, 2], [3, 3], [4, 4]])
        self.assertEqual(second["normalized_g"], [[2, -2], [3, -2]])
        self.assertEqual([[(row["pair_i"], row["pair_j"])
                           for row in first["collision"]],
                          [(row["pair_i"], row["pair_j"])
                           for row in second["collision"]]],
                         [[(2, 4), (2, 5), (2, 6)], [(2, 6), (3, 6)]])
        for branch in ("g2_minus_one", "g2_minus_two"):
            f, g = aofs.normalized_values("i", branch)
            for n in (4, 5, 6):
                self.assertEqual(aofs.layer_distribution(
                    aofs.assignment_rows(n, "i", f, g)), RESIDUAL[n])
        self.assertEqual(third["register"], "j")
        self.assertEqual(third["branch"], "unique_low_order_branch")
        self.assertEqual(third["low_order_exact_matches"], [4, 5, 6])
        self.assertEqual(third["order_7_forced_f6"], 2)
        self.assertEqual(third["order_7_age_zero_pairs_with_j6"],
                         [[2, 6], [3, 6], [4, 6], [5, 6]])
        self.assertEqual([(row["pair_i"], row["pair_j"])
                          for row in third["collision"]], [(2, 4), (2, 6)])

    def test_13_gap_two_order_7_branches_and_common_order_8_collision(self) -> None:
        certificates = self.audit["certificates"][3:]
        self.assertEqual([row["branch"] for row in certificates],
                         ["g3_minus_two_f4_zero", "g3_minus_three_f4_one"])
        self.assertEqual([row["normalized_g"] for row in certificates],
                         [[[1, -1], [2, -1], [3, -2]],
                          [[1, -1], [2, -1], [3, -3]]])
        self.assertEqual([row["normalized_f"][-1] for row in certificates],
                         [[4, 0], [4, 1]])
        for certificate in certificates:
            self.assertEqual(certificate["register"], "gap")
            self.assertEqual(certificate["low_order_exact_matches"], [4, 5, 6, 7])
            self.assertEqual(certificate["collision_order"], 8)
            self.assertEqual(certificate["forced_collision_layer"], 8)
            self.assertEqual([(row["pair_i"], row["pair_j"])
                              for row in certificate["collision"]], [(3, 4), (3, 5)])
            f, g = aofs.normalized_values("gap", certificate["branch"])
            for n in (4, 5, 6, 7):
                self.assertEqual(aofs.layer_distribution(
                    aofs.assignment_rows(n, "gap", f, g)), RESIDUAL[n])
        self.assertTrue(self.audit["gap_two_order_7_branches_have_exact_assignments"])

    def test_14_theorem_log_registration_and_navigation(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区年龄斜率.md").read_text(encoding="utf-8")
        for phrase in ("定理129.2", "有限证伪129.3", "有限证伪129.4",
                       "有限证伪129.5", "84281", "79528", "131", "86", "36", "50",
                       "291206", HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第123轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in (HASH, "证据分级", "保存目标", "有限证伪", "任意阶",
                       "scratch MILP", "TypeError", "489b", "线性年龄子类"):
            self.assertIn(phrase, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 128", registry)
        self.assertIn("id: T146", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("123", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for path, expected in ((OLD122, OLD122_HASH), (OLD121, OLD121_HASH),
                               (OLD120, OLD120_HASH), (OLD119, OLD119_HASH),
                               (OLD113, OLD113_HASH)):
            self.assertEqual(digest(path), expected)


if __name__ == "__main__":
    unittest.main()
