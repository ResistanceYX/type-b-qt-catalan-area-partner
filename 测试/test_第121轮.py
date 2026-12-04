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
from pathlib import Path
from unittest import mock

from typeb.core import research
from typeb.rowmotion import area_four_deep_rank_geometry as adrg
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四浅层越区窗口.json"
VERIFIER = ROOT / "测试" / "只读面积四浅层越区窗口验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_shallow_overflow_window.py"
HASH = "e099f00838c61e5346c3832a25b6a4e0991d833771fc82b04ead20c79d9712a7"
OLD120 = ROOT / "见证" / "行运动" / "面积四深层秩解码.json"
OLD120_HASH = "d8ba2fdfa3d6ea6843e64fec1d8bd9dc7c3238bc01ba4632cde7b24b355e5996"
OLD119 = ROOT / "见证" / "行运动" / "面积四局部行几何.json"
OLD119_HASH = "c2e00289e9c6385c97cb02766b9d2bbe873406c067d55ed37bf405afb119900c"
OLD113 = ROOT / "见证" / "行运动" / "面积四全覆盖分配积压.json"
OLD113_HASH = "c28fa4e6947c38fae897b057885720c02d2c6c9f5ee1cadcac42a6d5ca34fdc7"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_shallow_overflow_window", *args]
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


class Round121Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = asow.build_analysis()

    def test_01_frozen_hash_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 185633)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("closed_shallow_pair_words_proved",
                    "suffix_area_cell_preservation_proved",
                    "finite_overflow_window_and_census_proved",
                    "uniform_fixed_cell_reading_rigidity_proved"):
            self.assertTrue(metadata[key], key)
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "actual_target_assignment_identified",
                    "actual_individual_target_exponents_proved",
                    "complete_nonrecursive_distribution_identified",
                    "natural_area_partner_constructed", "C002_proved",
                    "Z_n_equals_one_proved", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for path, expected in ((OLD120, OLD120_HASH), (OLD119, OLD119_HASH),
                               (OLD113, OLD113_HASH)):
            self.assertEqual(digest(path), expected)

    def test_02_all_165_closed_words_are_actual_paths_with_inverse_targets(self) -> None:
        orders = self.rebuilt["direct_path_orders"]
        self.assertEqual([row["n"] for row in orders], list(range(3, 13)))
        checked = 0
        for order in orders:
            n = order["n"]
            for row in order["records"]:
                i, j, age = row["pair_i"], row["pair_j"], row["age"]
                word = asow.shallow_pair_word(i, j, age)
                self.assertEqual(word, row["path_word"])
                gsp.validate_word(n, word)
                self.assertEqual(len(word), 2 * n)
                self.assertEqual(research.area(word), 4)
                self.assertEqual(research.path_cells(word), asow.pair_cells(i, j))
                target = tuple(row["target"])
                self.assertEqual(gsp.path_from_partition(n, target), word)
                self.assertEqual(gsp.root_filter_partition(n, word), target)
                decoded = adrg.decode_word(word)
                self.assertEqual(decoded["kind"], "shallow_pair")
                self.assertEqual((decoded["pair_i"], decoded["pair_j"]), (i, j))
                self.assertEqual(decoded["layer"], i + j)
                self.assertEqual(decoded["in_stable_range"], row["stable"])
                self.assertEqual([list(cell) for cell in sorted(research.path_cells(word))],
                                 row["area_cells"])
                checked += 1
        self.assertEqual(checked, 165)

    def test_03_suffix_lemma_and_every_direct_age_transition(self) -> None:
        suffix = self.rebuilt["suffix_certificate"]
        self.assertEqual(suffix["height_two_EE_lifts_checked"], 1429)
        self.assertEqual(suffix["height_zero_NE_lifts_checked"], 625)
        self.assertTrue(suffix["finite_replay_is_not_the_arbitrary_order_proof"])
        births = transitions = 0
        for order in self.rebuilt["direct_path_orders"]:
            for row in order["records"]:
                i, j, age = row["pair_i"], row["pair_j"], row["age"]
                word = row["path_word"]
                cells = asow.pair_cells(i, j)
                if age == 0:
                    births += 1
                    self.assertEqual(word, asow.birth_word(i, j))
                    self.assertEqual(word.count("N") - word.count("E"), 2)
                else:
                    transitions += 1
                    previous = asow.shallow_pair_word(i, j, age - 1)
                    self.assertEqual(word, previous + ("EE" if age == 1 else "NE"))
                    self.assertEqual(research.path_cells(previous), cells)
        self.assertEqual((births, transitions), (45, 120))

    def test_04_formula_window_and_census_closed_forms(self) -> None:
        rows = self.rebuilt["formula_orders"]
        self.assertEqual(len(rows), 98)
        self.assertEqual(sum(row["total_shallow_pairs"] for row in rows), 156849)
        self.assertEqual([asow.overflow_pair_count(n) for n in range(3, 10)],
                         [0, 1, 3, 6, 9, 13, 17])
        for row in rows:
            n = row["n"]
            self.assertEqual(row["total_shallow_pairs"], math.comb(n - 2, 2))
            self.assertEqual(row["stable_pair_count"],
                             max(n - 5, 0) ** 2 // 4)
            self.assertEqual(row["overflow_pair_count"],
                             math.comb(n - 2, 2) - row["stable_pair_count"])
            self.assertEqual(dict(row["stable_layers"]),
                             {k: (0 if k < 5 else (k - 5) // 2 + 1)
                              for k in range(1, n - 1) if k >= 5})
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    coordinates = asow.pair_coordinates(n, i, j)
                    age, margin = coordinates["age"], coordinates["overflow_margin"]
                    self.assertEqual(age, n - j - 1)
                    self.assertEqual(margin, i + 1 - age)
                    self.assertEqual(coordinates["overflow"], 0 <= age <= i)
                    self.assertEqual(coordinates["stable"], age >= i + 1)
                    self.assertEqual(coordinates["overflow_window_length"], i + 1)

    def test_05_fixed_cell_rigidity_representatives(self) -> None:
        certificate = self.rebuilt["rigidity_certificate"]
        self.assertTrue(certificate["stable_reading_forces_every_fixed_cell_reading"])
        self.assertTrue(certificate["uniform_pair_only_rule_must_equal_i_plus_j"])
        self.assertFalse(certificate["n_dependent_or_nonlocal_rules_excluded_by_rigidity_alone"])
        self.assertFalse(certificate["actual_target_statistic_identified"])
        self.assertEqual(len(certificate["representatives"]), 4)
        for row in certificate["representatives"]:
            i, j = row["i"], row["j"]
            self.assertEqual(row["first_stable_order"], i + j + 2)
            self.assertEqual(row["overflow_window_length"], i + 1)
            self.assertEqual([word["stable"] for word in row["words"]],
                             [False, False, True])
            for word in row["words"]:
                self.assertEqual(research.path_cells(word["path_word"]),
                                 asow.pair_cells(i, j))
        pair23 = certificate["representatives"][0]
        self.assertEqual((pair23["i"], pair23["j"]), (2, 3))
        self.assertEqual(pair23["first_stable_order"], 7)

    def test_06_deterministic_rebuild_and_frozen_byte_identity(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "rebuilt.json"
            result = run_module("--output", str(output))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(output.read_bytes(), WITNESS.read_bytes())
        self.assertEqual(digest(WITNESS), HASH)

    def test_07_main_build_isolated_from_saved_targets(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")), \
             mock.patch.object(asow, "saved_target_audit", side_effect=AssertionError("target audit")):
            after = json.dumps(asow.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        self.assertFalse(self.rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("finite_saved_target_audit", self.rebuilt)

    def test_08_tamper_replay_and_overwrite_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["direct_shallow_pair_paths"] += 1
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(asow.VerificationError):
                asow.verify_witness(bad)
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
            self.assertTrue(output["uniform_fixed_cell_reading_rigidity_proved"])
            for key in ("project_module_imported", "target_file_read", "solver_used",
                        "writes_files", "actual_target_assignment_identified",
                        "original_problem_solved"):
                self.assertFalse(output[key], key)

    def test_10_invalid_inputs_ast_and_no_solver_backdoor(self) -> None:
        calls = (lambda: asow.validate_order(2), lambda: asow.validate_pair(2, 2),
                 lambda: asow.shallow_pair_word(2, 3, -1),
                 lambda: asow.pair_coordinates(4, 2, 4),
                 lambda: asow.pair_census(101),
                 lambda: asow.pair_census(13, direct=True),
                 lambda: asow.suffix_certificate(8))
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

    def test_11_saved_target_residual_capacity_is_only_aggregate(self) -> None:
        audit = asow.saved_target_audit()
        rows = audit["orders"]
        self.assertEqual([row["n"] for row in rows], list(range(3, 10)))
        self.assertEqual([row["overflow_pair_count"] for row in rows],
                         [0, 1, 3, 6, 9, 13, 17])
        self.assertEqual([row["residual_layers"] for row in rows], [
            [], [[3, 1]], [[4, 2], [5, 1]], [[5, 3], [6, 2], [7, 1]],
            [[6, 1], [7, 4], [8, 3], [9, 1]],
            [[7, 2], [8, 1], [9, 5], [10, 3], [11, 2]],
            [[8, 3], [10, 1], [11, 6], [12, 4], [13, 2], [14, 1]]])
        for row in rows:
            self.assertTrue(row["residual_capacity_nonnegative"])
            self.assertTrue(row["residual_total_equals_overflow_total"])
            self.assertFalse(row["individual_overflow_assignment_identified"])
        self.assertTrue(audit["target_file_read"])
        self.assertFalse(audit["used_in_main_construction"])
        self.assertFalse(audit["general_shallow_only_repair_excluded"])
        self.assertFalse(audit["arbitrary_order_actual_target_theorem"])

    def test_12_fixed_coordinate_and_margin_only_finite_falsifications(self) -> None:
        audit = asow.saved_target_audit()
        uniform = audit["uniform_fixed_coordinate_certificate"]
        self.assertEqual(uniform["stable_order_for_pair_23"], 7)
        self.assertEqual(uniform["stable_reading_at_order_7"], 5)
        self.assertEqual(uniform["forced_order_4_exponent"], 0)
        self.assertEqual(uniform["baseline_and_saved_U4_coefficients_at_0"], [0, 0])
        self.assertTrue(uniform["uniform_fixed_cell_or_pair_coordinate_repair_class_falsified"])
        margin = audit["margin_only_certificate"]
        self.assertEqual(margin["order_4_forced_g3"], 2)
        self.assertEqual(margin["order_7_margin_3_pairs"], [[2, 6], [3, 5]])
        self.assertEqual(sorted(margin["order_7_forced_layers"]), [6, 6])
        self.assertEqual(margin["order_7_residual_capacity_at_layer_6"], 1)
        self.assertEqual(margin["minimum_falsification_orders"], [4, 7])
        self.assertTrue(margin["margin_only_repair_class_falsified"])
        self.assertFalse(margin["general_pair_and_order_dependent_repair_falsified"])

    def test_13_age_only_finite_falsification(self) -> None:
        certificate = asow.saved_target_audit()["age_only_certificate"]
        self.assertEqual(certificate["forcing_orders"], [4, 5, 6])
        self.assertEqual(certificate["forced_g0_g1_g2"], [2, 1, 0])
        self.assertEqual(certificate["order_5_remainder_after_age_0"], [[4, 1]])
        self.assertEqual(certificate["order_6_remainder_after_ages_0_1"], [[5, 1]])
        self.assertEqual(certificate["order_7_predicted_layers"],
                         [[6, 3], [7, 3], [8, 2], [9, 1]])
        self.assertEqual(certificate["order_7_residual_layers"],
                         [[6, 1], [7, 4], [8, 3], [9, 1]])
        self.assertEqual(certificate["order_7_layer_6_predicted_and_capacity"], [3, 1])
        self.assertEqual(certificate["minimum_falsification_order"], 7)
        self.assertTrue(certificate["age_only_repair_class_falsified"])
        self.assertFalse(certificate["general_pair_and_order_dependent_repair_falsified"])

    def test_14_theorem_log_registration_and_navigation(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四浅层越区窗口.md").read_text(encoding="utf-8")
        for phrase in ("引理127.1", "定理127.2", "定理127.3", "定理127.4",
                       "定理127.5", "有限证伪127.6", "有限证伪127.7",
                       "NNENENEN", "185633", HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第121轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in (HASH, "证据分级", "保存目标", "有限证伪", "任意阶"):
            self.assertIn(phrase, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 128", registry)
        self.assertIn("id: T144", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("121", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for path, expected in ((OLD120, OLD120_HASH), (OLD119, OLD119_HASH),
                               (OLD113, OLD113_HASH)):
            self.assertEqual(digest(path), expected)


if __name__ == "__main__":
    unittest.main()
