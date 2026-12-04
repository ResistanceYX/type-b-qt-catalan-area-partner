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
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区寄存器可分性.json"
VERIFIER = ROOT / "测试" / "只读面积四越区寄存器可分性验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_register_separability.py"
HASH = "edb0730f8b1ebb4b65286397ad039e58301a30888455a1db336dc108ce7ed8fb"
OLD121 = ROOT / "见证" / "行运动" / "面积四浅层越区窗口.json"
OLD121_HASH = "e099f00838c61e5346c3832a25b6a4e0991d833771fc82b04ead20c79d9712a7"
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
    command += ["-m", "typeb.rowmotion.area_four_overflow_register_separability", *args]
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


class Round122Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = aors.build_analysis()
        cls.audit = aors.saved_target_audit()

    def test_01_frozen_hash_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 165254)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("closed_overflow_register_paths_replayed",
                    "gauge_normalization_proved", "rectangle_identities_proved"):
            self.assertTrue(metadata[key], key)
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "finite_saved_target_falsifications_in_main_witness",
                    "additive_separable_rule_constructed", "nonseparable_rules_excluded",
                    "actual_target_assignment_identified",
                    "actual_individual_target_exponents_proved",
                    "natural_area_partner_constructed", "C002_proved",
                    "Z_n_equals_one_proved", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for path, expected in ((OLD121, OLD121_HASH), (OLD120, OLD120_HASH),
                               (OLD119, OLD119_HASH), (OLD113, OLD113_HASH)):
            self.assertEqual(digest(path), expected)

    def test_02_formula_census_counts_and_all_register_coordinates(self) -> None:
        rows = self.rebuilt["formula_orders"]
        self.assertEqual([row["n"] for row in rows], list(range(4, 101)))
        self.assertEqual(sum(row["overflow_pair_count"] for row in rows), 84281)
        for row in rows:
            n = row["n"]
            expected_count = math.comb(n - 2, 2) - max(n - 5, 0) ** 2 // 4
            self.assertEqual(row["overflow_pair_count"], expected_count)
            self.assertTrue(row["overflow_count_matches_round121_closed_form"])
            self.assertFalse(row["saved_target_read"])
            ages = Counter()
            values = {register: Counter() for register in aors.REGISTERS}
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    coordinates = asow.pair_coordinates(n, i, j)
                    if not coordinates["overflow"]:
                        continue
                    record = aors.overflow_coordinates(n, i, j)
                    age = n - j - 1
                    self.assertEqual(record["age"], age)
                    self.assertTrue(0 <= age <= i)
                    self.assertEqual(record["overflow_margin"], i + 1 - age)
                    self.assertEqual(record["naive_layer"], i + j)
                    self.assertEqual((record["register_i"], record["register_j"],
                                      record["register_gap"]), (i, j, j - i))
                    ages[age] += 1
                    for register in aors.REGISTERS:
                        values[register][aors.register_value(register, i, j)] += 1
            self.assertEqual(row["ages"], [[key, ages[key]] for key in sorted(ages)])
            for register in aors.REGISTERS:
                self.assertEqual(row["register_values"][register],
                                 [[key, values[register][key]]
                                  for key in sorted(values[register])])

    def test_03_all_131_direct_paths_and_partition_inverses(self) -> None:
        orders = self.rebuilt["direct_orders"]
        self.assertEqual([row["n"] for row in orders], list(range(4, 13)))
        checked = 0
        for order in orders:
            n = order["n"]
            self.assertTrue(order["direct_actual_paths_checked"])
            self.assertTrue(order["path_partition_inverse_checked"])
            self.assertTrue(order["deep_rank_decoder_checked"])
            for row in order["records"]:
                i, j, age = row["pair_i"], row["pair_j"], row["age"]
                word = aors.asow.shallow_pair_word(i, j, age)
                self.assertEqual(word, row["path_word"])
                gsp.validate_word(n, word)
                self.assertEqual(len(word), 2 * n)
                self.assertEqual(research.area(word), 4)
                self.assertEqual(research.path_cells(word), asow.pair_cells(i, j))
                partition = asf.cross_pair_target(n, i, j)
                self.assertEqual(list(partition), row["root_filter_partition"])
                self.assertEqual(gsp.path_from_partition(n, partition), word)
                self.assertEqual(gsp.root_filter_partition(n, word), partition)
                decoded = adrg.decode_word(word)
                self.assertEqual(decoded["kind"], "shallow_pair")
                self.assertEqual((decoded["pair_i"], decoded["pair_j"]), (i, j))
                self.assertFalse(decoded["in_stable_range"])
                self.assertEqual(row["area_cells"],
                                 [list(cell) for cell in sorted(asow.pair_cells(i, j))])
                checked += 1
        self.assertEqual(checked, 131)

    def test_04_rectangle_counts_examples_and_gauge_freedom(self) -> None:
        rectangles = self.rebuilt["rectangle_certificates"]
        self.assertEqual({key: value["rectangle_count_in_direct_records"]
                          for key, value in rectangles.items()},
                         {"i": 57823, "j": 37145, "gap": 61795})
        direct_keys = {(row["n"], row["pair_i"], row["pair_j"])
                       for order in self.rebuilt["direct_orders"]
                       for row in order["records"]}
        for register, certificate in rectangles.items():
            self.assertEqual(certificate["register"], register)
            self.assertTrue(certificate["rectangle_identity_proved_by_expansion"])
            self.assertTrue(certificate["identity_assigns_no_target_layer"])
            self.assertFalse(certificate["saved_target_read"])
            self.assertEqual(len(certificate["examples"]), 3)
            for example in certificate["examples"]:
                x, y = example["register_values_xy"]
                a, b = example["ages_ab"]
                self.assertLess(x, y)
                self.assertLess(a, b)
                keys = example["records_xa_xb_ya_yb"]
                self.assertEqual(len(keys), 4)
                self.assertTrue(all(tuple(key) in direct_keys for key in keys))
                self.assertEqual(example["symbolic_identity"],
                                 "H(x,a)+H(y,b)=H(x,b)+H(y,a)")
        f, g = {2: 2}, {0: 0}
        shifted_f, shifted_g = {2: 9}, {0: -7}
        self.assertEqual(aors.separable_layer(4, 2, 3, "i", f, g),
                         aors.separable_layer(4, 2, 3, "i", shifted_f, shifted_g))

    def test_05_normalized_values_and_explicit_layer_evaluation(self) -> None:
        expected = {
            ("i", "age_one_to_four"): ({2: 2, 3: 2}, {0: 0, 1: -1}),
            ("i", "age_one_to_five"): ({2: 2, 3: 3}, {0: 0, 1: -2}),
            ("j", ""): ({3: 2, 4: 2, 5: 2}, {0: 0, 1: -1, 2: -2}),
            ("gap", ""): ({1: 2, 2: 2, 3: 2}, {0: 0, 1: -1, 2: -2}),
        }
        for (register, branch), values in expected.items():
            self.assertEqual(aors.normalized_values(register, branch), values)
        f, g = expected[("j", "")]
        self.assertEqual(aors.separable_layer(7, 2, 4, "j", f, g), 6)
        self.assertEqual(aors.separable_layer(7, 2, 5, "j", f, g), 6)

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
             mock.patch.object(aors, "saved_target_audit", side_effect=AssertionError("new audit")):
            after = json.dumps(aors.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        self.assertFalse(self.rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("finite_saved_target_audit", self.rebuilt)

    def test_08_tamper_replay_and_overwrite_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["direct_overflow_paths"] += 1
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(aors.VerificationError):
                aors.verify_witness(bad)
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
            self.assertEqual(output["direct_overflow_paths"], 131)
            self.assertEqual(output["exhaustive_actual_path_crosscheck"],
                             {"path_orders": [4, 7], "actual_overflow_paths_checked": 19})
            for key in ("project_module_imported", "target_file_read", "solver_used",
                        "writes_files", "nonseparable_rules_excluded",
                        "actual_target_assignment_identified", "original_problem_solved"):
                self.assertFalse(output[key], key)

    def test_10_invalid_inputs_ast_and_no_solver_backdoor(self) -> None:
        calls = (
            lambda: aors.validate_order(3),
            lambda: aors.validate_pair(2, 2),
            lambda: aors.validate_register("age"),
            lambda: aors.register_value("i", 2, 2),
            lambda: aors.overflow_coordinates(7, 2, 3),
            lambda: aors.separable_layer(4, 2, 3, "i", {}, {0: 0}),
            lambda: aors.separable_layer(4, 2, 3, "i", {2: 2.0}, {0: 0}),
            lambda: aors.normalized_values("i"),
            lambda: aors.normalized_values("j", "unexpected"),
            lambda: aors.rectangle_certificate("bad", []),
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

    def test_11_saved_target_residual_and_four_isolated_certificates(self) -> None:
        self.assertEqual(self.audit["certificate_orders"], [4, 7])
        self.assertEqual(self.audit["residual_layers"], {
            "4": [[3, 1]], "5": [[4, 2], [5, 1]],
            "6": [[5, 3], [6, 2], [7, 1]],
            "7": [[6, 1], [7, 4], [8, 3], [9, 1]],
        })
        self.assertEqual(len(self.audit["certificates"]), 4)
        self.assertTrue(self.audit["all_three_additive_register_age_classes_falsified"])
        self.assertEqual(self.audit["common_order_7_layer_6_capacity"], 1)
        for certificate in self.audit["certificates"]:
            self.assertTrue(certificate["class_falsified_by_this_finite_certificate"])
            self.assertEqual(certificate["order_7_forced_layers"], [6, 6])
            self.assertEqual(certificate["order_7_residual_capacity_at_layer_6"], 1)
            self.assertFalse(certificate["solver_used"])
            self.assertFalse(certificate["nonseparable_rules_excluded"])
            self.assertFalse(certificate["arbitrary_order_actual_target_theorem"])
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

    def test_12_i_register_two_branches_and_order_7_collisions(self) -> None:
        first, second = self.audit["certificates"][:2]
        self.assertEqual((first["branch"], second["branch"]),
                         ("age_one_to_four", "age_one_to_five"))
        self.assertEqual(first["normalized_f"], [[2, 2], [3, 2]])
        self.assertEqual(first["normalized_g"], [[0, 0], [1, -1]])
        self.assertEqual(second["normalized_f"], [[2, 2], [3, 3]])
        self.assertEqual(second["normalized_g"], [[0, 0], [1, -2]])
        self.assertEqual([[(row["pair_i"], row["pair_j"])
                           for row in first["order_7_collision"]],
                          [(row["pair_i"], row["pair_j"])
                           for row in second["order_7_collision"]]],
                         [[(2, 5), (2, 6)], [(3, 6), (2, 6)]])
        residual = {
            4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
            7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
        }
        for branch in ("age_one_to_four", "age_one_to_five"):
            f, g = aors.normalized_values("i", branch)
            for n in (4, 5):
                rows = aors.assignment_rows(n, "i", f, g)
                self.assertEqual(aors.layer_distribution(rows), residual[n])

    def test_13_j_and_gap_unique_low_order_forcing(self) -> None:
        certificates = self.audit["certificates"][2:]
        self.assertEqual([row["register"] for row in certificates], ["j", "gap"])
        self.assertEqual(certificates[0]["normalized_f"], [[3, 2], [4, 2], [5, 2]])
        self.assertEqual(certificates[1]["normalized_f"], [[1, 2], [2, 2], [3, 2]])
        residual = {
            4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
            6: Counter({5: 3, 6: 2, 7: 1}),
        }
        for certificate in certificates:
            register = certificate["register"]
            self.assertEqual(certificate["low_order_exact_matches"], [4, 5, 6])
            self.assertEqual(certificate["normalized_g"], [[0, 0], [1, -1], [2, -2]])
            self.assertEqual([(row["pair_i"], row["pair_j"])
                              for row in certificate["order_7_collision"]],
                             [(2, 4), (2, 5)])
            f, g = aors.normalized_values(register)
            for n in (4, 5, 6):
                rows = aors.assignment_rows(n, register, f, g)
                self.assertEqual(aors.layer_distribution(rows), residual[n])

    def test_14_theorem_log_registration_and_navigation(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区寄存器可分性.md").read_text(encoding="utf-8")
        for phrase in ("定理128.2", "有限证伪128.3", "有限证伪128.4",
                       "有限证伪128.5", "84281", "57823", "37145", "61795",
                       "165254", HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第122轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in (HASH, "证据分级", "保存目标", "有限证伪", "任意阶",
                       "scratch MILP", "131710", "TypeError"):
            self.assertIn(phrase, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 128", registry)
        self.assertIn("id: T145", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("122", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for path, expected in ((OLD121, OLD121_HASH), (OLD120, OLD120_HASH),
                               (OLD119, OLD119_HASH), (OLD113, OLD113_HASH)):
            self.assertEqual(digest(path), expected)


if __name__ == "__main__":
    unittest.main()
