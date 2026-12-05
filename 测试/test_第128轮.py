#!/usr/bin/env python3
from __future__ import annotations

import ast
import hashlib
import itertools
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
from typeb.rowmotion import area_four_overflow_constant_unit_defect as aocud
from typeb.rowmotion import area_four_overflow_joint_registers as aojr
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_triangular_integrability as aoti
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区常单位缺陷.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区常单位缺陷有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区常单位缺陷验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_constant_unit_defect.py"
HASH = "1ef1e2ef88b27c541b69ff1d627ae7103e5c29f787683ec06bf68379e5035c47"
AUDIT_HASH = "ebdc1ca71e31114f0181a3b24cb886291e7120f44f8e3b9c8ba099772efc7b1e"
OLD_WITNESSES = {
    "面积四越区三角域积分.json": "938a94d71cc61a7c4b7d38adcc6717b5332e98b3ea9b7de25cfa1fdb9ab0b6e0",
    "面积四越区联合寄存器.json": "19e7bc0d0e2bde8582fd5af4fb93ffdd7895f93b8621901850ee1515fc7783c4",
    "面积四越区任意年龄函数.json": "344dfd81457f05f40eed978cdc26025248bef5b056c6d39be07183db0d1277d0",
    "面积四越区年龄曲率.json": "a65bff26648b2e53f2a7e5679883397fce628ef23e0c95bac99889b7c73276c5",
    "面积四越区年龄斜率.json": "70090a3776904c8f9a8891872e22c86393eff897fee647dec783b3e2a44b3530",
    "面积四越区寄存器可分性.json": "edb0730f8b1ebb4b65286397ad039e58301a30888455a1db336dc108ce7ed8fb",
    "面积四浅层越区窗口.json": "e099f00838c61e5346c3832a25b6a4e0991d833771fc82b04ead20c79d9712a7",
    "面积四深层秩解码.json": "d8ba2fdfa3d6ea6843e64fec1d8bd9dc7c3238bc01ba4632cde7b24b355e5996",
    "面积四局部行几何.json": "c2e00289e9c6385c97cb02766b9d2bbe873406c067d55ed37bf405afb119900c",
    "面积四全覆盖分配积压.json": "c28fa4e6947c38fae897b057885720c02d2c6c9f5ee1cadcac42a6d5ca34fdc7",
}
RESIDUAL = {
    4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
    6: Counter({5: 3, 6: 2, 7: 1}), 7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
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
    command += ["-m", "typeb.rowmotion.area_four_overflow_constant_unit_defect", *args]
    return subprocess.run(command, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def run_replay(path: Path = WITNESS, audit: Path = AUDIT, *, optimized: bool = False,
               with_hash: bool = True) -> subprocess.CompletedProcess:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += [str(VERIFIER), "--witness", str(path), "--audit-witness", str(audit)]
    if with_hash:
        command += ["--sha256", HASH, "--audit-sha256", AUDIT_HASH]
    return subprocess.run(command, cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def independent_A(i: int, age: int) -> int:
    return i ** 3 - 2 * age * i - 4 * i


def independent_B(j: int, age: int) -> int:
    return j * j + 3 * age * j - 2 * j


def independent_c(age: int) -> int:
    return (age + 1) % 3 - 1


def independent_H(i: int, j: int, age: int) -> int:
    r = max(2, age)
    return (independent_A(i, age) + independent_B(j, age) +
            independent_c(age) * (i - r) * (j - i - 1))


def manual_rectangle(H, i: int, j: int, other_i: int, other_j: int, age: int) -> int:
    return (H(i, j, age) - H(other_i, j, age)
            - H(i, other_j, age) + H(other_i, other_j, age))


class Round128Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main_text = WITNESS.read_text(encoding="utf-8")
        cls.audit_text = AUDIT.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.main_text)
        cls.audit_raw = json.loads(cls.audit_text)
        cls.rebuilt = aocud.build_analysis()
        cls.rebuilt_audit = aocud.build_saved_target_audit()

    def test_01_frozen_dual_hashes_metadata_and_ten_old_witnesses(self) -> None:
        self.assertEqual(len(self.main_text.encode()), 6513)
        self.assertEqual(len(self.audit_text.encode()), 10288)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        self.assertEqual(self.raw, self.rebuilt)
        self.assertEqual(self.audit_raw, self.rebuilt_audit)
        metadata = self.raw["metadata"]
        self.assertEqual(metadata["round"], 128)
        for key in ("constant_unit_defect_class_completely_parametrized",
                    "canonical_normal_form_and_gauge_described",
                    "general_rectangle_defect_formula_proved",
                    "age_wise_nonseparability_criterion_proved",
                    "three_general_orbit_increment_formulas_proved"):
            self.assertTrue(metadata[key], key)
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "finite_saved_target_completion_in_main_witness",
                    "arbitrary_order_saved_target_completion_constructed",
                    "actual_target_assignment_identified", "natural_area_partner_constructed",
                    "C002_proved", "Z_n_equals_one_proved", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        audit_meta = self.audit_raw["metadata"]
        self.assertTrue(audit_meta["target_file_read"])
        self.assertTrue(audit_meta["finite_nonseparable_completion_constructed_through_order_9"])
        self.assertTrue(audit_meta["round126_separable_completion_also_exists"])
        for key in ("used_in_main_construction", "solver_used",
                    "saved_target_requires_nonzero_unit_defect",
                    "c_zero_is_forced_by_the_saved_target",
                    "individual_layer_assignment_is_unique",
                    "arbitrary_order_completion_constructed", "original_problem_solved"):
            self.assertFalse(audit_meta[key], key)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_domain_counts_and_131_direct_path_identities(self) -> None:
        domain = self.rebuilt["domain_certificate"]
        self.assertEqual(domain["formula_overflow_positions"], 18271)
        self.assertEqual(domain["direct_overflow_paths"], 131)
        for n, count in zip(range(4, 61), domain["formula_path_counts_by_order"]):
            expected = math.comb(n - 2, 2) - max(n - 5, 0) ** 2 // 4
            self.assertEqual(count, expected, n)
            if n <= 30:
                observed = [(r["pair_i"], r["pair_j"], r["age"])
                            for r in aors.overflow_records(n)]
                expected_rows = [(i, j, n - j - 1) for i in range(2, n - 1)
                                 for j in range(i + 1, n)
                                 if i >= max(2, n - j - 1)]
                self.assertEqual(observed, expected_rows, n)
        checked = 0
        for n, count in zip(range(4, 13), domain["direct_path_counts_by_order"]):
            rows = aors.overflow_records(n, direct=True)
            self.assertEqual(len(rows), count)
            for row in rows:
                i, j, age = row["pair_i"], row["pair_j"], row["age"]
                word = row["path_word"]
                self.assertEqual(word, asow.shallow_pair_word(i, j, age))
                gsp.validate_word(n, word)
                self.assertEqual(research.area(word), 4)
                self.assertEqual(research.path_cells(word), asow.pair_cells(i, j))
                partition = asf.cross_pair_target(n, i, j)
                self.assertEqual(gsp.path_from_partition(n, partition), word)
                self.assertEqual(gsp.root_filter_partition(n, word), partition)
                self.assertEqual(adrg.decode_word(word)["pair_i"], i)
                checked += 1
        self.assertEqual(checked, 131)

    def test_03_independent_constant_defect_classification_and_rectangles(self) -> None:
        points = units = rectangles = 0
        for age in range(7):
            r = max(2, age)
            local = {}
            for i in range(r, r + 5):
                for j in range(i + 1, r + 9):
                    local[i, j] = independent_H(i, j, age)
                    normal = aoti.canonical_decomposition(independent_H, i, j, age)
                    self.assertEqual(normal["A"], independent_A(i, age) - independent_A(r, age))
                    self.assertEqual(normal["B"], independent_B(j, age) + independent_A(r, age))
                    self.assertEqual(normal["M"], independent_c(age) * (i - r) * (j - i - 1))
                    self.assertEqual(normal["A"] + normal["B"] + normal["M"],
                                     independent_H(i, j, age))
                    points += 1
            for i, j in local:
                corners = ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))
                if all(corner in local for corner in corners):
                    self.assertEqual(manual_rectangle(independent_H, i, j, i + 1, j + 1, age),
                                     independent_c(age))
                    units += 1
            xs = sorted({i for i, _ in local})
            ys = sorted({j for _, j in local})
            for i, other_i in itertools.combinations(xs, 2):
                for j, other_j in itertools.combinations(ys, 2):
                    corners = ((i, j), (other_i, j), (i, other_j), (other_i, other_j))
                    if all(corner in local for corner in corners):
                        defect = manual_rectangle(independent_H, i, j, other_i, other_j, age)
                        self.assertEqual(defect, independent_c(age) *
                                         (other_i - i) * (other_j - j))
                        rectangles += 1
        self.assertEqual((points, units, rectangles), (210, 126, 735))
        self.assertEqual(independent_c(0), 0)
        self.assertNotEqual(independent_c(1), 0)


    def test_04_classification_witness_normalization_and_gauge(self) -> None:
        certificate = self.rebuilt["classification_certificate"]
        for key, expected in (("positions_checked", 240),
                              ("gauge_invariances_checked", 240),
                              ("unit_squares_checked", 144),
                              ("nonzero_unit_squares_in_demo", 90),
                              ("rectangles_checked", 840),
                              ("nonzero_rectangles_in_demo", 525)):
            self.assertEqual(certificate[key], expected, key)
        self.assertEqual(certificate["demo_zero_defect_ages"], [1, 4, 7])
        self.assertEqual(certificate["demo_nonzero_defect_ages"], [0, 2, 3, 5, 6])
        self.assertEqual(len(certificate["examples"]), 4)
        for age in range(6):
            r = max(2, age)
            g = 3 * age - 2
            for i, j in ((r, r + 1), (r + 1, r + 4), (r + 3, r + 7)):
                before = aocud.demo_rule(i, j, age)
                after = (aocud.demo_A(i, age) + g + aocud.demo_B(j, age) - g +
                         aocud.demo_c(age) * aocud.interaction(i, j, age))
                self.assertEqual(before, after)
                normal = aoti.canonical_decomposition(aocud.demo_rule, i, j, age)
                self.assertEqual(normal["M"], aocud.demo_c(age) *
                                 aocud.interaction(i, j, age))
                self.assertEqual(aocud.candidate_layer(j + age + 1, i, j,
                                                       aocud.demo_A, aocud.demo_B,
                                                       aocud.demo_c), i + j - before)
        self.assertFalse(certificate["saved_target_read"])
        self.assertTrue(certificate["finite_replay_is_not_the_arbitrary_order_proof"])

    def test_05_general_orbits_with_independent_functions_and_actual_paths(self) -> None:
        checked = 0
        for age in range(5):
            r = max(2, age)
            for i, j in ((r + 1, r + 4), (r + 2, r + 6)):
                n = j + age + 1
                start_layer = i + j - independent_H(i, j, age)
                for motion in ("i", "j", "gap"):
                    record = aocud.translation_evaluation(motion, n, i, j,
                                                          independent_A, independent_B,
                                                          independent_c)
                    end_n, end_i, end_j = record["end_n_i_j"]
                    end_layer = end_i + end_j - independent_H(end_i, end_j, age)
                    delta_A = (independent_A(i + 1, age) - independent_A(i, age)
                               if motion in ("j", "gap") else 0)
                    delta_B = (independent_B(j + 1, age) - independent_B(j, age)
                               if motion in ("i", "gap") else 0)
                    if motion == "i":
                        delta_M, naive = i - r, 1
                    elif motion == "j":
                        delta_M, naive = j - 2 * i + r - 2, 1
                    else:
                        delta_M, naive = j - i - 1, 2
                    expected = naive - delta_A - delta_B - independent_c(age) * delta_M
                    self.assertEqual(start_layer, record["start_layer"])
                    self.assertEqual(end_layer, record["end_layer"])
                    self.assertEqual(end_layer - start_layer, expected)
                    self.assertEqual(record["numeric_candidate_layer_shift"], expected)
                    actual = aoti.actual_record(end_n, end_i, end_j)
                    self.assertEqual(actual["age"], age)
                    self.assertEqual(research.area(actual["path_word"]), 4)
                    checked += 1
        self.assertEqual(checked, 30)
        translations = self.rebuilt["translation_certificate"]
        self.assertEqual(translations["formula_translations_checked"],
                         {"i": 17374, "j": 16507, "gap": 17374})
        self.assertEqual(translations["formula_total_translations"], 51255)
        self.assertEqual(translations["direct_actual_translations_checked"],
                         {"i": 98, "j": 71, "gap": 98})
        self.assertEqual(translations["direct_total_actual_translations"], 267)
        self.assertEqual(translations["numeric_candidate_layer_shifts"], [1, -1, 1])
        for row in translations["numeric_records"]:
            self.assertEqual(row["end_layer"] - row["start_layer"],
                             row["numeric_candidate_layer_shift"])

    def test_06_explicit_table_and_49_integer_path_recalculations(self) -> None:
        A, B = aocud.explicit_constant_defect_values()
        self.assertEqual((len(A), len(B)), (17, 17))
        self.assertEqual(max(map(abs, [*A.values(), *B.values()])), 4)
        rows = self.audit_raw["low_order_assignments"]
        self.assertEqual(len(rows), 49)
        self.assertEqual(len({row["path_word"] for row in rows}), 49)
        used_A, used_B = set(), set()
        by_order = {n: [] for n in range(4, 10)}
        for row in rows:
            n, i, j, age = row["n"], row["pair_i"], row["pair_j"], row["age"]
            actual = aoti.actual_record(n, i, j)
            self.assertEqual(actual["path_word"], row["path_word"])
            gsp.validate_word(n, row["path_word"])
            self.assertEqual(research.area(row["path_word"]), 4)
            m = (i - max(2, age)) * (j - i - 1)
            c = int(age == 0)
            H = A[i, age] + B[j, age] + c * m
            self.assertEqual(row["M_0_value"], m)
            self.assertEqual(row["c_age"], c)
            self.assertEqual(row["H_value"], H)
            self.assertEqual(row["forced_layer"], i + j - H)
            self.assertEqual(aocud.table_layer(n, i, j, A, B, aocud.audit_c),
                             i + j - H)
            by_order[n].append(i + j - H)
            used_A.add((i, age))
            used_B.add((j, age))
        self.assertEqual(used_A, set(A))
        self.assertEqual(used_B, set(B))
        for n in range(4, 10):
            self.assertEqual(Counter(by_order[n]), RESIDUAL[n], n)
        self.assertEqual(sum(row["M_0_value"] != 0 for row in rows), 19)
        self.assertEqual(sum(row["M_0_value"] for row in rows), 55)
        self.assertEqual(self.audit_raw["path_counts_by_order"],
                         {"4": 1, "5": 3, "6": 6, "7": 9, "8": 13, "9": 17})

    def test_07_nonzero_rectangle_and_coexisting_separable_completion(self) -> None:
        A, B = aocud.explicit_constant_defect_values()
        H = lambda i, j, age: aocud.audit_rule(i, j, age, A, B)
        corners = ((2, 4), (3, 4), (2, 5), (3, 5))
        values = [H(i, j, 0) for i, j in corners]
        self.assertEqual(values, [2, 2, 2, 3])
        self.assertEqual(values[0] - values[1] - values[2] + values[3], 1)
        self.assertEqual(aoti.rectangle_defect(H, 2, 4, 3, 5, 0), 1)
        self.assertEqual([j + 1 for i, j in corners], [5, 5, 6, 6])
        old_A, old_B = aojr.explicit_joint_values()
        old_H = lambda i, j, age: old_A[i, age] + old_B[j, age]
        self.assertEqual(manual_rectangle(old_H, 2, 4, 3, 5, 0), 0)
        new_rows = self.audit_raw["low_order_assignments"]
        differences = Counter()
        for row in new_rows:
            n, i, j, age = row["n"], row["pair_i"], row["pair_j"], row["age"]
            old_layer = i + j - old_A[i, age] - old_B[j, age]
            if old_layer != row["forced_layer"]:
                differences[n] += 1
            if (n, i, j, age) == (6, 2, 3, 2):
                self.assertEqual((old_layer, row["forced_layer"]), (7, 6))
        self.assertEqual(dict(differences), {6: 5, 7: 5, 8: 10, 9: 13})
        self.assertEqual(sum(differences.values()), 33)
        for n in range(4, 10):
            old_layers = [i + j - old_A[i, age] - old_B[j, age]
                          for i, j, age in [(r["pair_i"], r["pair_j"], r["age"])
                                            for r in aors.overflow_records(n)]]
            self.assertEqual(Counter(old_layers), RESIDUAL[n], n)
        comparison = self.audit_raw["comparison_with_round126_separable_completion"]
        self.assertEqual(comparison["different_individual_layers_total"], 33)
        self.assertEqual(comparison["first_divergent_order"], 6)
        self.assertFalse(self.audit_raw["metadata"]["saved_target_requires_nonzero_unit_defect"])

    def test_08_main_build_isolated_from_saved_target_and_audit(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")), \
             mock.patch.object(aocud, "build_saved_target_audit",
                               side_effect=AssertionError("audit called")), \
             mock.patch.object(Path, "read_text", side_effect=AssertionError("file read")), \
             mock.patch.object(Path, "open", side_effect=AssertionError("file open")):
            after = json.dumps(aocud.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        self.assertFalse(self.rebuilt["metadata"]["target_file_read"])
        self.assertTrue(self.rebuilt["generation"]["main_build_has_no_saved_target_audit"])
        self.assertNotIn("low_order_assignments", self.raw)
        self.assertNotIn("residual_layers", self.raw)
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        builder = next(node for node in tree.body if isinstance(node, ast.FunctionDef)
                       and node.name == "build_analysis")
        calls = {node.func.id for node in ast.walk(builder)
                 if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)}
        self.assertNotIn("build_saved_target_audit", calls)
        self.assertEqual(self.rebuilt_audit, self.audit_raw)
        self.assertFalse(self.rebuilt_audit["metadata"]["used_in_main_construction"])


    def test_09_deterministic_dual_rebuild_and_frozen_byte_identity(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            for kind in ("main", "audit"):
                outputs = [Path(folder) / f"{kind}-{index}.json" for index in (1, 2)]
                for output in outputs:
                    args = (("--output", str(output)) if kind == "main" else
                            ("--audit-output", str(output)))
                    result = run_module(*args)
                    self.assertEqual(result.returncode, 0, result.stderr)
                formal = WITNESS if kind == "main" else AUDIT
                self.assertEqual(outputs[0].read_bytes(), outputs[1].read_bytes())
                self.assertEqual(outputs[0].read_bytes(), formal.read_bytes())
        verified = run_module("--verify", str(WITNESS))
        self.assertEqual(verified.returncode, 0, verified.stderr)
        output = json.loads(verified.stdout)
        self.assertEqual(output["formula_overflow_positions"], 18271)
        self.assertEqual(output["classification_rectangles_checked"], 840)
        verified_audit = run_module("--verify-audit", str(AUDIT))
        self.assertEqual(verified_audit.returncode, 0, verified_audit.stderr)
        audit_output = json.loads(verified_audit.stdout)
        self.assertEqual(audit_output["total_actual_paths"], 49)
        self.assertEqual(audit_output["rectangle_defect"], 1)
        self.assertEqual(aocud.verify_witness(), self.raw["summary"])
        self.assertEqual(aocud.verify_audit_witness()["different_individual_layers_total"], 33)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)

    def test_10_tamper_replay_hash_mismatch_and_dual_overwrite_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad_main = Path(folder) / "bad-main.json"
            changed = json.loads(self.main_text)
            changed["summary"]["formula_overflow_positions"] += 1
            bad_main.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(aocud.VerificationError):
                aocud.verify_witness(bad_main)
            replay = run_replay(bad_main, AUDIT, with_hash=False)
            self.assertNotEqual(replay.returncode, 0)
            self.assertIn("replay failed", replay.stderr)
            bad_audit = Path(folder) / "bad-audit.json"
            changed_audit = json.loads(self.audit_text)
            changed_audit["total_actual_paths"] = 50
            bad_audit.write_text(json.dumps(changed_audit, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(aocud.VerificationError):
                aocud.verify_audit_witness(bad_audit)
            audit_replay = run_replay(WITNESS, bad_audit, with_hash=False)
            self.assertNotEqual(audit_replay.returncode, 0)
            byte_bad = Path(folder) / "byte-bad.json"
            byte_bad.write_text(self.main_text + " ", encoding="utf-8")
            mismatch = run_replay(byte_bad, AUDIT)
            self.assertNotEqual(mismatch.returncode, 0)
            byte_replay = run_replay(byte_bad, AUDIT, with_hash=False)
            self.assertNotEqual(byte_replay.returncode, 0)
        for args, phrase in ((("--output", str(WITNESS)), "refusing to overwrite"),
                             (("--audit-output", str(AUDIT)), "refusing to overwrite")):
            refused = run_module(*args)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn(phrase, refused.stderr)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)

    def test_11_optimized_refusal_and_independent_dual_replay_both_modes(self) -> None:
        for args in (("--verify", str(WITNESS)), ("--verify-audit", str(AUDIT))):
            optimized = run_module(*args, optimized=True)
            self.assertNotEqual(optimized.returncode, 0)
            self.assertIn("optimized mode is refused", optimized.stderr)
        for mode in (False, True):
            result = run_replay(optimized=mode)
            self.assertEqual(result.returncode, 0, result.stderr)
            output = json.loads(result.stdout)
            self.assertEqual(output["sha256"], HASH)
            self.assertEqual(output["audit_sha256"], AUDIT_HASH)
            for key in ("field_identical", "byte_identical", "audit_field_identical",
                        "audit_byte_identical"):
                self.assertTrue(output[key], key)
            for key, expected in (("formula_overflow_positions", 18271),
                                  ("classification_positions_checked", 240),
                                  ("classification_unit_squares_checked", 144),
                                  ("classification_rectangles_checked", 840),
                                  ("nonzero_classification_rectangles", 525),
                                  ("formula_total_translations", 51255),
                                  ("direct_total_actual_translations", 267),
                                  ("finite_audit_paths", 49),
                                  ("finite_audit_rectangle_defect", 1),
                                  ("different_individual_layers_total", 33)):
                self.assertEqual(output[key], expected, key)
            self.assertEqual(output["numeric_candidate_layer_shifts"], [1, -1, 1])
            self.assertEqual(output["exhaustive_actual_path_crosscheck"],
                             {"path_orders": [4, 9], "actual_overflow_paths_checked": 49,
                              "all_actual_paths_enumerated_not_only_formula_words": True})
            for key in ("project_module_imported", "target_file_read",
                        "saved_target_provenance_independently_recomputed", "solver_used",
                        "writes_files", "arbitrary_order_saved_target_completion_constructed",
                        "actual_target_assignment_identified", "natural_area_partner_constructed",
                        "original_problem_solved"):
                self.assertFalse(output[key], key)

    def test_12_invalid_inputs_ast_json_types_and_no_solver_backdoor(self) -> None:
        calls = (
            lambda: aocud.anchor(-1),
            lambda: aocud.interaction(2, 2, 0),
            lambda: aocud.candidate_layer(4, 2, 4, aocud.demo_A, aocud.demo_B, aocud.demo_c),
            lambda: aocud.translation_coordinates("bad", 7, 3, 6),
            lambda: aocud.translation_coordinates("j", 4, 2, 3),
            lambda: aocud.table_layer(4, 2, 3, {}, {}, aocud.audit_c),
            lambda: aocud.audit_c(-1),
            lambda: aocud.explicit_constant_defect_values() and aocud.audit_rule(3, 3, 3, {}, {}),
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
            source = path.read_text(encoding="utf-8")
            for forbidden in ("milp(", "scipy.optimize", "pulp.", "z3."):
                self.assertNotIn(forbidden, source)
        def inspect_json(value) -> None:
            if isinstance(value, dict):
                for item in value.values():
                    inspect_json(item)
            elif isinstance(value, list):
                for item in value:
                    inspect_json(item)
            else:
                self.assertNotIsInstance(value, float)
        inspect_json(self.raw)
        inspect_json(self.audit_raw)

    def test_13_theorem_log_and_t151_registration(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区常单位缺陷.md").read_text(encoding="utf-8")
        for phrase in ("定理134.1", "定理134.2", "定理134.3", "定理134.4",
                       "常单位缺陷", "18271", "51255", "49", "33", "6513", "10288",
                       HASH, AUDIT_HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第128轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in (HASH, AUDIT_HASH, "证据分级", "保存目标", "任意阶", "有限计算复核",
                       "KeyError: ('C', 3)", "B(3,3)", "不自动开始第129轮"):
            self.assertIn(phrase, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for phrase in ("through_round: 160", "id: T151", HASH, AUDIT_HASH,
                       "original_problem_solved: false"):
            self.assertIn(phrase, registry)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_14_navigation_reproduction_and_quick_entry_counts(self) -> None:
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("128", (ROOT / relative).read_text(encoding="utf-8"), relative)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("当前正式成果到第160轮", readme)
        self.assertIn("面积四越区常单位缺陷.md", readme)
        outcomes = (ROOT / "成果.md").read_text(encoding="utf-8")
        self.assertIn("第 57—166 节分别记录第 51—160 轮", outcomes)
        self.assertIn("33条个体层号分歧", outcomes)
        theorem_index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        self.assertIn("| 134 | [面积四越区常单位缺陷]", theorem_index)
        self.assertIn("第128轮T151", theorem_index)
        route = (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8")
        self.assertIn("不开始第129轮", route)
        reproduction = (ROOT / "文档" / "复现.md").read_text(encoding="utf-8")
        self.assertIn("## 第128轮聚焦验收记录", reproduction)
        self.assertIn(HASH, reproduction)
        self.assertIn(AUDIT_HASH, reproduction)
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区常单位缺陷验证.py", test_readme)
        self.assertIn("test_第128轮.py", test_readme)
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        self.assertEqual(quick.count('run("测试/只读面积四越区常单位缺陷验证.py")'), 1)
        self.assertEqual(quick.count(
            'run("src/typeb/rowmotion/area_four_overflow_constant_unit_defect.py", "--verify")'), 1)
        self.assertEqual(quick.count(
            'run("src/typeb/rowmotion/area_four_overflow_constant_unit_defect.py", "--verify-audit")'), 1)
        self.assertNotIn('"--target-audit"', quick)
        lines = [line.strip() for line in quick.splitlines()]
        read_only = sum(line.startswith('run("测试/只读') for line in lines)
        verifies = sum('"--verify"' in line or '"--verify-audit"' in line for line in lines)
        base = sum('typeb/core/research.py' in line for line in lines)
        self.assertEqual((read_only, verifies, base), (88, 108, 1))

    def test_15_registry_check_and_all_frozen_hashes_remain_fixed(self) -> None:
        checked = subprocess.run([sys.executable, "测试/检查登记.py"], cwd=ROOT, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        registry = json.loads(checked.stdout)
        self.assertEqual(registry["claims_checked"], 229)
        self.assertEqual(registry["witness_hash_records_checked"], 223)
        self.assertEqual(registry["through_round"], 160)
        self.assertFalse(registry["original_problem_solved"])
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
