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
from typeb.rowmotion import area_four_overflow_triangular_integrability as aoti
from typeb.rowmotion import area_four_overflow_uniform_transport as a129
from typeb.rowmotion import area_four_overflow_fiber_uniform_transport as aof
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区纤维均匀轨道输运.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区纤维均匀轨道输运有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区纤维均匀轨道输运验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_fiber_uniform_transport.py"
HASH = "fbfadda9f9ed37ef142d66c19f30b0e3208d0f8688b3571e51b17bdb3402b238"
AUDIT_HASH = "945f2e5396f20a13ae36c7f5b54a059aa9f441cfb4e33c17cb49cf8c1b56545d"
OLD_WITNESSES = {
    "面积四越区均匀轨道输运.json": "40fc3b763d9de7c93c52f7c2a2c4c0469fdb8f332072038362b8bc9c8e36b971",
    "面积四越区均匀轨道输运有限审计.json": "1d11d84d59e1f798d4dc8a85ce0b6e40d69bdbfbb071935e7ca8ec7d307f1900",
    "面积四越区常单位缺陷.json": "1ef1e2ef88b27c541b69ff1d627ae7103e5c29f787683ec06bf68379e5035c47",
    "面积四越区常单位缺陷有限审计.json": "ebdc1ca71e31114f0181a3b24cb886291e7120f44f8e3b9c8ba099772efc7b1e",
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
    6: Counter({5: 3, 6: 2, 7: 1}),
    7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_overflow_fiber_uniform_transport", *args]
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


def independent_alpha(age: int) -> int:
    return age * age - 2 * age - 1


def independent_beta(age: int) -> int:
    return (age + 1) % 4 - 2


def independent_gamma(age: int) -> int:
    return (2 * age) % 5 - 2


def independent_omega(age: int) -> int:
    return 3 * age - 4


def independent_H(i: int, j: int, age: int) -> int:
    r = max(2, age)
    x, z = i - r, j - r - 1
    return (independent_omega(age) + independent_alpha(age) * x +
            independent_beta(age) * z + independent_gamma(age) * x * z)


def independent_parameters(age: int) -> tuple[int, int, int, int]:
    r = max(2, age)
    return (2 * r + 1 - independent_omega(age), 1 - independent_alpha(age),
            1 - independent_beta(age), independent_gamma(age))


class Round130Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main_text = WITNESS.read_text(encoding="utf-8")
        cls.audit_text = AUDIT.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.main_text)
        cls.audit_raw = json.loads(cls.audit_text)
        cls.rebuilt = aof.build_analysis()
        cls.rebuilt_audit = aof.build_saved_target_audit()

    def test_01_frozen_dual_hashes_metadata_and_fourteen_old_witnesses(self) -> None:
        self.assertEqual(len(self.main_text.encode()), 7421)
        self.assertEqual(len(self.audit_text.encode()), 5253)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        self.assertEqual(self.raw, self.rebuilt)
        self.assertEqual(self.audit_raw, self.rebuilt_audit)
        metadata = self.raw["metadata"]
        self.assertEqual(metadata["round"], 130)
        for key in ("fiber_uniform_transport_class_completely_parametrized",
                    "bilinear_parameters_are_unique_at_each_age",
                    "nonzero_mixed_defects_are_allowed", "gamma_zero_recovers_round129",
                    "age_order_arithmetic_cohort_formula_proved",
                    "order_dependent_common_difference_proved"):
            self.assertTrue(metadata[key], key)
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "finite_saved_target_audit_in_main_witness",
                    "arbitrary_order_saved_target_completion_constructed",
                    "general_nonuniform_rules_excluded", "actual_target_assignment_identified",
                    "natural_area_partner_constructed", "C002_proved",
                    "Z_n_equals_one_proved", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        audit_meta = self.audit_raw["metadata"]
        for key in ("target_file_read", "finite_completion_constructed_through_order_6",
                    "nonzero_gamma_completion_constructed_through_order_6",
                    "fiber_uniform_transport_class_falsified_through_order_7"):
            self.assertTrue(audit_meta[key], key)
        self.assertEqual(audit_meta["minimum_saved_target_failure_order"], 7)
        for key in ("used_in_main_construction", "solver_used",
                    "general_nonuniform_rules_excluded", "general_nonseparable_rules_excluded",
                    "arbitrary_order_completion_constructed", "original_problem_solved"):
            self.assertFalse(audit_meta[key], key)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_cohort_domain_counts_and_131_direct_path_identities(self) -> None:
        cohorts = self.rebuilt["cohort_certificate"]
        self.assertEqual(cohorts["formula_cohort_rows"], 897)
        self.assertEqual(cohorts["formula_overflow_positions"], 18271)
        self.assertEqual(cohorts["direct_overflow_paths"], 131)
        for n, count in zip(range(4, 61), cohorts["formula_path_counts_by_order"]):
            self.assertEqual(count, math.comb(n - 2, 2) - max(n - 5, 0) ** 2 // 4, n)
            ages = [a for a in range(n) if aof.cohort_length(n, a)]
            self.assertEqual(sum(aof.cohort_length(n, a) for a in ages), count, n)
            for age in ages:
                coordinates = aof.cohort_coordinates(n, age)
                self.assertEqual(len(coordinates), aof.cohort_length(n, age))
                self.assertTrue(all(i >= max(2, age) and j > i and j + age + 1 == n
                                    for i, j in coordinates))
        checked = 0
        for n, count in zip(range(4, 13), cohorts["direct_path_counts_by_order"]):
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
                decoded = adrg.decode_word(word)
                self.assertEqual((decoded["pair_i"], decoded["pair_j"]), (i, j))
                checked += 1
        self.assertEqual(checked, 131)

    def test_03_independent_bilinear_form_recovery_and_rectangles(self) -> None:
        points = units = rectangles = 0
        for age in range(7):
            r = max(2, age)
            recovered = aof.recover_H_parameters(
                age, independent_H(r, r + 1, age), independent_H(r, r + 2, age),
                independent_H(r + 1, r + 2, age), independent_H(r + 1, r + 3, age))
            self.assertEqual(recovered, (independent_alpha(age), independent_beta(age),
                                         independent_gamma(age), independent_omega(age)))
            local = {}
            for i in range(r, r + 5):
                for j in range(i + 1, r + 9):
                    local[i, j] = j + age + 1
                    x, z = i - r, j - r - 1
                    normal = aoti.canonical_decomposition(independent_H, i, j, age)
                    self.assertEqual(normal["A"], independent_alpha(age) * x +
                                     independent_gamma(age) * x * x)
                    self.assertEqual(normal["B"], independent_omega(age) +
                                     independent_beta(age) * z)
                    self.assertEqual(normal["M"], independent_gamma(age) * x * (z - x))
                    self.assertEqual(normal["H"], independent_H(i, j, age))
                    points += 1
            for i, j in local:
                corners = ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))
                if all(corner in local for corner in corners):
                    self.assertEqual(aoti.unit_defect(independent_H, i, j, age),
                                     independent_gamma(age))
                    units += 1
            xs = sorted({i for i, _ in local})
            ys = sorted({j for _, j in local})
            for ix, i in enumerate(xs):
                for other_i in xs[ix + 1:]:
                    for jx, j in enumerate(ys):
                        for other_j in ys[jx + 1:]:
                            corners = ((i, j), (other_i, j), (i, other_j),
                                       (other_i, other_j))
                            if all(corner in local for corner in corners):
                                self.assertEqual(aoti.rectangle_defect(
                                    independent_H, i, j, other_i, other_j, age),
                                    independent_gamma(age) * (other_i - i) * (other_j - j))
                                rectangles += 1
        self.assertEqual((points, units, rectangles), (210, 126, 735))

    def test_04_classification_witness_and_held_coordinate_nonuniformity(self) -> None:
        certificate = self.rebuilt["classification_certificate"]
        self.assertEqual(certificate["positions_checked"], 240)
        self.assertEqual(certificate["unit_squares_checked"], 144)
        self.assertEqual(certificate["rectangles_checked"], 840)
        self.assertEqual(certificate["nonzero_rectangles_checked"], 525)
        self.assertEqual(len(certificate["examples"]), 4)
        self.assertTrue(certificate["parameters_are_unique_at_each_age"])
        self.assertTrue(certificate["gamma_zero_is_exactly_round129_uniform_transport"])
        example = certificate["explicit_nonuniform_increment_example"]
        self.assertEqual([row["numeric_candidate_layer_shift"] for row in example], [1, 0])
        self.assertEqual([row["x"] for row in example], [0, 1])
        self.assertTrue(all(row["z"] == 1 and row["gamma"] == 1 for row in example))
        self.assertFalse(certificate["saved_target_read"])

    def test_05_independent_cohorts_and_order_dependent_difference(self) -> None:
        checked = 0
        for n in range(4, 31):
            for age in range(n):
                length = aof.cohort_length(n, age)
                if not length:
                    continue
                parameters = independent_parameters(age)
                layers = aof.cohort_layers(n, age, parameters)
                coordinates = aof.cohort_coordinates(n, age)
                self.assertEqual(len(layers), length)
                for x, ((i, j), layer) in enumerate(zip(coordinates, layers)):
                    z = j - max(2, age) - 1
                    expected = i + j - independent_H(i, j, age)
                    self.assertEqual(layer, expected, (n, age, x))
                    self.assertEqual(layer, aof.layer_from_xz(age, x, z, parameters))
                    self.assertEqual(aof.bilinear_layer(
                        n, i, j, independent_alpha, independent_beta,
                        independent_gamma, independent_omega), expected)
                    if x:
                        self.assertEqual(layer - layers[x - 1],
                                         parameters[1] - parameters[3] * (length - 1))
                    checked += 1
        self.assertEqual(checked, 2276)
        self.assertEqual([aof.birth_order(a) for a in range(6)], [4, 5, 6, 8, 10, 12])
        parameters = (3, -1, 1, -1)
        self.assertEqual(aof.cohort_layers(5, 0, parameters), [4, 4])
        self.assertEqual(aof.cohort_layers(6, 0, parameters), [5, 6, 7])
        self.assertEqual(aof.cohort_layers(7, 0, parameters), [6, 8, 10, 12])

    def test_06_gamma_zero_is_round129_and_first_three_cohorts_recover(self) -> None:
        for age in range(8):
            K, u, v, gamma = independent_parameters(age)
            for n in range(4, 22):
                if not aof.cohort_length(n, age):
                    continue
                if gamma == 0:
                    self.assertEqual(aof.cohort_layers(n, age, (K, u, v, 0)),
                                     a129.cohort_layers(n, age, (K, v, u)))
                p = (K, u, v, gamma)
                b = aof.birth_order(age)
                if b + 2 > 21:
                    continue
                at1, at2 = aof.cohort_layers(b + 1, age, p), aof.cohort_layers(b + 2, age, p)
                recovered_v = at1[0] - K
                d1, d2 = at1[1] - at1[0], at2[1] - at2[0]
                self.assertEqual((d1 - d2, 2 * d1 - d2, recovered_v), (gamma, u, v))

    def test_07_general_fiber_orbits_and_actual_endpoints(self) -> None:
        checked = 0
        for age in range(5):
            r = max(2, age)
            for i, j in ((r + 1, r + 4), (r + 2, r + 6)):
                n = j + age + 1
                start_layer = i + j - independent_H(i, j, age)
                for motion in ("i", "j", "gap"):
                    record = aof.translation_evaluation(
                        motion, n, i, j, independent_alpha, independent_beta,
                        independent_gamma, independent_omega)
                    end_n, end_i, end_j = record["end_n_i_j"]
                    end_layer = end_i + end_j - independent_H(end_i, end_j, age)
                    K, u, v, gamma = independent_parameters(age)
                    x, z = i - r, j - r - 1
                    expected = {"i": v - gamma * x, "j": u - gamma * z,
                                "gap": u + v - gamma * (x + z + 1)}[motion]
                    self.assertEqual(record["start_layer"], start_layer)
                    self.assertEqual(record["end_layer"], end_layer)
                    self.assertEqual(record["numeric_candidate_layer_shift"], expected)
                    self.assertEqual(record["gap_increment_minus_i_minus_j"], -gamma)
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
        self.assertEqual(translations["numeric_candidate_layer_shifts"], [2, 5, 8])
        self.assertEqual(translations["observed_shift_min_max_count"],
                         {"i": [-51, 56, 108], "j": [-53, 57, 109],
                          "gap": [-105, 114, 218]})

    def test_08_nonuniform_completion_and_ten_integer_path_recalculations(self) -> None:
        parameters = aof.explicit_low_order_completion()
        self.assertEqual(parameters, {0: (3, -1, 1, -1), 1: (5, 0, 0, 0),
                                      2: (6, 0, 0, 0)})
        rows = self.audit_raw["low_order_assignments"]
        self.assertEqual(len(rows), 10)
        self.assertEqual(len({row["path_word"] for row in rows}), 10)
        by_order = {n: [] for n in range(4, 7)}
        for row in rows:
            n, i, j, age = row["n"], row["pair_i"], row["pair_j"], row["age"]
            actual = aoti.actual_record(n, i, j)
            self.assertEqual(actual["path_word"], row["path_word"])
            gsp.validate_word(n, row["path_word"])
            self.assertEqual(research.area(row["path_word"]), 4)
            r = max(2, age)
            x, z = i - r, j - r - 1
            layer = aof.layer_from_xz(age, x, z, parameters[age])
            K, u, v, gamma = parameters[age]
            H = 2 * r + 1 - K + (1 - u) * x + (1 - v) * z + gamma * x * z
            self.assertEqual(row["H_value"], H)
            self.assertEqual(row["forced_layer"], layer)
            self.assertEqual(layer, i + j - H)
            by_order[n].append(layer)
        for n in range(4, 7):
            self.assertEqual(Counter(by_order[n]), RESIDUAL[n], n)
        self.assertNotEqual(parameters[0][3], 0)
        self.assertEqual(self.audit_raw["metadata"]["minimum_saved_target_failure_order"], 7)

    def test_09_five_branch_exhaustion_and_order_seven_parity(self) -> None:
        audit = self.audit_raw
        exhaustion = audit["age_zero_candidate_exhaustion"]
        candidates = exhaustion["candidates_through_order6"]
        self.assertEqual(len(candidates), 5)
        self.assertEqual([row["K_u_v_gamma"] for row in candidates], [
            [3, 0, 1, 0], [3, -1, 1, -1], [3, 2, 1, 1],
            [3, 1, 1, 0], [3, -1, 2, 0]])
        self.assertEqual([row["fits_at_order7"] for row in candidates],
                         [False, False, False, True, True])
        self.assertEqual([row["order7_layers"] for row in candidates], [
            [6, 6, 6, 6], [6, 8, 10, 12], [6, 5, 4, 3],
            [6, 7, 8, 9], [9, 8, 7, 6]])
        for row in candidates:
            self.assertTrue(row["fits_through_order6"])
            for n in range(4, 8):
                self.assertEqual(aof.cohort_layers(n, 0, tuple(row["K_u_v_gamma"])),
                                 row[f"order{n}_layers"])
        parity = audit["order7_parity_obstruction"]
        self.assertEqual(parity["forced_age1_birth_layer_K1"], 4)
        self.assertEqual(parity["remaining_after_either_surviving_age0_branch"],
                         [[7, 3], [8, 2]])
        branches = parity["exhaustive_first_and_middle_layer_branches"]
        self.assertEqual(len(branches), 3)
        self.assertFalse(branches[0]["possible_by_parity"])
        self.assertEqual([row.get("order7_age1_layers") for row in branches[1:]],
                         [[8, 7, 6], [8, 8, 8]])
        self.assertFalse(parity["legal_age1_order7_cohort_exists"])
        self.assertFalse(audit["metadata"]["general_nonuniform_rules_excluded"])

    def test_10_main_build_isolated_from_saved_target_and_audit(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")), \
             mock.patch.object(aof, "build_saved_target_audit",
                               side_effect=AssertionError("audit called")), \
             mock.patch.object(Path, "read_text", side_effect=AssertionError("file read")), \
             mock.patch.object(Path, "open", side_effect=AssertionError("file open")):
            after = json.dumps(aof.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        self.assertFalse(self.rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("residual_layers", self.raw)
        self.assertNotIn("low_order_assignments", self.raw)
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        builder = next(node for node in tree.body if isinstance(node, ast.FunctionDef)
                       and node.name == "build_analysis")
        calls = {node.func.id for node in ast.walk(builder)
                 if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)}
        self.assertNotIn("build_saved_target_audit", calls)
        self.assertEqual(self.rebuilt_audit, self.audit_raw)

    def test_11_deterministic_dual_rebuild_and_frozen_byte_identity(self) -> None:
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
        self.assertEqual(output["formula_cohort_rows"], 897)
        verified_audit = run_module("--verify-audit", str(AUDIT))
        self.assertEqual(verified_audit.returncode, 0, verified_audit.stderr)
        self.assertEqual(json.loads(verified_audit.stdout)["minimum_failure_order"], 7)
        self.assertEqual(aof.verify_witness(), self.raw["summary"])
        self.assertEqual(aof.verify_audit_witness()["paths_per_completion"], 10)

    def test_12_tamper_replay_hash_mismatch_and_dual_overwrite_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad_main = Path(folder) / "bad-main.json"
            changed = json.loads(self.main_text)
            changed["summary"]["formula_overflow_positions"] += 1
            bad_main.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(aof.VerificationError):
                aof.verify_witness(bad_main)
            self.assertNotEqual(run_replay(bad_main, AUDIT, with_hash=False).returncode, 0)
            bad_audit = Path(folder) / "bad-audit.json"
            changed_audit = json.loads(self.audit_text)
            changed_audit["minimum_failure_order"] = 8
            bad_audit.write_text(json.dumps(changed_audit, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(aof.VerificationError):
                aof.verify_audit_witness(bad_audit)
            byte_bad = Path(folder) / "byte-bad.json"
            byte_bad.write_text(self.main_text + " ", encoding="utf-8")
            self.assertNotEqual(run_replay(byte_bad, AUDIT).returncode, 0)
        for args in (("--output", str(WITNESS)), ("--audit-output", str(AUDIT))):
            refused = run_module(*args)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)

    def test_13_optimized_refusal_and_independent_dual_replay_both_modes(self) -> None:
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
            for key, expected in (("formula_cohort_rows", 897),
                                  ("formula_overflow_positions", 18271),
                                  ("classification_positions_checked", 240),
                                  ("classification_rectangles_checked", 840),
                                  ("classification_nonzero_rectangles_checked", 525),
                                  ("formula_total_translations", 51255),
                                  ("direct_total_actual_translations", 267),
                                  ("minimum_failure_order", 7),
                                  ("finite_completions_through_order6", 1),
                                  ("finite_audit_paths_per_completion", 10),
                                  ("age_zero_candidates_through_order6", 5)):
                self.assertEqual(output[key], expected, key)
            self.assertEqual(output["numeric_candidate_layer_shifts"], [2, 5, 8])
            self.assertEqual(output["exhaustive_actual_path_crosscheck"],
                             {"path_orders": [4, 7], "actual_overflow_paths_checked": 19,
                              "all_actual_paths_enumerated_not_only_formula_words": True})
            for key in ("project_module_imported", "target_file_read",
                        "saved_target_provenance_independently_recomputed", "solver_used",
                        "writes_files", "arbitrary_order_saved_target_completion_constructed",
                        "general_nonuniform_rules_excluded", "actual_target_assignment_identified",
                        "natural_area_partner_constructed", "original_problem_solved"):
                self.assertFalse(output[key], key)

    def test_14_invalid_inputs_ast_json_types_and_no_solver_backdoor(self) -> None:
        calls = (
            lambda: aof.anchor(-1), lambda: aof.cohort_length(3, 0),
            lambda: aof.cohort_length(4, -1), lambda: aof.cohort_layers(4, 0, (3, 1)),
            lambda: aof.layer_from_xz(0, -1, 0, (3, 1, 1, 0)),
            lambda: aof.layer_from_xz(0, 2, 1, (3, 1, 1, 0)),
            lambda: aof.bilinear_H(2, 2, 0),
            lambda: aof.translation_coordinates("bad", 7, 3, 6),
            lambda: aof.translation_coordinates("j", 4, 2, 3),
            lambda: aof.audit_assignment_rows(4, {}),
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
            for forbidden in ("import scipy", "import pulp", "milp(", "ortools"):
                self.assertNotIn(forbidden, source)
        for path in (WITNESS, AUDIT):
            def check(value):
                if isinstance(value, dict):
                    for item in value.values():
                        check(item)
                elif isinstance(value, list):
                    for item in value:
                        check(item)
                else:
                    self.assertNotIsInstance(value, float)
            check(json.loads(path.read_text(encoding="utf-8")))

    def test_15_documentation_registry_navigation_and_frozen_hashes(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区纤维均匀轨道输运.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第130轮-2026-12-04.md").read_text(encoding="utf-8")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "成果.md").read_text(encoding="utf-8")
        index = (ROOT / "文档" / "定理" / "README.md").read_text(encoding="utf-8")
        roadmap = (ROOT / "文档" / "路线图.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "文档" / "复现.md").read_text(encoding="utf-8")
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        for text in (theorem, log, readme, outcomes, index, roadmap, reproduction, registry):
            self.assertIn("130", text)
        for phrase in ("定理136.1", "定理136.2", "定理136.3", "有限证伪136.4",
                       "原问题仍未解决", "不排除一般非均匀", HASH, AUDIT_HASH):
            self.assertIn(phrase, theorem)
        self.assertIn("当前正式成果到第130轮", readme)
        self.assertIn("第 57—136 节分别记录第 51—130 轮", outcomes)
        self.assertIn("through_round: 130", registry)
        self.assertIn("id: T153", registry)
        self.assertIn("第130轮聚焦验收记录", reproduction)
        self.assertIn("只读面积四越区纤维均匀轨道输运验证.py",
                      (ROOT / "测试" / "README.md").read_text())
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
