#!/usr/bin/env python3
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
from unittest import mock

from typeb.core import research
from typeb.rowmotion import area_four_diagonal_identifiability as adi
from typeb.rowmotion import area_four_diagonal_lift as adl
from typeb.rowmotion import area_four_local_row_geometry as alg
from typeb.rowmotion import area_four_recursive_lift as afl
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四局部行几何.json"
VERIFIER = ROOT / "测试" / "只读面积四局部行几何验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_local_row_geometry.py"
HASH = "c2e00289e9c6385c97cb02766b9d2bbe873406c067d55ed37bf405afb119900c"
OLD118 = ROOT / "见证" / "行运动" / "面积四对角修正坍缩.json"
OLD118_HASH = "80c61cd93fc11f255cd993e3c445e1d3456d504c1d48d84ad7ec9a36df70bc08"
OLD117 = ROOT / "见证" / "行运动" / "面积四对角识别障碍.json"
OLD117_HASH = "83fa44c33ef2bf57b53c0f73b98b4f81f17e6e5c3e0363f674bd79ea3b5e6fb3"
OLD116 = ROOT / "见证" / "行运动" / "面积四对角提升强制性.json"
OLD116_HASH = "5f52f50dbd2e1c1bc0d36a778d24ae5254f923cec0809211b902f3e6f7a47770"
OLD111 = ROOT / "见证" / "行运动" / "面积四结构三层扇.json"
OLD111_HASH = "95d67462be41f61fc3bbe81f5d6531b2df215922920113624c01d9ebda2fe1cc"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_local_row_geometry", *args]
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


class Round119Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = alg.build_analysis()

    def test_01_frozen_hash_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 694847)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "complete_nonrecursive_three_fan_realized",
                    "complete_area_four_statistic_constructed",
                    "actual_layer_assignment_identified",
                    "actual_individual_target_exponents_proved",
                    "stable_three_fan_rule_proved", "C002_proved", "Z_n_equals_one_proved",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for key in ("row_loss_area_ideal_formula_proved",
                    "diagonal_deepest_row_and_joint_layer_proved",
                    "fixed_r_lift_readability_proved",
                    "cross_pair_area_ideal_and_joint_layer_proved",
                    "deep_infinite_obstruction_family_proved"):
            self.assertTrue(metadata[key], key)
        for path, expected in ((OLD118, OLD118_HASH), (OLD117, OLD117_HASH),
                               (OLD116, OLD116_HASH), (OLD111, OLD111_HASH)):
            self.assertEqual(digest(path), expected)

    def test_02_row_loss_area_ideal_against_actual_paths(self) -> None:
        checked = 0
        for n in range(3, 10):
            for row in afl.area_four_target_records(n):
                losses = row["row_losses"]
                target = tuple(row["partition"])
                cells = alg.area_cells_from_losses(n, losses)
                word = gsp.path_from_partition(n, target)
                self.assertEqual(alg.target_from_losses(n, losses), target)
                self.assertEqual(research.path_cells(word), cells)
                self.assertEqual(len(cells), 4)
                self.assertEqual(gsp.root_filter_partition(n, word), target)
                checked += 1
        self.assertEqual(checked, 427)

    def test_03_diagonal_arbitrary_order_coordinate_formulas(self) -> None:
        checked = 0
        for n in range(3, 101):
            for r in range(3, n + 1):
                row = alg.diagonal_record(n, r)
                self.assertEqual(row["deepest_row"], r)
                self.assertEqual(row["joint_layer"], r - 2)
                self.assertEqual(row["joint_exponent"], n * n - 2 * n - 2 * (r - 3))
                self.assertEqual(row["deepest_exponent"], row["joint_exponent"])
                self.assertEqual(row["second_row_cell_count"], 2)
                checked += 1
        self.assertEqual(checked, 4851)

    def test_04_fixed_r_lifts_and_alternative_assignment_separation(self) -> None:
        lift_checks = 0
        for n in range(3, 101):
            for r in range(3, n + 1):
                row = alg.diagonal_record(n, r)
                self.assertEqual(row["fixed_r_next_layer"], r - 2)
                self.assertEqual(row["fixed_r_exponent_increment"], 2 * n - 1)
                lift_checks += 1
                for name, assignment in alg.alternative_assignments(n).items():
                    ell = assignment[r - 3]
                    difference = row["joint_exponent"] - adi.layer_exponent(n, ell)
                    self.assertEqual(difference, 2 * (ell - (r - 2)), (n, r, name))
        self.assertEqual(lift_checks, 4851)
        for order in self.rebuilt["orders"]:
            n = order["n"]
            counts = order["alternative_assignment_mismatch_counts"]
            self.assertEqual(counts["canonical"], 0)
            self.assertEqual(counts["reversal"], n - 2 - int(n % 2 == 1))

    def test_05_cross_pair_area_ideals_and_actual_inverse_paths(self) -> None:
        records = [record for order in self.rebuilt["orders"] if "cross_pair_records" in order
                   for record in order["cross_pair_records"]]
        self.assertEqual(len(records), 286)
        for record in records:
            n, i, j = record["n"], record["i"], record["j"]
            target = asf.cross_pair_target(n, i, j)
            word = gsp.path_from_partition(n, target)
            self.assertEqual(record["path_word"], word)
            self.assertEqual(research.path_cells(word), alg.pair_area_cells(n, i, j))
            self.assertEqual(record["deepest_row"], j + 1)
            self.assertEqual(record["second_deepest_row"], i + 1)
            self.assertEqual(record["joint_layer"], i + j)
            self.assertEqual(record["joint_exponent"], asf.pair_exponent(n, i, j))
            self.assertEqual(record["deepest_only_discrepancy"], 2 * (i + 1))

    def test_06_shallow_fan_and_deepest_only_coordinate_loss(self) -> None:
        stable_total = 0
        for order in self.rebuilt["orders"]:
            n = order["n"]
            self.assertTrue(order["joint_reading_realizes_shallow_fan"])
            stable_total += order["stable_cross_pair_count"]
            for layer in order["shallow_layers"]:
                k = layer["k"]
                self.assertEqual(layer["j2_diagonal"], 1)
                self.assertEqual(layer["stable_cross_pairs"], asf.pair_fan_value(k))
                self.assertEqual(layer["joint_reading_coefficient"], 1 + asf.pair_fan_value(k))
                self.assertEqual(layer["exponent"], adi.layer_exponent(n, k))
            for i, j in asf.stable_pairs(n):
                read = alg.coordinates_from_cells(n, frozenset(
                    {(0, 1), (1, 2), (i, i + 1), (j, j + 1)}))
                self.assertEqual(read["deepest_exponent"] - alg.joint_exponent(n, i + j),
                                 2 * (i + 1))
        self.assertEqual(stable_total, 72568)

    def test_07_explicit_infinite_deep_obstruction_family(self) -> None:
        rows = [order["deep_family_record"] for order in self.rebuilt["orders"]
                if order.get("deep_family_record") is not None]
        self.assertEqual(len(rows), 11)
        for n in range(4, 101):
            row = alg.deep_record(n, detailed=n <= 14)
            self.assertEqual(row["joint_layer"], 2 * n - 1)
            self.assertGreater(row["joint_layer"], n - 2)
            self.assertEqual(row["joint_exponent"], n * n - 6 * n + 4)
            self.assertEqual(row["tail_deficit"], 3)
            self.assertEqual(row["loss_class"], "nonrecursive_unit_first_loss")
            self.assertEqual(row["path_word"], "NNEE" + "NE" * (n - 4) + "NNNE")
        first = alg.deep_record(4, detailed=True)
        self.assertEqual(first["target"], [6, 5, 1])
        self.assertEqual(first["path_word"], "NNEENNNE")
        self.assertEqual(first["joint_layer"], 7)

    def test_08_deterministic_rebuild_and_frozen_byte_identity(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "rebuilt.json"
            result = run_module("--output", str(output))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(output.read_bytes(), WITNESS.read_bytes())
            summary = alg.verify_witness(output)
            self.assertEqual(summary["formula_cross_pair_positions"], 156849)
            self.assertEqual(summary["deep_family_records"], 97)
        self.assertEqual(digest(WITNESS), HASH)

    def test_09_main_build_isolated_from_saved_targets(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")), \
             mock.patch.object(alg, "saved_target_audit", side_effect=AssertionError("target audit")):
            after = json.dumps(alg.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        self.assertFalse(self.rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("finite_saved_target_audit", self.rebuilt)

    def test_10_tamper_replay_and_overwrite_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["formula_cross_pair_positions"] += 1
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(alg.VerificationError):
                alg.verify_witness(bad)
            replay = run_replay(bad, with_hash=False)
            self.assertNotEqual(replay.returncode, 0)
            self.assertIn("replay failed", replay.stderr)
        refused = run_module("--output", str(WITNESS))
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("refusing to overwrite", refused.stderr)
        self.assertEqual(digest(WITNESS), HASH)

    def test_11_optimized_refusal_and_independent_replay_both_modes(self) -> None:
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
            self.assertFalse(output["project_module_imported"])
            self.assertFalse(output["target_file_read"])
            self.assertFalse(output["writes_files"])

    def test_12_invalid_inputs_ast_and_no_solver_backdoor(self) -> None:
        calls = (lambda: alg.validate_order(2), lambda: alg.validate_row(3, 2),
                 lambda: alg.validate_pair(4, 2, 4), lambda: alg.deep_target(3),
                 lambda: alg.conditional_exponent(3, 2),
                 lambda: alg.coordinates_from_cells(3, frozenset()),
                 lambda: alg.target_from_losses(3, [0, 0]))
        for call in calls:
            with self.assertRaises(alg.VerificationError):
                call()
        for path in (MODULE, VERIFIER, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)), path)
        replay_source = VERIFIER.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", replay_source)
        self.assertNotIn("import typeb", replay_source)
        self.assertNotIn("load_targets", replay_source)
        self.assertNotIn("polynomials.json", replay_source)
        for path in (MODULE, VERIFIER):
            self.assertNotIn("milp(", path.read_text(encoding="utf-8"))

    def test_13_saved_target_audit_is_explicit_finite_falsification(self) -> None:
        audit = alg.saved_target_audit()
        rows = audit["orders"]
        self.assertEqual([row["n"] for row in rows], list(range(3, 10)))
        self.assertEqual([row["deepest_extra_terms"] for row in rows],
                         [1, 3, 8, 17, 33, 59, 97])
        self.assertEqual([row["joint_extra_terms"] for row in rows],
                         [2, 5, 13, 25, 47, 81, 127])
        self.assertEqual(rows[0]["saved_area_four_distribution"], [[5, 1], [3, 1], [1, 1]])
        self.assertEqual(rows[0]["joint_candidate_distribution"],
                         [[3, 1], [-1, 1], [-5, 1]])
        self.assertTrue(audit["target_file_read"])
        self.assertFalse(audit["used_in_main_construction"])
        self.assertFalse(audit["arbitrary_order_theorem"])

    def test_14_theorem_log_registration_and_navigation(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四局部行几何.md").read_text(encoding="utf-8")
        for phrase in ("定理125.1", "定理125.2", "定理125.3", "定理125.4",
                       "2(i+1)", "2n-1>n-2", "694847", HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第119轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in (HASH, "证据分级", "保存目标", "有限反例", "任意阶"):
            self.assertIn(phrase, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 128", registry)
        self.assertIn("id: T142", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("119", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for path, expected in ((OLD118, OLD118_HASH), (OLD117, OLD117_HASH),
                               (OLD116, OLD116_HASH), (OLD111, OLD111_HASH)):
            self.assertEqual(digest(path), expected)


if __name__ == "__main__":
    unittest.main()
