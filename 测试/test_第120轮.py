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
from typeb.rowmotion import area_four_full_assignment_backlog as afab
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四深层秩解码.json"
VERIFIER = ROOT / "测试" / "只读面积四深层秩解码验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_deep_rank_geometry.py"
HASH = "d8ba2fdfa3d6ea6843e64fec1d8bd9dc7c3238bc01ba4632cde7b24b355e5996"
OLD119 = ROOT / "见证" / "行运动" / "面积四局部行几何.json"
OLD119_HASH = "c2e00289e9c6385c97cb02766b9d2bbe873406c067d55ed37bf405afb119900c"
OLD113 = ROOT / "见证" / "行运动" / "面积四全覆盖分配积压.json"
OLD113_HASH = "c28fa4e6947c38fae897b057885720c02d2c6c9f5ee1cadcac42a6d5ca34fdc7"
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
    command += ["-m", "typeb.rowmotion.area_four_deep_rank_geometry", *args]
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


class Round120Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = adrg.build_analysis()

    def test_01_frozen_hash_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 1442898)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("oldest_first_rank_and_layer_closed_form_proved",
                    "deep_area_lattice_unique_base_decode_proved",
                    "full_coverage_and_eligibility_proved",
                    "complete_conditional_stable_three_fan_path_realization_proved",
                    "fixed_base_deep_lift_rank_invariance_proved"):
            self.assertTrue(metadata[key], key)
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "actual_target_assignment_identified",
                    "actual_individual_target_exponents_proved",
                    "actual_stable_three_fan_rule_proved",
                    "complete_nonrecursive_distribution_identified",
                    "complete_area_four_statistic_constructed", "C002_proved",
                    "Z_n_equals_one_proved", "natural_area_partner_constructed",
                    "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for path, expected in ((OLD119, OLD119_HASH), (OLD113, OLD113_HASH),
                               (OLD111, OLD111_HASH)):
            self.assertEqual(digest(path), expected)

    def test_02_global_rank_queue_and_triangular_inverse(self) -> None:
        certificate = self.rebuilt["rank_certificate"]
        self.assertEqual(certificate["eligible_bases_replayed"], 34280)
        self.assertEqual(certificate["assigned_positions_replayed"], 1770)
        oldest = afab.oldest_first_assignment(60)
        selected = [(base, k) for k, layer in enumerate(oldest, 1) for base in layer]
        self.assertEqual([adrg.base_rank(base) for base, _ in selected],
                         list(range(1, 1771)))
        for base, k in selected:
            rho = adrg.base_rank(base)
            self.assertEqual(adrg.layer_from_rank(rho), k)
            self.assertGreaterEqual(k, afab.minimum_layer(base))
            self.assertLess(math.comb(k - 1, 2), rho)
            self.assertLessEqual(rho, math.comb(k, 2))
        global_order = [base for m in range(1, 61) for base in afab.newborn_bases(m)]
        self.assertEqual(len(global_order), 34280)
        for rho, base in enumerate(global_order, 1):
            self.assertEqual(adrg.base_rank(base), rho)
            self.assertGreaterEqual(adrg.layer_from_rank(rho), afab.minimum_layer(base))
        self.assertEqual([(row["rank"], row["layer"])
                          for row in certificate["worked_examples"]],
                         [(1, 2), (2, 3), (3, 3), (5, 4), (9, 5), (16, 7),
                          (4, 4), (6, 4), (7, 5), (8, 5)])

    def test_03_all_605_actual_nonrecursive_paths_decode_uniquely(self) -> None:
        orders = self.rebuilt["direct_path_orders"]
        self.assertEqual([row["n"] for row in orders], list(range(3, 13)))
        self.assertEqual(sum(row["nonrecursive_path_count"] for row in orders), 605)
        checked = 0
        for order in orders:
            n = order["n"]
            records = order["records"]
            self.assertEqual(len(records), order["nonrecursive_path_count"])
            self.assertEqual(len({tuple(row["target"]) for row in records}), len(records))
            self.assertEqual(len({row["path_word"] for row in records}), len(records))
            for row in records:
                word = row["path_word"]
                gsp.validate_word(n, word)
                self.assertEqual(research.area(word), 4)
                self.assertEqual(gsp.root_filter_partition(n, word), tuple(row["target"]))
                self.assertEqual([list(cell) for cell in sorted(research.path_cells(word))],
                                 row["area_cells"])
                decoded = adrg.decode_word(word)
                for key, value in decoded.items():
                    self.assertEqual(row[key], value, (n, word, key))
                self.assertEqual(adrg.validate_descriptor(n, decoded)[0],
                                 tuple(row["target"]))
                checked += 1
        self.assertEqual(checked, 605)

    def test_04_complete_conditional_stable_fan_formula_orders(self) -> None:
        orders = self.rebuilt["stable_formula_orders"]
        self.assertEqual(len(orders), 98)
        deep_positions = 0
        for order in orders:
            n = order["n"]
            self.assertTrue(order["complete_conditional_stable_three_fan_realized"])
            self.assertFalse(order["actual_target_assignment_proved"])
            deep_positions += order["deep_base_orbit_positions"]
            self.assertEqual(order["deep_base_orbit_positions"], math.comb(n - 2, 2))
            for layer in order["stable_layers"]:
                k = layer["k"]
                self.assertEqual(layer["diagonal_count"], 1)
                self.assertEqual(layer["oldest_first_deep_count"], k - 1)
                self.assertEqual(layer["stable_shallow_pair_count"], asf.pair_fan_value(k))
                self.assertEqual(layer["decoded_conditional_coefficient"], asf.fan_value(k))
                self.assertEqual(layer["conditional_exponent"],
                                 n * n - 2 * n - 2 * (k - 1))
                self.assertEqual(layer["deep_rank_interval"],
                                 [math.comb(k - 1, 2) + 1, math.comb(k, 2)])
        self.assertEqual(deep_positions, 156849)
        self.assertEqual(sum(row["stable_decoded_path_count"]
                             for row in self.rebuilt["direct_path_orders"]), 254)

    def test_05_deep_J_and_P_area_lattice_coordinates(self) -> None:
        checked = 0
        for b in range(2, 41):
            n = b + 1
            base = afab.j1(b)
            cells = adrg.alg.area_cells_from_losses(
                n, adrg.descriptor_losses(n, {"kind": "j1", "height_h": 1,
                                               "birth_order": b}))
            decoded = adrg.decode_area_cells(n, cells)
            self.assertEqual(adrg.base_from_descriptor(decoded), base)
            self.assertEqual(decoded["height_h"], 1)
            self.assertEqual(decoded["rank"], b - 1 + math.comb(b - 2, 3))
            checked += 1
        for b in range(3, 31):
            n = b + 2
            for i in range(2, b):
                for j in range(i + 1, b + 1):
                    base = afab.pair(b, i, j)
                    cells = adrg.alg.area_cells_from_losses(
                        n, adrg.descriptor_losses(n, {"kind": "pair", "height_h": 2,
                                                       "birth_order": b,
                                                       "pair_i": i, "pair_j": j}))
                    decoded = adrg.decode_area_cells(n, cells)
                    self.assertEqual(adrg.base_from_descriptor(decoded), base)
                    self.assertEqual((decoded["pair_i"], decoded["pair_j"]), (i, j))
                    self.assertEqual(decoded["rank"], adrg.base_rank(base))
                    checked += 1
        self.assertEqual(checked, 4099)

    def test_06_fixed_base_deep_lift_preserves_rank_not_cells(self) -> None:
        rows = self.rebuilt["fixed_base_lift_orders"]
        self.assertEqual(sum(row["fixed_base_lifts_checked"] for row in rows), 385)
        for row in rows:
            self.assertEqual(row["height_h_increment"], 1)
            self.assertTrue(row["base_coordinates_preserved"])
            self.assertTrue(row["rank_and_layer_preserved"])
            self.assertEqual(row["candidate_exponent_increment"], 2 * row["n"] - 1)
            self.assertFalse(row["area_cells_themselves_preserved"])
            self.assertFalse(row["actual_target_exponent_lift_proved"])
        first = adrg.deep_lift_certificate(3)
        self.assertEqual(first["fixed_base_lifts_checked"], 1)

    def test_07_target_free_order_four_naive_extension(self) -> None:
        order4 = self.rebuilt["direct_path_orders"][1]
        self.assertEqual(order4["n"], 4)
        self.assertEqual(order4["candidate_distribution"],
                         [[8, 1], [6, 2], [4, 1], [0, 1]])
        matches = [row for row in order4["records"] if row["candidate_exponent"] == 0]
        self.assertEqual(len(matches), 1)
        row = matches[0]
        self.assertEqual(row["kind"], "shallow_pair")
        self.assertEqual((row["pair_i"], row["pair_j"], row["layer"]), (2, 3, 5))
        self.assertEqual(row["target"], [6, 4, 2])
        self.assertEqual(row["path_word"], "NNENENEN")
        self.assertFalse(row["in_stable_range"])

    def test_08_deterministic_rebuild_and_frozen_byte_identity(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "rebuilt.json"
            result = run_module("--output", str(output))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(output.read_bytes(), WITNESS.read_bytes())
        self.assertEqual(digest(WITNESS), HASH)

    def test_09_main_build_isolated_from_saved_targets(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")), \
             mock.patch.object(adrg, "saved_target_audit", side_effect=AssertionError("target audit")):
            after = json.dumps(adrg.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        self.assertFalse(self.rebuilt["metadata"]["target_file_read"])
        self.assertNotIn("finite_saved_target_audit", self.rebuilt)

    def test_10_tamper_replay_and_overwrite_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["direct_nonrecursive_paths"] += 1
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(adrg.VerificationError):
                adrg.verify_witness(bad)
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
            self.assertTrue(output["conditional_complete_stable_three_fan_realized"])
            for key in ("project_module_imported", "target_file_read", "solver_used",
                        "writes_files", "actual_target_assignment_identified",
                        "original_problem_solved"):
                self.assertFalse(output[key], key)

    def test_12_invalid_inputs_ast_and_no_solver_backdoor(self) -> None:
        calls = (lambda: adrg.validate_order(2), lambda: adrg.layer_from_rank(0),
                 lambda: adrg.pair_offset(3, 2, 2),
                 lambda: adrg.decode_area_cells(3, frozenset()),
                 lambda: adrg.direct_order_certificate(13),
                 lambda: adrg.deep_lift_certificate(13))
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

    def test_13_saved_target_audit_is_explicit_finite_falsification(self) -> None:
        audit = adrg.saved_target_audit()
        rows = audit["orders"]
        self.assertEqual([row["n"] for row in rows], list(range(3, 10)))
        self.assertEqual([row["distributions_equal"] for row in rows],
                         [True] + [False] * 6)
        self.assertEqual([row["extra_path_count"] for row in rows], [0, 1, 2, 3, 3, 3, 6])
        self.assertEqual([row["missing_path_count"] for row in rows], [0, 1, 2, 3, 3, 3, 6])
        counterexample = audit["first_counterexample"]
        self.assertEqual(audit["first_mismatch_order"], 4)
        self.assertEqual(counterexample["path_word"], "NNENENEN")
        self.assertEqual(counterexample["component"], "shallow_pair_outside_stable_range")
        self.assertEqual(counterexample["candidate_exponent"], 0)
        self.assertEqual(counterexample["saved_U4_coefficient_at_exponent_0"], 0)
        self.assertTrue(counterexample["falsifies_out_of_range_shallow_pair_sum_extrapolation"])
        self.assertFalse(counterexample["falsifies_oldest_first_deep_assignment"])
        self.assertFalse(counterexample["confirms_oldest_first_deep_assignment"])
        self.assertTrue(audit["target_file_read"])
        self.assertFalse(audit["used_in_main_construction"])
        self.assertFalse(audit["arbitrary_order_theorem"])

    def test_14_theorem_log_registration_and_navigation(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四深层秩解码.md").read_text(encoding="utf-8")
        for phrase in ("定理126.1", "定理126.2", "定理126.3", "定理126.4",
                       "NNENENEN", "1442898", HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第120轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in (HASH, "证据分级", "保存目标", "有限反例", "任意阶"):
            self.assertIn(phrase, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 128", registry)
        self.assertIn("id: T143", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("120", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for path, expected in ((OLD119, OLD119_HASH), (OLD113, OLD113_HASH),
                               (OLD111, OLD111_HASH)):
            self.assertEqual(digest(path), expected)


if __name__ == "__main__":
    unittest.main()
