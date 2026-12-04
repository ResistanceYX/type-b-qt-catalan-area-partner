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
from typeb.rowmotion import area_four_diagonal_correction_collapse as adc
from typeb.rowmotion import area_four_diagonal_identifiability as adi
from typeb.rowmotion import area_four_diagonal_lift as adl
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四对角修正坍缩.json"
VERIFIER = ROOT / "测试" / "只读面积四对角修正坍缩验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_diagonal_correction_collapse.py"
HASH = "80c61cd93fc11f255cd993e3c445e1d3456d504c1d48d84ad7ec9a36df70bc08"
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
    command += ["-m", "typeb.rowmotion.area_four_diagonal_correction_collapse", *args]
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


class Round118Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = adc.build_analysis()

    def test_01_frozen_hash_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 475936)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "part_prefix_globally_rehabilitated", "simple_globally_rehabilitated",
                    "all_natural_statistics_excluded", "actual_layer_assignment_identified",
                    "actual_individual_target_exponents_proved", "C002_proved",
                    "Z_n_equals_one_proved", "natural_area_partner_constructed",
                    "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for key in ("arbitrary_order_even_sum_and_alternating_sum_proved",
                    "arbitrary_order_prefix_minimum_selection_proved",
                    "both_named_candidates_collapse_on_every_diagonal_path",
                    "constant_candidate_size_defect_proved",
                    "restricted_polynomial_mismatch_for_every_layer_bijection_proved"):
            self.assertTrue(metadata[key], key)
        for path, expected in ((OLD117, OLD117_HASH), (OLD116, OLD116_HASH),
                               (OLD111, OLD111_HASH)):
            self.assertEqual(digest(path), expected)

    def test_02_even_sum_and_alternating_sum_closed_forms(self) -> None:
        for n in range(3, 101):
            for r in range(3, n + 1):
                row = adc.calculate_row(n, r)
                epsilon = int(r % 2 == 0)
                self.assertEqual(row["even_sum"], n * (n - 1) // 2 - 1 - epsilon)
                self.assertEqual(row["alpha"], n - 2 + 2 * epsilon)
                self.assertEqual(row["alpha"], row["size"] - 2 * row["even_sum"])
                self.assertEqual(row["target"], asf.j2_target(n, r))

    def test_03_every_even_prefix_minimum_and_common_correction(self) -> None:
        for n in range(3, 101):
            for r in range(3, n + 1):
                row = adc.calculate_row(n, r)
                even_rows = row["prefix_rows"]
                self.assertEqual(even_rows[0]["contribution"], 2 * n - 6)
                self.assertEqual(even_rows[0]["minimum_selects"], "part_minus_two")
                for entry in even_rows[1:]:
                    i = entry["index"]
                    self.assertGreaterEqual(i, 4)
                    self.assertEqual(entry["contribution"], entry["part"])
                    self.assertGreaterEqual(entry["excess_minus_part"],
                                            entry["algebraic_lower_bound_for_gap"])
                    self.assertGreaterEqual(entry["algebraic_lower_bound_for_gap"], 4)
                    self.assertGreaterEqual((i - 2) * (2 * n - i) - 4, 4)
                self.assertEqual(row["prefix_correction"], row["even_sum"] - 2)
                self.assertEqual(row["simple_correction"], row["even_sum"] - 2)

    def test_04_detailed_actual_paths_and_existing_candidate_implementations(self) -> None:
        records = [record for order in self.rebuilt["orders"] if "records" in order
                   for record in order["records"]]
        self.assertEqual(len(records), 171)
        checks = 0
        for record in records:
            n, r = record["n"], record["r"]
            target = tuple(record["target"])
            word = record["path_word"]
            self.assertEqual(word, adl.closed_word(n, r))
            self.assertEqual(research.area(word), 4)
            self.assertEqual(research.path_cells(word), adl.area_cells(n, r))
            self.assertEqual(gsp.root_filter_partition(n, word), target)
            self.assertEqual(gsp.path_from_partition(n, target), word)
            for rule in adc.RULES:
                value = bco.corrected_statistic(n, target, rule)
                self.assertEqual(value, n * n - 8)
                self.assertEqual(record["existing_candidate_implementations"][rule]["statistic"], value)
                checks += 1
            self.assertEqual(record["collapsed_size_defect"], 2)
        self.assertEqual(checks, 342)

    def test_05_polynomial_mismatch_for_all_displayed_assignments_and_orders(self) -> None:
        for order in self.rebuilt["orders"]:
            n = order["n"]
            required = adc.required_polynomial(n)
            collapsed = adc.collapsed_polynomial(n)
            self.assertNotEqual(required, collapsed)
            self.assertEqual(order["required_size_defects_in_layer_order"],
                             list(range(n - 2, 2 * n - 4)))
            for layers in (adi.canonical_assignment(n), adi.reversed_assignment(n),
                           adi.persistent_assignment(n, anchored=False),
                           adi.persistent_assignment(n, anchored=True)):
                self.assertEqual(adi.diagonal_polynomial(n, layers), required)
            if n >= 5:
                self.assertGreater(n * n - 8, max(required))
                self.assertGreater(min(order["required_size_defects_in_layer_order"]), 2)

    def test_06_explicit_three_four_five_order_separation(self) -> None:
        rows = self.rebuilt["low_order_separation"]
        self.assertEqual([row["n"] for row in rows], [3, 4, 5])
        self.assertEqual(rows[0]["collapsed"], [[1, 1]])
        self.assertEqual(rows[0]["required"], [[3, 1]])
        self.assertEqual(rows[1]["collapsed"], [[8, 2]])
        self.assertEqual(rows[1]["required"], [[8, 1], [6, 1]])
        self.assertEqual(rows[2]["collapsed"], [[17, 3]])
        self.assertEqual(rows[2]["required"], [[15, 1], [13, 1], [11, 1]])
        self.assertEqual(rows[0]["required_defects"], [1])
        self.assertEqual(rows[1]["required_defects"], [2, 3])
        self.assertEqual(rows[2]["required_defects"], [3, 4, 5])

    def test_07_deterministic_rebuild_and_frozen_byte_identity(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "rebuilt.json"
            result = run_module("--output", str(output))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(output.read_bytes(), WITNESS.read_bytes())
            summary = adc.verify_witness(output)
            self.assertEqual(summary["formula_target_positions"], 4851)
            self.assertEqual(summary["existing_candidate_rule_checks"], 342)
        self.assertEqual(digest(WITNESS), HASH)

    def test_08_main_build_isolated_from_saved_targets(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")), \
             mock.patch.object(adi, "saved_target_audit", side_effect=AssertionError("target audit")):
            after = json.dumps(adc.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        self.assertFalse(self.rebuilt["metadata"]["target_file_read"])
        self.assertFalse(self.rebuilt["metadata"]["saved_target_compared"])

    def test_09_tamper_replay_and_overwrite_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["formula_target_positions"] = 4852
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(adc.VerificationError):
                adc.verify_witness(bad)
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
            self.assertFalse(output["project_module_imported"])
            self.assertFalse(output["target_file_read"])
            self.assertFalse(output["writes_files"])

    def test_11_invalid_inputs_ast_and_no_solver_or_target_backdoor(self) -> None:
        calls = (lambda: adc.validate_order(2), lambda: adc.validate_row(3, 2),
                 lambda: adc.required_polynomial(2), lambda: adc.collapsed_polynomial(2),
                 lambda: adc.calculate_row(3, 2), lambda: adc.mismatch_reason(2),
                 lambda: adc.order_certificate(2))
        for call in calls:
            with self.assertRaises(adc.VerificationError):
                call()
        for path in (MODULE, VERIFIER, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)), path)
        for path in (MODULE, VERIFIER):
            source = path.read_text(encoding="utf-8")
            self.assertNotIn("milp(", source)
            self.assertNotIn("load_targets", source)
            self.assertNotIn("polynomials.json", source)
            self.assertNotIn("--force", source)

    def test_12_theorem_and_research_log_boundaries(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四对角修正坍缩.md").read_text(encoding="utf-8")
        for phrase in ("定理124.1", "引理124.2", "定理124.3", "定理124.4",
                       "n-2,n-1,\\ldots,2n-5", "(i-2)(2n-i)-4", "475936",
                       HASH, "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第118轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in (HASH, "边界源", "超时", "证据分级", "常数亏量"):
            self.assertIn(phrase, log)
        self.assertFalse(self.rebuilt["summary"]["actual_target_assignment_identified"])
        self.assertFalse(self.rebuilt["summary"]["natural_area_partner_constructed"])
        self.assertFalse(self.rebuilt["summary"]["original_problem_solved"])

    def test_13_registration_navigation_and_old_hash_preservation(self) -> None:
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 128", registry)
        self.assertIn("id: T141", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("118", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for path, expected in ((OLD117, OLD117_HASH), (OLD116, OLD116_HASH),
                               (OLD111, OLD111_HASH)):
            self.assertEqual(digest(path), expected)


if __name__ == "__main__":
    unittest.main()
