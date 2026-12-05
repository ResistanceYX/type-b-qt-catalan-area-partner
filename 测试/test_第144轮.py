#!/usr/bin/env python3
"""第144轮：纵向仿射NE更新、非零锚点缺陷与九阶全类残差障碍。"""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from unittest import mock

from typeb.core import research
from typeb.rowmotion import area_four_overflow_adaptive_terminal_decoding as aat
from typeb.rowmotion import area_four_overflow_affine_ne_transport as ant
from typeb.rowmotion import area_four_overflow_separable_cohorts as sc
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区仿射NE输运.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区仿射NE输运有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区仿射NE输运验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_affine_ne_transport.py"
HASH = "44dae94ed390945cf32d0384d8fab2f499febe749759dcfa093a5ae505b4074e"
AUDIT_HASH = "e51f884ad0c62be72248bab6d118789ad545fecf56f10ef5b8c5e59a3ca3e1c8"
OLD_WITNESSES = {
    "面积四越区锚点输运缺陷.json": "6a9e4d59addaf84213beedcdaa5ce8d5881d087101b868670235a8c192080f42",
    "面积四越区锚点输运缺陷有限审计.json": "abfbe87af88d6ce3272be42474700e135d02b07c745ddc7780e040cc21791867",
    "面积四越区锚点cohort分裂.json": "e37a3ad5dcb7ab59ebeb55ff5be80cb2996c95e55569870ce38fd341064e4978",
    "面积四越区锚点cohort分裂有限审计.json": "bbd5ea4807280a991aa8b44b0c20766f8cdee8d73b4ad44315084de9b6f791ad",
    "面积四越区一般可分cohort.json": "145e1de9488fe3e3f99491d6b1bfb0c0c2d415fc6970f65bc9776b437b108ece",
    "面积四越区一般可分残差有限审计.json": "239421070eea6a66884125552026fe245a019daedf0a5815dc2296e18f353a17",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def environment() -> dict[str, str]:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    return env


def run_replay(optimized: bool = False, witness: Path = WITNESS,
               audit: Path = AUDIT, hashes: bool = True) -> subprocess.CompletedProcess:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += [str(VERIFIER), "--witness", str(witness), "--audit-witness", str(audit)]
    if hashes:
        command += ["--sha256", HASH, "--audit-sha256", AUDIT_HASH]
    return subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)


class Round144Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = ant.build_analysis()
        cls.audit = ant.build_saved_target_audit()
        cls.source, cls.residuals = sc.saved_residuals()
        cls.overflow = {}
        for n in range(4, 10):
            _, cls.overflow[n] = asow.baseline_and_overflow(n)

    def test_01_dual_witnesses_old_hashes_and_metadata(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 5232)
        self.assertEqual(AUDIT.stat().st_size, 11822)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(json.loads(AUDIT.read_text(encoding="utf-8")), self.audit)
        self.assertEqual(self.main["metadata"]["round"], 144)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertTrue(self.audit["metadata"]["target_file_read"])
        self.assertFalse(self.audit["metadata"]["used_in_main_construction"])
        self.assertEqual(self.main["summary"], {
            "direct_actual_shallow_paths": 165,
            "direct_positive_age_paths": 120,
            "formula_NE_transitions": 16618,
            "formula_anchor_splits": 90,
            "formula_nonzero_defect_splits": 90,
            "formula_positive_age_positions": 30856,
            "original_problem_solved": False,
            "saved_target_read": False,
            "separable_rows": 108,
            "two_bump_positions": 858,
        })
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_telescoping_correction_NE_jump_and_stable_boundary(self) -> None:
        u = {a: a * a - 4 * a - 1 for a in range(1, 26)}
        v = {a: (-1) ** a * (a + 2) for a in range(1, 26)}
        positions = transitions = 0
        for i in range(2, 21):
            for age in range(1, i + 2):
                expected = (sum(u[ell] + i * v[ell] for ell in range(age, i + 1))
                            if age <= i else 0)
                observed = ant.correction(i, age, u, v)
                self.assertEqual(observed, expected, (i, age))
                self.assertEqual(ant.layer(i, i + 3, age, u, v), 2 * i + 3 - expected)
                positions += 1
                if age <= i:
                    jump = ant.correction(i, age, u, v) - ant.correction(i, age + 1, u, v)
                    self.assertEqual(jump, u[age] + i * v[age])
                    self.assertEqual(ant.layer(i, i + 3, age + 1, u, v) -
                                     ant.layer(i, i + 3, age, u, v), jump)
                    transitions += 1
                else:
                    self.assertEqual(age, i + 1)
                    self.assertEqual(observed, 0)
        self.assertEqual((positions, transitions), (228, 209))
        certificate = self.main["formula_update_certificate"]
        self.assertEqual(certificate["positive_age_positions_checked"], 30856)
        self.assertEqual(certificate["NE_transitions_checked"], 16618)
        self.assertEqual(certificate["stable_positions_checked"], 14238)
        self.assertTrue(certificate["stable_calibration_and_NE_jump_formula_hold"])

    def test_03_anchor_defect_law_common_jump_and_separable_normalization(self) -> None:
        u, v = ant.demo_tables(20)
        old_positions = new_positions = 0
        for age in range(3, 10):
            b = age - 1
            for z in range(6):
                checked = ant.anchor_rule_certificate(age, z, u, v)
                expected = [u[b] + (b + s) * v[b] for s in range(z + 2)]
                self.assertEqual(checked["all_jumps"], expected)
                self.assertEqual(checked["defects"], [s * v[b] for s in range(1, z + 2)])
                self.assertEqual(checked["new_layers"],
                                 [checked["common_calibrated_row"][x] + (x + 1) * v[b]
                                  for x in range(z + 1)])
                self.assertFalse(checked["common_jump"])
                old_positions += z + 2
                new_positions += z + 1
        self.assertEqual((old_positions, new_positions), (189, 147))
        zero_v = {a: 0 for a in range(1, 20)}
        nonzero_u = {a: 3 * a - 2 for a in range(1, 20)}
        common = ant.anchor_rule_certificate(5, 2, nonzero_u, zero_v)
        self.assertTrue(common["common_jump"])
        self.assertFalse(common["zero_jump"])
        self.assertEqual(common["defects"], [0, 0, 0])
        self.assertEqual(common["endpoint_jump"], nonzero_u[4])
        rows = self.main["separable_row_certificate"]
        self.assertEqual((rows["rows_checked"], rows["positions_checked"]), (108, 540))
        self.assertTrue(rows["B_is_constant_in_z"])

    def test_04_two_bump_closed_form_and_actual_anchor_paths(self) -> None:
        positions = 0
        for i in range(2, 51):
            for age in range(1, i + 2):
                expected = 2 - i if age == 2 and i >= 2 else 0
                self.assertEqual(ant.two_bump_correction(i, age), expected, (i, age))
                self.assertEqual(ant.two_bump_correction(i, age),
                                 ant.correction(i, age, *ant.two_bump_tables(55)))
                positions += 1
        self.assertEqual(positions, 1323)
        direct = self.main["direct_path_certificate"]
        zero, one = direct["two_bump_anchor_z0"], direct["two_bump_anchor_z1"]
        self.assertEqual((zero["old_layers"], zero["new_layers"], zero["all_jumps"],
                          zero["defects"]), ([6, 8], [7], [0, -1], [-1]))
        self.assertEqual((one["old_layers"], one["new_layers"], one["all_jumps"],
                          one["defects"]), ([7, 9, 11], [8, 9], [0, -1, -2], [-1, -2]))
        for example in (zero, one):
            for record in example["path_records"]:
                self.assertEqual(record["new_word"], record["old_word"] + "NE")
                i, j = record["pair_i"], record["pair_j"]
                self.assertEqual(research.path_cells(record["old_word"]), asow.pair_cells(i, j))
                self.assertEqual(research.area(record["old_word"]), 4)
        self.assertTrue(direct["explicit_infinite_rule_has_nonzero_anchor_defects"])

    def test_05_actual_paths_area_cells_ages_and_partition_inverse(self) -> None:
        u, v = ant.two_bump_tables(20)
        checked = positive = transitions = 0
        for n in range(4, 13):
            census = asow.pair_census(n, direct=True, include_records=True)
            for record in census["records"]:
                i, j, age, word = (record["pair_i"], record["pair_j"],
                                   record["age"], record["path_word"])
                target = asf.cross_pair_target(n, i, j)
                self.assertEqual(research.area(word), 4)
                self.assertEqual(research.path_cells(word), asow.pair_cells(i, j))
                self.assertEqual(gsp.path_from_partition(n, target), word)
                self.assertEqual(gsp.root_filter_partition(n, word), target)
                self.assertEqual(aat.decode_age(word), age)
                checked += 1
                if age >= 1:
                    positive += 1
                    self.assertEqual(ant.two_bump_layer(i, j, age), ant.layer(i, j, age, u, v))
                    if record["overflow"]:
                        self.assertEqual(asow.shallow_pair_word(i, j, age + 1), word + "NE")
                        self.assertEqual(ant.two_bump_layer(i, j, age + 1) -
                                         ant.two_bump_layer(i, j, age),
                                         ant.ne_jump(i, age, u, v))
                        transitions += 1
        self.assertEqual((checked, positive, transitions), (165, 120, 86))

    def test_06_explicit_rule_orders4_through8_and_order9_negative_capacity(self) -> None:
        expected = {
            4: [[3, 1]], 5: [[4, 2]], 6: [[5, 2], [6, 1]],
            7: [[7, 3], [8, 1]], 8: [[9, 3], [10, 2]],
        }
        total = 0
        for row in self.audit["explicit_two_bump_rule"]["orders"][:5]:
            n = row["order"]
            self.assertEqual(row["signed_remainder_layers"], expected[n])
            self.assertEqual(row["negative_capacities"], [])
            self.assertTrue(row["aggregate_birth_completion_possible"])
            records = row["positive_path_records"] + row["birth_path_records"]
            self.assertEqual(len(records), row["overflow_paths"])
            self.assertEqual(Counter(r["layer"] for r in records),
                             self.residuals[n])
            for record in records:
                self.assertEqual(record["order"], n)
                self.assertEqual(research.path_cells(record["path_word"]),
                                 asow.pair_cells(record["pair_i"], record["pair_j"]))
            total += len(records)
        self.assertEqual(total, 32)
        self.assertEqual(self.audit["explicit_two_bump_rule"]
                         ["explicit_path_assignments_orders4_through8"], 32)
        ninth = self.audit["explicit_two_bump_rule"]["orders"][5]
        self.assertEqual(ninth["negative_capacities"], [[9, -2], [10, -1]])
        self.assertFalse(ninth["aggregate_birth_completion_possible"])
        self.assertEqual(ninth["signed_remainder_layers"],
                         [[8, 1], [9, -2], [10, -1], [11, 5], [12, 2], [13, 1]])

    def test_07_domains_36000_product_100_tables_and_three_classes(self) -> None:
        domains = ant.correction_domains(self.overflow, self.residuals, 8)
        expected = {
            (1, 2): [0, 1], (1, 3): [0, 1, 2],
            (1, 4): [0, 1, 2, 3], (1, 5): [0, 1, 2, 3, 4],
            (2, 2): [-2, -1, 0], (2, 3): [-2, -1, 0, 1],
            (2, 4): [-2, -1, 0, 1, 2], (3, 3): [-4, -3, -2, -1, 0],
        }
        self.assertEqual(domains, expected)
        keys = sorted(domains)
        product_size = 1
        for key in keys:
            product_size *= len(domains[key])
        self.assertEqual(product_size, 36000)
        positive_by_order = {
            n: [((r["age"], r["pair_i"]), r["naive_layer"])
                for r in self.overflow[n] if r["age"] >= 1]
            for n in range(4, 9)
        }
        triple_counts = Counter()
        obstruction_patterns = Counter()
        compatible = 0
        for values in itertools.product(*(domains[key] for key in keys)):
            h = dict(zip(keys, values))
            differences = [h[1, i] - h[2, i] for i in (2, 3, 4)]
            if 2 * differences[1] != differences[0] + differences[2]:
                continue
            if any((lambda forced, n=n: any(forced[k] > self.residuals[n][k] for k in forced))(
                    Counter(naive - h[key] for key, naive in positive_by_order[n]))
                   for n in range(4, 9)):
                continue
            compatible += 1
            triple = (h[1, 2], h[2, 2], h[1, 3])
            triple_counts[triple] += 1
            candidates = (("H1_i2", 9 - h[1, 2]),
                          ("H1_i3", 10 - h[1, 3]),
                          ("H2_i2", 8 - h[2, 2]))
            obstruction_patterns[tuple(name for name, layer in candidates if layer == 9)] += 1
        self.assertEqual(compatible, 100)
        self.assertEqual(triple_counts,
                         Counter({(0, 0, 0): 29, (1, -2, 1): 42, (1, -1, 0): 29}))
        self.assertEqual(obstruction_patterns,
                         Counter({("H1_i2",): 29, ("H1_i3",): 42, ("H2_i2",): 29}))
        relaxation = self.audit["whole_class_order8_relaxation"]
        self.assertEqual(relaxation["compatible_relaxed_order8_tables"], 100)
        self.assertTrue(relaxation["this_is_not_a_global_rule_count"])
        self.assertTrue(relaxation["no_artificial_H_or_parameter_bound_used"])

    def test_08_three_order9_layer9_obstruction_paths(self) -> None:
        branches = self.audit["whole_class_order8_relaxation"]["order9_branch_obstructions"]
        expected = [
            ([0, 0, 0], 29, (2, 7, 1), 9, 0, "NNENENEENENENENNEE"),
            ([1, -2, 1], 42, (3, 7, 1), 10, 1, "NNENEENNEENENENNEE"),
            ([1, -1, 0], 29, (2, 6, 2), 8, -1, "NNENENEENENENNEENE"),
        ]
        self.assertEqual(len(branches), 3)
        for branch, (triple, count, coordinates, naive, correction, word) in zip(branches, expected):
            record = branch["order9_path"]
            self.assertEqual(branch["triple_H1i2_H2i2_H1i3"], triple)
            self.assertEqual(branch["relaxed_order8_table_count"], count)
            self.assertEqual((record["pair_i"], record["pair_j"], record["age"]), coordinates)
            self.assertEqual((record["naive_layer"], record["correction"], record["layer"]),
                             (naive, correction, 9))
            self.assertEqual(record["path_word"], word)
            self.assertEqual(branch["order9_residual_layer9_capacity"], 0)
            self.assertEqual(research.area(word), 4)
            target = tuple(record["target"])
            self.assertEqual(gsp.path_from_partition(9, target), word)
            self.assertEqual(gsp.root_filter_partition(9, word), target)
        self.assertNotIn(9, self.residuals[9])
        self.assertEqual(sorted(self.residuals[9]), [8, 10, 11, 12, 13, 14])

    def test_09_evidence_boundaries_and_no_overclaim(self) -> None:
        meta = self.main["metadata"]
        self.assertTrue(meta["longitudinal_affine_NE_update_theorem_proved"])
        self.assertTrue(meta["nonzero_anchor_defects_generated_by_update_equation"])
        self.assertTrue(meta["stable_i_plus_j_calibration_remains_an_assumption"])
        for result in (self.main, self.audit):
            metadata = result["metadata"]
            self.assertFalse(metadata["actual_target_assignment_identified"])
            self.assertFalse(metadata["natural_area_partner_constructed"])
            self.assertFalse(metadata["arbitrary_order_actual_target_completion_constructed"])
            self.assertFalse(metadata["original_problem_solved"])
        audit_meta = self.audit["metadata"]
        self.assertEqual(audit_meta["whole_affine_class_first_failure_order_in_stated_residual"], 9)
        self.assertFalse(audit_meta["whole_general_separable_class_excluded"])
        self.assertFalse(audit_meta["j_dependent_or_nonaffine_updates_excluded"])
        self.assertTrue(audit_meta["orders7_through9_conditional_saved_targets_used"])
        self.assertFalse(audit_meta["order10_saved_residual_available"])
        self.assertIn("conditional SL2-string completions n=7,8,9",
                      self.audit["saved_target_source"])

    def test_10_main_build_isolated_from_saved_target_and_audit(self) -> None:
        with mock.patch.object(ant.sc, "saved_residuals",
                               side_effect=AssertionError("target residual called")), \
             mock.patch.object(ant, "build_saved_target_audit",
                               side_effect=AssertionError("audit called")), \
             mock.patch.object(ant.research, "load_targets",
                               side_effect=AssertionError("target read")):
            rebuilt = ant.build_analysis()
        self.assertEqual(rebuilt, self.main)
        self.assertFalse(rebuilt["summary"]["saved_target_read"])
        self.assertTrue(rebuilt["evidence_boundary"]["saved_residual_audit_is_not_in_main_witness"])
        self.assertNotIn("whole_class_order8_relaxation", rebuilt)

    def test_11_field_byte_determinism_and_project_cli(self) -> None:
        self.assertEqual(WITNESS.read_bytes(), serialized(self.main))
        self.assertEqual(AUDIT.read_bytes(), serialized(self.audit))
        self.assertEqual(ant.verify_witness()["formula_anchor_splits"], 90)
        audit_summary = ant.verify_audit_witness()
        self.assertEqual(audit_summary["explicit_infinite_rule_completes_through_order"], 8)
        self.assertEqual(audit_summary["whole_affine_class_first_failure_order"], 9)
        self.assertEqual(audit_summary["relaxed_order8_tables"], 100)
        for option in ("--verify", "--verify-audit"):
            result = subprocess.run([sys.executable, "-m",
                                     "typeb.rowmotion.area_four_overflow_affine_ne_transport", option],
                                    cwd=ROOT, env=environment(), text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertFalse(json.loads(result.stdout)["original_problem_solved"])

    def test_12_standard_library_replay_normal_mode(self) -> None:
        result = run_replay()
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertTrue(output["field_identical"] and output["byte_identical"])
        self.assertTrue(output["audit_field_identical"] and output["audit_byte_identical"])
        self.assertEqual(output["explicit_infinite_rule_completes_through_order"], 8)
        self.assertEqual(output["whole_affine_NE_first_failure_order"], 9)
        self.assertTrue(output["explicit_rule_has_nonzero_anchor_defects"])
        self.assertTrue(output["relaxed_order8_tables_not_global_rule_count"])
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])
        self.assertTrue(output["saved_residuals_are_literal_audit_inputs"])

    def test_13_optimized_refusal_and_optimized_independent_replay(self) -> None:
        refused = subprocess.run([sys.executable, "-O", "-m",
                                  "typeb.rowmotion.area_four_overflow_affine_ne_transport", "--verify"],
                                 cwd=ROOT, env=environment(), text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("optimized mode is refused", refused.stderr)
        result = run_replay(optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertTrue(output["byte_identical"] and output["audit_byte_identical"])
        self.assertFalse(output["whole_general_separable_class_excluded"])
        self.assertFalse(output["original_problem_solved"])

    def test_14_tamper_overwrite_invalid_ast_json_types_and_no_solver(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bad = root / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_anchor_splits"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(ant.VerificationError):
                ant.verify_witness(bad)
            with self.assertRaises(ant.VerificationError):
                ant.write_new({}, bad)
            rejected = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(rejected.returncode, 0)
            bad_audit = root / "bad-audit.json"
            raw_audit = json.loads(AUDIT.read_text(encoding="utf-8"))
            raw_audit["whole_class_order8_relaxation"]["compatible_relaxed_order8_tables"] = 99
            bad_audit.write_text(json.dumps(raw_audit, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(ant.VerificationError):
                ant.verify_audit_witness(bad_audit)
            rejected_audit = run_replay(audit=bad_audit, hashes=False)
            self.assertNotEqual(rejected_audit.returncode, 0)
        invalid = [lambda: ant.ne_jump(1, 1, {1: 0}, {1: 0}),
                   lambda: ant.correction(2, 0, {1: 0}, {1: 0}),
                   lambda: ant.layer(2, 2, 1, {1: 0}, {1: 0}),
                   lambda: ant.anchor_rule_certificate(2, 0, *ant.demo_tables()),
                   lambda: ant.two_bump_u(0),
                   lambda: ant.parameter_value({}, 1)]
        for call in invalid:
            with self.assertRaises(ValueError):
                call()
        for path in (MODULE, VERIFIER, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            imported = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    imported.update(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    imported.add(node.module)
                if path != Path(__file__):
                    self.assertFalse(isinstance(node, ast.Assert), f"assert in {path}")
            self.assertFalse(any(name.startswith(("scipy", "z3", "ortools", "pulp"))
                                 for name in imported))
        text = VERIFIER.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", text)
        self.assertNotIn("import typeb", text)
        self.assertNotIn("polynomials.json", text)

        def check(value) -> None:
            if isinstance(value, dict):
                for item in value.values():
                    check(item)
            elif isinstance(value, list):
                for item in value:
                    check(item)
            else:
                self.assertNotIsInstance(value, float)
        check(self.main)
        check(self.audit)

    def test_15_theorem_log_registration_navigation_and_quick_counts(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区仿射NE输运.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第144轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理150.1", "定理150.2", "有限证伪150.4", "36000", "100",
                       "32", "九阶", "非零锚点缺陷", HASH, AUDIT_HASH,
                       "不是全局规则数", "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        self.assertIn("专项测试", log)
        self.assertIn("仿射", log)
        self.assertNotIn("H_{r+a?}", log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮", (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T181", registry)
        self.assertIn("id: T182", registry)
        self.assertIn("第147轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区仿射NE输运验证.py", test_readme)
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
