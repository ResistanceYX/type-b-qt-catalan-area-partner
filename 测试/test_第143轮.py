#!/usr/bin/env python3
"""第143轮：锚点输运缺陷、共同跳量独立性与NE不变子类有限审计。"""
from __future__ import annotations

import ast
import hashlib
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
from typeb.rowmotion import area_four_overflow_anchor_transport_defect as atd
from typeb.rowmotion import area_four_overflow_separable_cohorts as sc
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区锚点输运缺陷.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区锚点输运缺陷有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区锚点输运缺陷验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_anchor_transport_defect.py"
HASH = "6a9e4d59addaf84213beedcdaa5ce8d5881d087101b868670235a8c192080f42"
AUDIT_HASH = "abfbe87af88d6ce3272be42474700e135d02b07c745ddc7780e040cc21791867"
OLD_WITNESSES = {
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


class Round143Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = atd.build_analysis()
        cls.audit = atd.build_saved_target_audit()

    def test_01_dual_witnesses_and_old_hashes(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 6046)
        self.assertEqual(AUDIT.stat().st_size, 5239)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(json.loads(AUDIT.read_text(encoding="utf-8")), self.audit)
        self.assertEqual(self.main["metadata"]["round"], 143)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertTrue(self.audit["metadata"]["target_file_read"])
        self.assertFalse(self.audit["metadata"]["used_in_main_construction"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_naive_layers_corrections_and_complete_integer_inverse(self) -> None:
        positions = 0
        for age in range(3, 14):
            for z in range(8):
                old = [age + 2 * s * s - z for s in range(z + 2)]
                defects = [(-1) ** s * (age + z + 3 * s) for s in range(1, z + 2)]
                new = atd.layers_with_defects(age, z, old, defects)
                certificate = atd.transport_certificate(age, z, old, new)
                self.assertEqual(certificate["defects"], defects)
                self.assertEqual(certificate["endpoint_jump"], 2 * age + z - old[0])
                self.assertEqual(certificate["all_jumps"],
                                 [certificate["endpoint_jump"] + d for d in [0] + defects])
                self.assertEqual(atd.corrections_with_defects(certificate["old_h"], defects),
                                 certificate["new_eta"])
                for s in range(z + 2):
                    self.assertEqual(atd.old_naive_layer(age, z, s), 2 * age + z + s)
                for x in range(z + 1):
                    self.assertEqual(atd.new_naive_layer(age, z, x), 2 * age + z + x + 1)
                    self.assertEqual(new[x], 2 * age + z + old[x + 1] - old[0] + defects[x])
                    positions += 1
        self.assertEqual(positions, 396)

    def test_03_separable_cross_age_defect_and_common_jump_law(self) -> None:
        checked = 0
        for age in range(3, 11):
            old_w = 2 - age
            old_c = [(-1) ** h * (age + 2 * h) for h in range(1, 11)]
            for z in range(8):
                old = sc.signature_row(age - 1, z + 1,
                                       [age + q * q for q in range(z + 2)], old_w, old_c)
                # Choose the new signature independently, so nonzero defects are generic.
                new = sc.signature_row(age, z, [age - q for q in range(z + 1)],
                                       age - 4, [h - age for h in range(1, 10)])
                certificate = atd.transport_certificate(age, z, old["layers"], new["layers"])
                expected = [old["A"][x + 1] - new["A"][x] - new["B"][z]
                            for x in range(z + 1)]
                self.assertEqual(certificate["defects"], expected)
                generated = atd.ac.generated_signature(age, z, old_w, old_c)
                common = atd.transport_certificate(age, z, old["layers"], generated["layers"])
                self.assertTrue(common["common_jump"])
                self.assertEqual(generated["B"], [old["A"][1]] * (z + 1))
                self.assertEqual(generated["A"],
                                 [old["A"][x + 1] - old["A"][1] for x in range(z + 1)])
                checked += z + 1
        self.assertEqual(checked, 288)

    def test_04_actual_path_rules_prove_independence_not_naturalness(self) -> None:
        zero = atd.anchor_rule_example(3, 1, atd.zero_rule)
        bullet = atd.anchor_rule_example(3, 1, atd.bullet_rule)
        circ = atd.anchor_rule_example(3, 0, atd.circ_rule)
        self.assertEqual((zero["old_layers"], zero["new_layers"], zero["all_jumps"]),
                         ([7, 8, 9], [8, 9], [0, 0, 0]))
        self.assertEqual((bullet["old_layers"], bullet["new_layers"], bullet["all_jumps"]),
                         ([7, 8, 9], [8, 8], [0, 0, -1]))
        self.assertEqual(bullet["defects"], [0, -1])
        self.assertFalse(bullet["common_jump"])
        self.assertEqual((circ["old_layers"], circ["new_layers"], circ["all_jumps"]),
                         ([8, 9], [7], [-2, -2]))
        self.assertTrue(circ["common_jump"])
        self.assertFalse(circ["zero_jump"])
        for example in (zero, bullet, circ):
            for record in example["path_records"]:
                self.assertEqual(record["new_word"], record["old_word"] + "NE")
                i, j = record["pair_i"], record["pair_j"]
                self.assertEqual(research.path_cells(record["old_word"]), asow.pair_cells(i, j))
        self.assertTrue(self.main["evidence_boundary"]["formal_path_rules_prove_logical_independence_only"])

    def test_05_actual_words_area_cells_partition_inverse_and_rule_census(self) -> None:
        direct = self.main["direct_rule_certificate"]
        self.assertEqual(direct["actual_paths_checked"], 165)
        self.assertEqual(direct["stable_paths_checked"], 34)
        self.assertEqual(direct["overflow_paths_checked"], 131)
        self.assertEqual(sum(direct["target_free_rule_evaluations"].values()), 660)
        checked = 0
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
                self.assertEqual(atd.aat.decode_age(word), age)
                for rule in atd.RULES.values():
                    self.assertEqual(atd.rule_layer(i, j, age, rule),
                                     i + j - rule(i, j, age))
                checked += 1
        self.assertEqual(checked, 165)

    def test_06_positive_age_NE_invariance_forces_naive_layers_but_birth_is_free(self) -> None:
        certificate = self.main["NE_invariance_certificate"]
        self.assertEqual(certificate["shallow_pair_positions_checked"], 32509)
        self.assertEqual(certificate["positive_age_NE_chains_to_stability_checked"], 16618)
        self.assertEqual(certificate["birth_overflow_positions_left_free"], 1653)
        checked = 0
        for n in range(4, 25):
            for i in range(2, n - 1):
                for j in range(i + 1, n):
                    coordinates = asow.pair_coordinates(n, i, j)
                    age = coordinates["age"]
                    if not coordinates["stable"] and age >= 1:
                        self.assertEqual(atd.ne_birth_rule(i, j, age), 0)
                        self.assertEqual(atd.rule_layer(i, j, age, atd.ne_birth_rule), i + j)
                        stable_age = i + 1
                        self.assertEqual(asow.shallow_pair_word(i, j, stable_age),
                                         asow.shallow_pair_word(i, j, age) +
                                         "NE" * (stable_age - age))
                        checked += 1
                    elif not coordinates["stable"]:
                        self.assertEqual(age, 0)
                        self.assertEqual(atd.ne_birth_rule(i, j, age), 2)
        self.assertGreater(checked, 0)
        self.assertTrue(certificate["fixed_cell_EE_plus_NE_rigidity_is_stronger"])

    def test_07_saved_residual_signed_arithmetic_and_orders_four_through_seven(self) -> None:
        expected_remainders = {
            4: [[3, 1]], 5: [[4, 2]], 6: [[5, 2], [6, 1]],
            7: [[7, 2], [8, 2]],
        }
        for row in self.audit["orders"][:4]:
            n = row["order"]
            self.assertEqual(row["signed_remainder_layers"], expected_remainders[n])
            self.assertEqual(row["negative_capacities"], [])
            self.assertTrue(row["aggregate_birth_completion_possible"])
            self.assertEqual(sum(value for _, value in row["signed_remainder_layers"]),
                             row["free_birth_paths"])
            residual = Counter({key: value for key, value in row["saved_residual_layers"]})
            forced = Counter({key: value for key, value in row["forced_layers"]})
            # Explicitly check the signed union, rather than Counter subtraction.
            signed = {key: residual[key] - forced[key] for key in set(residual) | set(forced)}
            self.assertEqual([[key, signed[key]] for key in sorted(signed) if signed[key]],
                             row["signed_remainder_layers"])

    def test_08_order8_minimal_obstruction_and_order9_boundaries(self) -> None:
        eighth, ninth = self.audit["orders"][4:6]
        self.assertEqual(eighth["negative_capacities"], [[8, -1]])
        self.assertFalse(eighth["aggregate_birth_completion_possible"])
        self.assertEqual(eighth["forced_layers"], [[7, 2], [8, 2], [9, 2], [10, 1], [11, 1]])
        self.assertEqual(ninth["negative_capacities"], [[9, -3], [10, -1]])
        obstruction = self.audit["order8_minimal_obstruction"]
        self.assertEqual((obstruction["first_failure_order"], obstruction["layer"],
                          obstruction["forced_path_count"], obstruction["saved_residual_capacity"]),
                         (8, 8, 2, 1))
        self.assertEqual([record["path_word"] for record in obstruction["actual_paths"]],
                         ["NNENEENNEENNEENE", "NNENENEENENENNEE"])
        for record in obstruction["actual_paths"]:
            i, j, word = record["pair_i"], record["pair_j"], record["path_word"]
            self.assertGreaterEqual(record["age"], 1)
            self.assertEqual(i + j, 8)
            self.assertEqual(research.area(word), 4)
            self.assertEqual(research.path_cells(word), asow.pair_cells(i, j))
            target = tuple(record["target"])
            self.assertEqual(gsp.path_from_partition(8, target), word)
            self.assertEqual(gsp.root_filter_partition(8, word), target)

    def test_09_evidence_boundaries_and_no_overclaim(self) -> None:
        meta = self.main["metadata"]
        self.assertTrue(meta["stable_calibration_does_not_force_common_jump"])
        self.assertTrue(meta["general_separability_does_not_force_common_jump"])
        self.assertTrue(meta["common_jump_is_not_NE_layer_invariance"])
        self.assertTrue(meta["stable_i_plus_j_calibration_remains_an_assumption"])
        for result in (self.main, self.audit):
            metadata = result["metadata"]
            self.assertFalse(metadata["actual_target_assignment_identified"])
            self.assertFalse(metadata["natural_area_partner_constructed"])
            self.assertFalse(metadata["arbitrary_order_actual_target_completion_constructed"])
            self.assertFalse(metadata["original_problem_solved"])
        audit_meta = self.audit["metadata"]
        self.assertFalse(audit_meta["whole_general_separable_class_excluded"])
        self.assertFalse(audit_meta["common_jump_subclass_excluded"])
        self.assertTrue(audit_meta["orders7_through9_conditional_saved_targets_used"])
        self.assertFalse(audit_meta["order10_saved_residual_available"])
        self.assertIn("conditional SL2-string completions n=7,8,9",
                      self.audit["saved_target_source"])

    def test_10_main_build_isolated_from_saved_target_and_audit(self) -> None:
        with mock.patch.object(atd.sc, "saved_residuals",
                               side_effect=AssertionError("target residual called")), \
             mock.patch.object(atd, "build_saved_target_audit",
                               side_effect=AssertionError("audit called")), \
             mock.patch.object(atd.research, "load_targets",
                               side_effect=AssertionError("target read")):
            rebuilt = atd.build_analysis()
        self.assertEqual(rebuilt, self.main)
        self.assertFalse(rebuilt["summary"]["saved_target_read"])
        self.assertTrue(rebuilt["evidence_boundary"]["saved_residual_audit_is_not_in_main_witness"])

    def test_11_field_byte_determinism_and_project_cli(self) -> None:
        self.assertEqual(WITNESS.read_bytes(), serialized(self.main))
        self.assertEqual(AUDIT.read_bytes(), serialized(self.audit))
        self.assertEqual(atd.verify_witness()["formula_anchor_splits"], 90)
        audit_summary = atd.verify_audit_witness()
        self.assertEqual(audit_summary["NE_invariance_first_failure_order"], 8)
        self.assertFalse(audit_summary["common_jump_subclass_excluded"])
        for option in ("--verify", "--verify-audit"):
            result = subprocess.run([sys.executable, "-m",
                                     "typeb.rowmotion.area_four_overflow_anchor_transport_defect", option],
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
        self.assertEqual(output["NE_invariance_first_failure_order"], 8)
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])
        self.assertTrue(output["saved_residuals_are_literal_audit_inputs"])

    def test_13_optimized_refusal_and_optimized_independent_replay(self) -> None:
        refused = subprocess.run([sys.executable, "-O", "-m",
                                  "typeb.rowmotion.area_four_overflow_anchor_transport_defect", "--verify"],
                                 cwd=ROOT, env=environment(), text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("optimized mode is refused", refused.stderr)
        result = run_replay(optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertTrue(output["byte_identical"] and output["audit_byte_identical"])
        self.assertFalse(output["path_geometry_and_stable_calibration_alone_force_common_jump"])
        self.assertFalse(output["original_problem_solved"])

    def test_14_tamper_overwrite_invalid_ast_json_types_and_no_solver(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bad = root / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_anchor_splits"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(atd.VerificationError):
                atd.verify_witness(bad)
            with self.assertRaises(atd.VerificationError):
                atd.write_new({}, bad)
            rejected = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(rejected.returncode, 0)
        invalid = [lambda: atd.transport_certificate(2, 0, [1, 2], [1]),
                   lambda: atd.layers_with_defects(3, -1, [1, 2], [0]),
                   lambda: atd.layers_with_defects(3, 1, [1, 2], [0, 0]),
                   lambda: atd.corrections_with_defects([], []),
                   lambda: atd.zero_rule(1, 2, 0),
                   lambda: atd.circ_rule(2, 3, -1)]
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
        theorem = (ROOT / "文档" / "定理" / "面积四越区锚点输运缺陷.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第143轮-2026-12-05.md").read_text(encoding="utf-8")
        for phrase in ("定理149.1", "定理149.2", "定理149.3", "有限证伪149.4",
                       "16618", "八阶", "共同跳量", HASH, AUDIT_HASH,
                       "停止", "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        self.assertIn("专项测试", log)
        self.assertIn("共同跳量", log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮", (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T179", registry)
        self.assertIn("id: T180", registry)
        self.assertIn("第147轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区锚点输运缺陷验证.py", test_readme)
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
