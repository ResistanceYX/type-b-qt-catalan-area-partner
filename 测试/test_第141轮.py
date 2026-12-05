#!/usr/bin/env python3
"""第141轮：一般可分cohort签名、无界支撑延拓与零缺陷残差非识别。"""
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

from typeb.rowmotion import area_four_overflow_separable_cohorts as sc

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区一般可分cohort.json"
AUDIT = ROOT / "见证" / "行运动" / "面积四越区一般可分残差有限审计.json"
VERIFIER = ROOT / "测试" / "只读面积四越区一般可分cohort验证.py"
MODULE = ROOT / "src" / "typeb" / "rowmotion" / "area_four_overflow_separable_cohorts.py"
HASH = "145e1de9488fe3e3f99491d6b1bfb0c0c2d415fc6970f65bc9776b437b108ece"
AUDIT_HASH = "239421070eea6a66884125552026fe245a019daedf0a5815dc2296e18f353a17"
OLD_WITNESSES = {
    "面积四越区双对角阈值族.json": "bd96e657d7af1c330406ba8bb3430cc827f6f170b5feec5039a135bdf9dd3197",
    "面积四越区双对角阈值残差有限审计.json": "1593b78e61f8c884d5807c1beb2e93b367da20a2906a1238abe51b868772fcdc",
    "面积四越区三角域积分.json": "938a94d71cc61a7c4b7d38adcc6717b5332e98b3ea9b7de25cfa1fdb9ab0b6e0",
    "面积四越区有界后缀刚性.json": "f06448e1326644c4eef92027eadef94644997cabd94732dc72ac51cbd8be2be9",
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


class Round141Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.main = sc.build_analysis()
        cls.audit = sc.build_saved_target_audit()

    def test_01_dual_witnesses_and_old_hashes(self) -> None:
        self.assertEqual(WITNESS.stat().st_size, 3226)
        self.assertEqual(AUDIT.stat().st_size, 17158)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(digest(AUDIT), AUDIT_HASH)
        self.assertEqual(json.loads(WITNESS.read_text(encoding="utf-8")), self.main)
        self.assertEqual(json.loads(AUDIT.read_text(encoding="utf-8")), self.audit)
        self.assertEqual(self.main["metadata"]["round"], 141)
        self.assertFalse(self.main["metadata"]["target_file_read"])
        self.assertTrue(self.audit["metadata"]["target_file_read"])
        self.assertFalse(self.audit["metadata"]["used_in_main_construction"])
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)

    def test_02_formula_and_direct_path_certificates(self) -> None:
        formula = self.main["formula_path_certificate"]
        direct = self.main["direct_path_certificate"]
        self.assertEqual(formula["orders"], [4, 60])
        self.assertEqual(formula["overflow_positions"], 18271)
        self.assertEqual(formula["layer_evaluations"], 18271)
        self.assertEqual(formula["cohort_birth_positions"], 30)
        self.assertEqual(direct["actual_overflow_paths"], 131)
        self.assertEqual(direct["layer_evaluations"], 131)
        self.assertFalse(formula["saved_target_read"])
        self.assertFalse(direct["saved_target_read"])

    def test_03_general_signature_inverse_sum_and_gauge(self) -> None:
        checked = 0
        for age in range(6):
            r = max(2, age)
            for z in range(8):
                u = [age - 2 * row + row * row for row in range(z + 1)]
                w = 2 - age
                curvatures = [((-1) ** h) * (2 * h + age) for h in range(1, z)]
                row = sc.signature_row(age, z, u, w, curvatures)
                expected = [u[z] + w * x + sum((x - h) * curvatures[h - 1]
                                               for h in range(1, x))
                            for x in range(z + 1)]
                self.assertEqual(row["layers"], expected)
                self.assertEqual(row["curvatures"], curvatures)
                A, B = row["A"], row["B"]
                self.assertEqual(A[0], 0)
                if z:
                    self.assertEqual(A[1], 1 - w)
                self.assertEqual(B, [2 * r + 1 + k - u[k] for k in range(z + 1)])
                self.assertEqual(row["layers"],
                                 [sc.layer_from_AB(age, x, z, A, B) for x in range(z + 1)])
                for gauge in (-5, 7):
                    shifted = [sc.layer_from_AB(age, x, z,
                                                [value + gauge for value in A],
                                                [value - gauge for value in B])
                               for x in range(z + 1)]
                    self.assertEqual(shifted, expected)
                expected_sum = ((z + 1) * u[z] + w * z * (z + 1) // 2 +
                                sum(curvatures[h - 1] * (z - h) * (z - h + 1) // 2
                                    for h in range(1, z)))
                self.assertEqual(row["layer_sum"], expected_sum)
                checked += 1
        self.assertEqual(checked, 48)
        certificate = self.main["signature_certificate"]
        self.assertEqual(certificate["rows_checked"], 99)
        self.assertEqual(certificate["positions_checked"], 594)
        self.assertEqual(certificate["curvature_entries_checked"], 405)
        self.assertEqual(certificate["positive_curvature_components_checked"], 180)

    def test_04_uniform_prefix_frozen_curvature_and_new_tail(self) -> None:
        custom = sc.signature_row(2, 3, [4, 0, 9, 3], -2, [3, -5])
        self.assertEqual(custom["layers"], [3, 1, 2, -2])
        self.assertEqual(custom["A"], [0, 3, 3, 8])
        self.assertEqual(custom["B"], [1, 6, -2, 5])
        self.assertEqual(custom["prefix_increment"], -6)
        for age in range(5):
            u = [3 + age + 2 * z for z in range(8)]
            w = age - 1
            curvatures = [h - age for h in range(1, 8)]
            previous = None
            for z in range(8):
                row = sc.signature_row(age, z, u, w, curvatures)
                if previous is not None:
                    self.assertEqual(row["layers"][:-1], [value + 2 for value in previous])
                    self.assertEqual(row["prefix_increment"], 2)
                previous = row["layers"]
        certificate = self.main["signature_certificate"]
        self.assertEqual(certificate["prefix_T_i_edges_checked"], 495)
        self.assertEqual(certificate["old_curvature_components_frozen_checked"], 324)
        self.assertEqual(certificate["birth_rows_checked"], 9)

    def test_05_support_candidates_are_complete_without_coefficient_bounds(self) -> None:
        residual = Counter({2: 2, 4: 2, 5: 1})
        old = (2, 4)
        candidates = sc.candidate_rows(old, residual)
        brute = []
        for shift in range(-10, 11):
            prefix = tuple(value + shift for value in old)
            for tail in sorted(residual):
                row = prefix + (tail,)
                if sc.counter_leq(Counter(row), residual):
                    brute.append(row)
        self.assertEqual(candidates, sorted(set(brute)))
        self.assertEqual(sc.candidate_rows(None, residual), [(2,), (4,), (5,)])
        synthetic = self.main["synthetic_support_certificate"]
        self.assertEqual(synthetic["exact_completions"], 12)
        self.assertTrue(synthetic["recursive_equals_direct_cartesian"])
        self.assertFalse(synthetic["saved_target_read"])

    def test_06_global_current_row_state_census(self) -> None:
        census = self.audit["global_current_row_state_census"]
        rows = census["rows"]
        self.assertEqual([row["order"] for row in rows], list(range(4, 9)))
        self.assertEqual([row["reachable_current_row_states"] for row in rows],
                         [1, 3, 48, 1382, 84025])
        self.assertEqual([row["raw_exact_transitions"] for row in rows],
                         [1, 3, 48, 1718, 86281])
        self.assertEqual(rows[-1]["distinct_candidate_rows_by_age"],
                         {"0": 490, "1": 299, "2": 100, "3": 5})
        self.assertIn("not historical rule counts", census["meaning"])
        self.assertTrue(census["deduplicating_current_states_preserves_future_reachability"])
        self.assertTrue(census["no_order9_global_exhaustion_claimed"])

    def test_07_explicit_zero_defect_completion_through_order9(self) -> None:
        explicit = self.audit["explicit_zero_mixed_defect_completion"]
        self.assertEqual(explicit["orders"], [4, 9])
        self.assertEqual(explicit["total_actual_overflow_paths_represented"], 49)
        self.assertEqual(len(explicit["actual_path_records"]), 49)
        self.assertTrue(explicit["every_mixed_defect_is_zero_by_A_plus_B_form"])
        self.assertTrue(explicit["outside_round140_single_hinge_curvature_class"])
        signatures = explicit["canonical_signatures"]
        self.assertEqual(signatures["0"]["u"], [3, 4, 5, 7, 9, 11])
        self.assertEqual(signatures["0"]["newborn_curvatures"], [0, -1, 2, -4])
        self.assertEqual(signatures["0"]["A"], [0, 1, 2, 4, 4, 8])
        self.assertEqual(signatures["0"]["B"], [2, 2, 2, 1, 0, -1])
        self.assertEqual(signatures["2"]["B"], [-2, -2, -3, -3])
        ninth = explicit["rows"][-1]["layers"]
        self.assertEqual(ninth, {"0": [11, 11, 11, 10, 11, 8],
                                 "1": [12, 12, 11, 13, 8],
                                 "2": [11, 12, 8, 12], "3": [13, 14]})
        for record in explicit["actual_path_records"]:
            signature = signatures[str(record["age"])]
            self.assertEqual(sc.layer_from_AB(record["age"], record["x"], record["z"],
                                              signature["A"], signature["B"]), record["layer"])
        self.assertTrue(explicit["orders7_through9_are_conditional_saved_targets"])

    def test_08_fixed_parent_order9_exactly90_not_global_census(self) -> None:
        fixed = self.audit["fixed_parent_order9_exhaustion"]
        self.assertEqual(fixed["candidate_counts"], {"0": 10, "1": 15, "2": 10, "3": 34})
        self.assertEqual(fixed["cartesian_candidates"], 51000)
        self.assertEqual(fixed["exact_completions"], 90)
        self.assertEqual(len(fixed["all_completions"]), 90)
        self.assertTrue(fixed["recursive_equals_direct_cartesian"])
        self.assertFalse(fixed["whole_order9_class_exhausted"])
        self.assertTrue(fixed["nonunique_extension_and_nonidentified_signature"])
        first, second = (row["layers"] for row in fixed["all_completions"][:2])
        self.assertEqual(first["3"], [13, 14]); self.assertEqual(second["3"], [14, 13])
        self.assertTrue(all(first[str(age)] == second[str(age)] for age in (0, 1, 2)))

    def test_09_residual_provenance_and_evidence_boundaries(self) -> None:
        source = self.audit["saved_target_source"]
        self.assertIn("published/cyclic n<=4", source)
        self.assertIn("reported direct-computation n=5,6", source)
        self.assertIn("conditional SL2-string completions n=7,8,9", source)
        metadata = self.audit["metadata"]
        self.assertTrue(metadata["orders7_through9_conditional_saved_targets_used"])
        self.assertFalse(metadata["general_separable_class_excluded_through_order9"])
        self.assertFalse(metadata["nonzero_mixed_defect_forced_by_saved_residuals"])
        self.assertFalse(metadata["minimum_failure_order_of_general_separable_class_determined"])
        self.assertFalse(metadata["order10_saved_residual_available"])
        self.assertFalse(metadata["order9_whole_class_census_performed"])
        for result in (self.main, self.audit):
            self.assertFalse(result["metadata"]["natural_area_partner_constructed"])
            self.assertFalse(result["metadata"]["actual_individual_target_exponents_identified"])
            self.assertFalse(result["metadata"]["arbitrary_order_actual_target_completion_constructed"])
            self.assertFalse(result["metadata"]["original_problem_solved"])

    def test_10_main_build_isolated_from_saved_target_and_audit(self) -> None:
        with mock.patch.object(sc, "saved_residuals",
                               side_effect=AssertionError("target residual called")), \
             mock.patch.object(sc, "build_saved_target_audit",
                               side_effect=AssertionError("audit called")), \
             mock.patch.object(sc.aors.research, "load_targets",
                               side_effect=AssertionError("target read")):
            rebuilt = sc.build_analysis()
        self.assertEqual(rebuilt, self.main)
        self.assertFalse(rebuilt["summary"]["saved_target_read"])
        self.assertFalse(rebuilt["metadata"]["finite_saved_target_audit_in_main_witness"])

    def test_11_field_byte_determinism_and_project_cli(self) -> None:
        self.assertEqual(WITNESS.read_bytes(), serialized(self.main))
        self.assertEqual(AUDIT.read_bytes(), serialized(sc.build_saved_target_audit()))
        audit_summary = sc.verify_audit_witness()
        self.assertEqual(audit_summary["fixed_parent_order9_exact_completions"], 90)
        self.assertFalse(audit_summary["whole_order9_class_exhausted"])
        result = subprocess.run([sys.executable, "-m",
                                 "typeb.rowmotion.area_four_overflow_separable_cohorts", "--verify"],
                                cwd=ROOT, env=environment(), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["formula_overflow_positions"], 18271)
        self.assertEqual(output["signature_rows_checked"], 99)
        self.assertFalse(output["saved_target_read"])

    def test_12_standard_library_replay_normal_mode(self) -> None:
        result = run_replay()
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertTrue(output["field_identical"] and output["byte_identical"])
        self.assertTrue(output["audit_field_identical"] and output["audit_byte_identical"])
        self.assertEqual(output["reachable_current_row_states_at_orders_4_through8"],
                         [1, 3, 48, 1382, 84025])
        self.assertEqual(output["fixed_parent_order9_exact_completions"], 90)
        self.assertFalse(output["whole_order9_class_exhausted"])
        self.assertFalse(output["nonzero_mixed_defect_forced"])
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])

    def test_13_optimized_refusal_and_optimized_independent_replay(self) -> None:
        refused = subprocess.run([sys.executable, "-O", "-m",
                                  "typeb.rowmotion.area_four_overflow_separable_cohorts", "--verify"],
                                 cwd=ROOT, env=environment(), text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("optimized mode is refused", refused.stderr)
        result = run_replay(optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["explicit_zero_defect_completion_through_order"], 9)
        self.assertEqual(output["explicit_actual_overflow_paths"], 49)
        self.assertFalse(output["target_file_read"])

    def test_14_tamper_overwrite_invalid_ast_json_types_and_no_solver(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bad = root / "bad.json"
            raw = json.loads(WITNESS.read_text(encoding="utf-8"))
            raw["summary"]["formula_overflow_positions"] += 1
            bad.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(sc.VerificationError):
                sc.verify_witness(bad)
            with self.assertRaises(sc.VerificationError):
                sc.write_new({}, bad)
            rejected = run_replay(witness=bad, hashes=False)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("replay failed", rejected.stderr)
        invalid = [lambda: sc.anchor(-1), lambda: sc.active_ages(3),
                   lambda: sc.signature_layer(0, 2, 1, [0, 0], 0, []),
                   lambda: sc.signature_row(0, -1, [], 0, []),
                   lambda: sc.signature_row(0, 1, [0], 0, []),
                   lambda: sc.canonical_tables(0, 1, [0, 0], 0.0, []),
                   lambda: sc.separable_H(-1, 0, [0], [0]),
                   lambda: sc.candidate_rows((), Counter({2: 1})),
                   lambda: sc.candidate_rows(None, Counter()),
                   lambda: sc.reachable_census({}, 3)]
        for call in invalid:
            with self.assertRaises(ValueError):
                call()
        for path in (MODULE, VERIFIER, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8")); imported = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    imported.update(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    imported.add(node.module)
            self.assertFalse(any(name.startswith(("scipy", "z3", "ortools", "pulp"))
                                 for name in imported))
        text = VERIFIER.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", text); self.assertNotIn("import typeb", text)
        self.assertNotIn("polynomials.json", text)
        def check(value) -> None:
            if isinstance(value, dict):
                for item in value.values(): check(item)
            elif isinstance(value, list):
                for item in value: check(item)
            else:
                self.assertNotIsInstance(value, float)
        check(self.main); check(self.audit)

    def test_15_theorem_log_registration_navigation_and_quick_counts(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四越区一般可分cohort与残差非识别.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程" / "第141轮-2026-12-04.md").read_text(encoding="utf-8")
        for phrase in ("定理147.1", "定理147.2", "有限审计147.3", "有限计算147.4",
                       "84025", "51000", "90", "零混合缺陷", HASH, AUDIT_HASH,
                       "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        self.assertIn("第142轮", log)
        self.assertIn("binom", log)
        self.assertIn("当前正式成果到第160轮", (ROOT / "README.md").read_text(encoding="utf-8"))
        self.assertIn("第 57—166 节分别记录第 51—160 轮", (ROOT / "成果.md").read_text(encoding="utf-8"))
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 160", registry)
        self.assertIn("id: T175", registry); self.assertIn("id: T176", registry)
        self.assertIn("第147轮聚焦验收记录", (ROOT / "文档" / "复现.md").read_text(encoding="utf-8"))
        test_readme = (ROOT / "测试" / "README.md").read_text(encoding="utf-8")
        self.assertIn("只读面积四越区一般可分cohort验证.py", test_readme)
        quick = (ROOT / "测试" / "快速检查.py").read_text(encoding="utf-8")
        lines = [line.strip() for line in quick.splitlines()]
        counts = (sum(x.startswith('run("测试/只读') for x in lines),
                  sum('"--verify"' in x or '"--verify-audit"' in x for x in lines),
                  sum("typeb/core/research.py" in x for x in lines))
        self.assertEqual(counts, (88, 108, 1))
        self.assertEqual(digest(WITNESS), HASH); self.assertEqual(digest(AUDIT), AUDIT_HASH)
        for name, expected in OLD_WITNESSES.items():
            self.assertEqual(digest(ROOT / "见证" / "行运动" / name), expected, name)


if __name__ == "__main__":
    unittest.main()
