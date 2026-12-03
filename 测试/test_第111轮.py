#!/usr/bin/env python3
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.rowmotion import area_four_structural_fan as asf

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四结构三层扇.json"
VERIFIER = ROOT / "测试" / "只读面积四结构三层扇验证.py"
HASH = "95d67462be41f61fc3bbe81f5d6531b2df215922920113624c01d9ebda2fe1cc"
OLD110 = ROOT / "见证" / "行运动" / "面积四残余来源障碍.json"
OLD110_HASH = "29234ce18296cbc65b3246d2a7f99b1ecbc347f3af8fe44aa80592a2f586e046"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_structural_fan", *args]
    return subprocess.run(command, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


class Round111Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = asf.build_analysis()

    def test_01_deterministic_witness_hash_isolation_and_old110(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 1000399)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "structural_rule_proved_for_actual_targets",
                    "stable_three_fan_rule_proved", "Z_n_equals_one_proved",
                    "anchor_exponent_prediction_proved",
                    "individual_deep_targets_identified",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        self.assertTrue(metadata["pair_sum_bijection_proved"])
        self.assertTrue(metadata["deep_remainder_necessity_proved_conditionally"])
        self.assertEqual(digest(OLD110), OLD110_HASH)

    def test_02_fan_normalization_and_generating_function(self) -> None:
        self.assertEqual([asf.p2(r) for r in range(-2, 9)],
                         [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5])
        self.assertEqual([asf.fan_value(k) for k in range(1, 9)],
                         [1, 2, 3, 4, 6, 7, 9, 10])
        # Long division by (1-x)(1-x^2), with numerator 1+x+x^4.
        numerator = {0: 1, 1: 1, 4: 1}
        coefficients = []
        for r in range(30):
            value = numerator.get(r, 0)
            value += coefficients[r - 1] if r >= 1 else 0
            value += coefficients[r - 2] if r >= 2 else 0
            value -= coefficients[r - 3] if r >= 3 else 0
            coefficients.append(value)
        self.assertEqual(coefficients, [asf.fan_value(r + 1) for r in range(30)])
        with self.assertRaises(asf.VerificationError):
            asf.fan_value(0)

    def test_03_pair_sum_bijection_and_stable_range(self) -> None:
        for k in range(1, 41):
            self.assertEqual(asf.pair_count_by_enumeration(k), asf.p2(k - 5))
            pairs = [(i, j) for i in range(2, k) for j in range(i + 1, k + 1)
                     if i + j == k]
            encoded = {(i - 2, j - i - 1) for i, j in pairs}
            expected = {(a, b) for a in range(max(0, k - 5) + 1)
                        for b in [k - 5 - 2 * a] if b >= 0}
            self.assertEqual(encoded, expected)
        for n in range(3, 31):
            pairs = asf.stable_pairs(n)
            self.assertTrue(all(2 <= i < j <= n - 1 and i + j <= n - 2
                                for i, j in pairs))
            self.assertEqual(len(pairs),
                             sum(asf.pair_fan_value(k) for k in range(1, n - 1)))
        self.assertEqual(asf.stable_pairs(6), [])
        self.assertEqual(asf.stable_pairs(7), [(2, 3)])

    def test_04_j2_diagonal_targets_exponents_and_defects(self) -> None:
        for n in range(3, 21):
            targets = set()
            for row in range(3, n + 1):
                target = asf.j2_target(n, row)
                targets.add(target)
                self.assertEqual(sum(target), n * n - 4)
                self.assertTrue(all(target[i] > target[i + 1]
                                    for i in range(len(target) - 1)))
                self.assertEqual(asf.j2_layer(row), row - 2)
                self.assertEqual(asf.j2_exponent(n, row),
                                 n * n - 2 * n - 2 * (row - 3))
                self.assertEqual(asf.j2_defect(n, row), n + row - 5)
            self.assertEqual(len(targets), n - 2)
            certificate = asf.structural_certificate(n, direct=True)
            self.assertEqual(certificate["direct_j2_census"], n - 2)
        self.assertEqual(asf.j2_target(3, 3), (3, 2))

    def test_05_area_three_pairs_and_cross_area_prepend(self) -> None:
        for n in range(4, 16):
            certificate = asf.structural_certificate(n, direct=True)
            self.assertTrue(certificate["direct_cross_tail_bijection_checked"])
            self.assertEqual(certificate["direct_lower_pair_census"],
                             (n - 2) * (n - 3) // 2)
            for i, j in asf.stable_pairs(n):
                tail = asf.area_three_pair_target(n - 1, i, j)
                target = asf.cross_pair_target(n, i, j)
                self.assertEqual(target, (2 * n - 2,) + tail)
                self.assertEqual(sum(target), n * n - 4)
                self.assertEqual(asf.pair_exponent(n, i, j),
                                 asf.minimum_exponent(n) - 2 * (i + j - 1))
                self.assertEqual(asf.pair_defect(n, i, j), n + i + j - 3)

    def test_06_three_component_decomposition_and_shallow_obstruction(self) -> None:
        for n in range(3, 101):
            certificate = asf.structural_certificate(n)
            self.assertEqual(len(certificate["layers"]), n - 2)
            self.assertEqual(certificate["deep_class_total_capacity"],
                             1 + (n - 3 if n - 2 > 1 else 0) +
                             (__import__("math").comb(n - 2, 3) if n - 2 >= 3 else 0))
            for row in certificate["layers"]:
                k = row["k"]
                self.assertEqual(row["j2_diagonal"], 1)
                self.assertEqual(row["deep_j1_or_recursive_j3_remainder"], k - 1)
                self.assertEqual(row["total_conditional_coefficient"],
                                 1 + (k - 1) + asf.pair_fan_value(k))
                self.assertEqual(row["shallow_deficit"], k - 1)
                self.assertEqual(row["shallow_diagonal_plus_pair_only"],
                                 1 + asf.pair_fan_value(k))
        self.assertEqual([asf.shallow_fan_value(k) for k in range(1, 9)],
                         [1, 1, 1, 1, 2, 2, 3, 3])
        self.assertEqual([asf.deep_remainder_value(k) for k in range(1, 9)],
                         [0, 1, 2, 3, 4, 5, 6, 7])

    def test_07_conditional_unique_anchor_and_evidence_boundary(self) -> None:
        prediction = self.rebuilt["predictions"]
        anchor = prediction["order_10_unique_minimum_under_full_rule"]
        self.assertEqual(anchor["target"], [17, 16, 14, 13, 11, 9, 7, 5, 3, 1])
        self.assertEqual(anchor["exponent"], 80)
        self.assertEqual(anchor["other_j1_or_recursive_j3_contribution_at_k1"], 0)
        for n in range(3, 101):
            first = asf.structural_certificate(n)["layers"][0]
            self.assertEqual((first["j2_diagonal"], first["area_three_pair_sum"],
                              first["deep_j1_or_recursive_j3_remainder"]), (1, 0, 0))
        self.assertFalse(prediction["predictions_used_in_pair_counting_proof"])
        self.assertFalse(prediction["predictions_are_actual_target_theorems"])

    def test_08_order_ten_target_level_predictions(self) -> None:
        rows = self.rebuilt["predictions"]["order_10_target_level_layers"]
        self.assertEqual([row["exponent"] for row in rows],
                         [80, 78, 76, 74, 72, 70, 68, 66])
        self.assertEqual([row["total_conditional_coefficient"] for row in rows],
                         [1, 2, 3, 4, 6, 7, 9, 10])
        expected_pairs = {5: [(2, 3)], 6: [(2, 4)], 7: [(2, 5), (3, 4)],
                          8: [(2, 6), (3, 5)]}
        for row in rows:
            k = row["k"]
            self.assertEqual(row["j2_target"], list(asf.j2_target(10, k + 2)))
            actual_pairs = [tuple(item["rows"]) for item in row["explicit_pair_targets"]]
            self.assertEqual(actual_pairs, expected_pairs.get(k, []))
            for item in row["explicit_pair_targets"]:
                i, j = item["rows"]
                self.assertEqual(item["predicted_second_exponent"], 82 - 2 * (i + j))
        first_pair = rows[4]["explicit_pair_targets"][0]
        self.assertEqual(first_pair["target"], [18, 16, 14, 12, 11, 9, 7, 5, 3, 1])
        self.assertEqual(first_pair["predicted_second_exponent"], 72)
        self.assertEqual(first_pair["predicted_size_defect"], 12)

    def test_09_new_order_eleven_predictions(self) -> None:
        ninth = self.rebuilt["predictions"]["order_11_new_ninth_layer"]
        self.assertEqual(ninth["k"], 9)
        self.assertEqual(ninth["exponent"], 83)
        self.assertEqual(ninth["predicted_coefficient"], 12)
        self.assertEqual((ninth["j2_diagonal"], ninth["deep_remainder"],
                          ninth["pair_sum"]), (1, 8, 3))
        self.assertEqual(ninth["pair_rows"], [[2, 7], [3, 6], [4, 5]])
        self.assertEqual(ninth["j2_target"], [19, 18, 17, 15, 13, 11, 9, 7, 5, 3])
        self.assertEqual(ninth["j2_target_predicted_exponent"], 83)
        self.assertEqual(self.rebuilt["summary"]["order_11_new_nonrecursive_prediction_at_83"], 12)
        self.assertTrue(self.rebuilt["predictions"]
                        ["order_11_fourth_residual_numeric_value_requires_separate_audit"])

    def test_10_explicit_saved_target_audit_and_residual_predictions(self) -> None:
        audit = asf.saved_target_audit(ROOT / "data" / "polynomials.json")
        self.assertTrue(audit["target_file_read"])
        self.assertEqual(audit["aggregate_fan_orders_checked"], [3, 9])
        self.assertEqual(audit["C9_6"], 18)
        self.assertEqual(audit["predicted_C10_5"], 24)
        self.assertEqual(audit["new_order_11_fourth_residual_prediction"],
                         {"exponent": 93, "coefficient": 28, "formula": "18+6+4=28"})
        self.assertEqual(len(audit["orders"]), 7)
        self.assertTrue(all(not row["structural_class_assignments_confirmed"]
                            for row in audit["orders"]))
        self.assertFalse(audit["class_level_predictions_confirmed"])
        self.assertFalse(audit["individual_target_predictions_confirmed"])
        self.assertTrue(audit["audit_is_not_an_arbitrary_order_theorem"])
        self.assertFalse(self.raw["metadata"]["saved_target_compared"])

    def test_11_missing_saved_target_cannot_change_main_build(self) -> None:
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with self.assertRaises(asf.VerificationError):
            asf.saved_target_audit(ROOT / "data" / "definitely-missing-r111.json")
        after = json.dumps(asf.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)

    def test_12_tamper_overwrite_optimization_and_independent_replay(self) -> None:
        summary = asf.verify_witness(WITNESS)
        self.assertEqual(summary["structural_orders"], 98)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["order_11_new_nonrecursive_prediction_at_83"] = 13
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(asf.VerificationError):
                asf.verify_witness(bad)
        refused = run_module("--output", str(WITNESS))
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("refusing to overwrite", refused.stderr)
        optimized = run_module("--verify", str(WITNESS), optimized=True)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        result = subprocess.run([sys.executable, str(VERIFIER), "--witness", str(WITNESS)],
                                cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        self.assertEqual(result.returncode, 0, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["status"], "ok")
        self.assertEqual(output["sha256"], HASH)
        self.assertTrue(output["full_witness_reconstructed"])
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])
        self.assertEqual(digest(WITNESS), HASH)

    def test_13_documentation_registration_navigation_and_invalid_inputs(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四结构三层扇.md").read_text(encoding="utf-8")
        for phrase in ("定理117.1", "定理117.2", "定理117.3", "深层余项", "行对和",
                       "2a+b=k-5", "83", "93", "12", "28", "条件", "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第111轮-2026-12-03.md").read_text(encoding="utf-8")
        self.assertIn(HASH, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 115", registry)
        self.assertIn("id: T134", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("111", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for call in (lambda: asf.validate_order(0), lambda: asf.j2_target(2, 3),
                     lambda: asf.j2_target(4, 2), lambda: asf.area_three_pair_target(3, 1, 2),
                     lambda: asf.cross_pair_target(3, 2, 3), lambda: asf.pair_layer(3, 3),
                     lambda: asf.pair_count_by_enumeration(0), lambda: asf.structural_rows(2)):
            with self.assertRaises(asf.VerificationError):
                call()
        summary = self.rebuilt["summary"]
        self.assertFalse(summary["individual_deep_targets_identified"])
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["original_problem_solved"])


if __name__ == "__main__":
    unittest.main()
