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
from typeb.rowmotion import area_four_residual_origin as aro
from typeb.rowmotion import area_four_structural_fan as asf

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四对角识别障碍.json"
VERIFIER = ROOT / "测试" / "只读面积四对角识别障碍验证.py"
HASH = "83fa44c33ef2bf57b53c0f73b98b4f81f17e6e5c3e0363f674bd79ea3b5e6fb3"
TARGET_HASH = "ec4c581946d2b0e686b7f9cc26871c3bfb846c12f7d3709111f99cfbe897cbee"
OLD108 = ROOT / "见证" / "行运动" / "面积四源递归提升.json"
OLD108_HASH = "ded207ed02e6d4c59347c4a52de487341f9ae24663b06692031d19e3664283af"
OLD111 = ROOT / "见证" / "行运动" / "面积四结构三层扇.json"
OLD111_HASH = "95d67462be41f61fc3bbe81f5d6531b2df215922920113624c01d9ebda2fe1cc"
OLD116 = ROOT / "见证" / "行运动" / "面积四对角提升强制性.json"
OLD116_HASH = "5f52f50dbd2e1c1bc0d36a778d24ae5254f923cec0809211b902f3e6f7a47770"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_diagonal_identifiability", *args]
    return subprocess.run(command, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def run_replay(optimized: bool = False) -> subprocess.CompletedProcess:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += [str(VERIFIER), "--witness", str(WITNESS), "--sha256", HASH]
    return subprocess.run(command, cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


class Round117Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = adi.build_analysis()

    def test_01_hash_isolation_negative_metadata_and_old_witnesses(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 394404)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "C002_applied_to_diagonal_residual_exponents",
                    "actual_layer_assignment_identified",
                    "actual_vertical_layer_stability_proved",
                    "actual_individual_target_exponents_proved",
                    "stable_three_fan_rule_proved_for_actual_targets",
                    "Z_n_equals_one_proved", "C002_proved",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for key in ("symmetric_group_nonidentifiability_proved",
                    "exact_fixed_order_orbit_counts_proved", "anchor_fixed_orbit_counts_proved",
                    "individual_recursive_j4_lift_preserved_by_modified_assignment",
                    "persistent_one_transition_alternatives_proved",
                    "C002_high_source_data_left_unchanged"):
            self.assertTrue(metadata[key], key)
        for path, expected in ((OLD108, OLD108_HASH), (OLD111, OLD111_HASH),
                               (OLD116, OLD116_HASH)):
            self.assertEqual(digest(path), expected)

    def test_02_assignment_bijections_and_closed_label_formulas(self) -> None:
        for n in range(3, 101):
            canonical = adi.canonical_assignment(n)
            self.assertEqual(canonical, tuple(range(1, n - 1)))
            self.assertEqual(adi.reversed_assignment(n), tuple(range(n - 2, 0, -1)))
            for anchored in (False, True):
                layers = adi.persistent_assignment(n, anchored=anchored)
                adi.validate_assignment(n, layers, anchored=anchored)
                for r in range(3, n + 1):
                    k = adi.row_layer(n, layers, r)
                    s = adi.layer_exponent(n, k)
                    self.assertEqual(s, n * n - 2 * n - 2 * (k - 1))
                    self.assertEqual(adi.layer_defect(n, k), n + k - 3)
                    self.assertEqual((n * n - 4 - s) // 2, n + k - 3)
                    self.assertEqual(adi.symmetric_source_size(n, k), n * n - s)

    def test_03_polynomial_invariance_and_C002_support_separation(self) -> None:
        for n in range(3, 101):
            canonical = adi.diagonal_polynomial(n, adi.canonical_assignment(n))
            high = adi.high_source_polynomial(n)
            self.assertEqual(max(canonical), n * n - 2 * n)
            self.assertEqual(min(high), n * n - 2 * n + 2)
            self.assertTrue(set(canonical).isdisjoint(high))
            self.assertEqual(sum(high.values()), adi.afl.source_count(n))
            for layers in (adi.reversed_assignment(n),
                           adi.persistent_assignment(n, anchored=False),
                           adi.persistent_assignment(n, anchored=True)):
                self.assertEqual(adi.diagonal_polynomial(n, layers), canonical)
                self.assertEqual(adi.fan_polynomial(n, layers),
                                 adi.fan_polynomial(n, adi.canonical_assignment(n)))

    def test_04_exhaustive_symmetric_group_and_exact_orbit_counts(self) -> None:
        certificate = self.rebuilt["exhaustive_group_replay"]
        self.assertEqual(certificate["all_permutations_checked"], 5913)
        self.assertEqual(certificate["anchor_fixed_permutations_checked"], 874)
        for row in certificate["orders"]:
            n = row["n"]
            self.assertEqual(row["permutations_exhaustively_checked"],
                             adi.math.factorial(n - 2))
            self.assertEqual(row["anchor_fixed_permutations_exhaustively_checked"],
                             adi.math.factorial(n - 3))
            self.assertEqual(row["noncanonical_permutations"], adi.math.factorial(n - 2) - 1)
        products = self.rebuilt["through_order_nine_assignment_sequences"]
        self.assertEqual(products["without_anchor_constraint"], 125411328000)
        self.assertEqual(products["with_adjacent_anchor_fixed"], 24883200)

    def test_05_order_four_minimal_unanchored_counterexample(self) -> None:
        certificate = adi.minimal_counterexample(anchored=False)
        self.assertEqual(certificate["first_nontrivial_order"], 4)
        self.assertEqual([row["r"] for row in certificate["rows"]], [3, 4])
        first, second = certificate["rows"]
        self.assertEqual(first["path_word"], "NNNEENEE")
        self.assertEqual(second["path_word"], "NNNEEENN")
        self.assertEqual((first["canonical"]["exponent"], first["alternative"]["exponent"]), (8, 6))
        self.assertEqual((second["canonical"]["exponent"], second["alternative"]["exponent"]), (6, 8))
        self.assertEqual(certificate["canonical_diagonal_terms"], [[8, 1], [6, 1]])
        self.assertEqual(certificate["alternative_diagonal_terms"], [[8, 1], [6, 1]])
        self.assertFalse(certificate["saved_aggregate_coefficients_can_distinguish_these_rows"])

    def test_06_order_five_minimal_anchor_fixed_counterexample(self) -> None:
        certificate = adi.minimal_counterexample(anchored=True)
        self.assertEqual(certificate["first_nontrivial_order"], 5)
        rows = certificate["rows"]
        self.assertEqual([row["r"] for row in rows], [3, 4, 5])
        self.assertEqual(rows[0]["canonical"], rows[0]["alternative"])
        self.assertEqual((rows[1]["canonical"]["exponent"], rows[1]["alternative"]["exponent"]),
                         (13, 11))
        self.assertEqual((rows[2]["canonical"]["exponent"], rows[2]["alternative"]["exponent"]),
                         (11, 13))
        self.assertEqual(rows[1]["path_word"], "NNNEEENNEE")
        self.assertEqual(rows[2]["path_word"], "NNNEEENENN")
        self.assertEqual(certificate["canonical_diagonal_terms"],
                         certificate["alternative_diagonal_terms"])

    def test_07_persistent_models_have_exactly_one_failed_vertical_step(self) -> None:
        certificates = self.rebuilt["persistent_alternatives"]
        self.assertEqual([row["failed_vertical_transitions"] for row in certificates], [1, 1])
        self.assertEqual([row["fixed_row_transitions_checked"] for row in certificates], [4753, 4753])
        first, second = [row["unique_failure"] for row in certificates]
        self.assertEqual((first["from_order"], first["fixed_row"]), (3, 3))
        self.assertEqual((first["before_exponent"], first["after_exponent"]), (3, 6))
        self.assertEqual((first["actual_exponent_increment"], first["canonical_exponent_increment"]),
                         (3, 5))
        self.assertEqual((second["from_order"], second["fixed_row"]), (4, 4))
        self.assertEqual((second["before_exponent"], second["after_exponent"]), (6, 11))
        self.assertEqual((second["actual_exponent_increment"], second["canonical_exponent_increment"]),
                         (5, 7))
        for failure in (first, second):
            self.assertEqual(failure["before_path_word"] + "EE", failure["after_path_word"])
            self.assertTrue(failure["path_lift_still_holds"])
            self.assertEqual(failure["area_before_and_after"], 4)
        for n in range(3, 100):
            for r in range(3, n + 1):
                for anchored in (False, True):
                    before = adi.persistent_assignment(n, anchored=anchored)[r - 3]
                    after = adi.persistent_assignment(n + 1, anchored=anchored)[r - 3]
                    delta = (adi.layer_exponent(n + 1, after) - adi.layer_exponent(n, before))
                    self.assertEqual(delta, 2 * n - 1 - 2 * (after - before))

    def test_08_recursive_j4_descendants_keep_individual_lift(self) -> None:
        certificate = self.rebuilt["recursive_descendant_certificate"]
        self.assertEqual(certificate["diagonal_origin_recursive_lifts_checked"], 770)
        self.assertEqual(certificate["descendant_orders_through"], 16)
        self.assertTrue(certificate["all_diagonal_origin_recursive_j4_descendants_preserve_individual_lift"])
        for n in range(3, 13):
            for r in range(3, n + 1):
                target = asf.j2_target(n, r)
                lifted = (2 * n + 1,) + target
                self.assertEqual(sum(lifted), (n + 1) ** 2 - 4)
                self.assertEqual(adi.tdf.tail_deficit_record(n + 1, lifted)["tail_deficit"], 4)

    def test_09_separate_saved_target_audit_cannot_distinguish_alternatives(self) -> None:
        audit = adi.saved_target_audit()
        self.assertEqual(audit["orders_checked"], [3, 9])
        self.assertEqual(audit["target_file_sha256"], TARGET_HASH)
        self.assertTrue(audit["target_file_read"])
        self.assertTrue(audit["target_used_only_for_separate_finite_audit"])
        self.assertTrue(audit["audit_does_not_identify_actual_path_exponents"])
        expected = [[1], [1, 2], [1, 2, 3], [1, 2, 3, 4],
                    [1, 2, 3, 4, 6], [1, 2, 3, 4, 6, 7], [1, 2, 3, 4, 6, 7, 9]]
        self.assertEqual([row["stable_saved_U_coefficients"] for row in audit["orders"]], expected)
        self.assertTrue(all(row["both_persistent_alternatives_reproduce_P_H_E_U"]
                            for row in audit["orders"]))
        self.assertTrue(all(not row["individual_row_assignment_confirmed"]
                            for row in audit["orders"]))

    def test_10_deterministic_rebuild_and_target_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "rebuilt.json"
            result = run_module("--output", str(output))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(output.read_bytes(), WITNESS.read_bytes())
            self.assertEqual(adi.verify_witness(output)["exhaustive_permutations_checked"], 5913)
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with mock.patch.object(research, "load_targets", side_effect=AssertionError("target read")), \
             mock.patch.object(aro, "saved_polynomials", side_effect=AssertionError("target audit")):
            after = json.dumps(adi.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)

    def test_11_tamper_overwrite_optimization_and_independent_replay(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["exhaustive_permutations_checked"] = 5914
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(adi.VerificationError):
                adi.verify_witness(bad)
        refused = run_module("--output", str(WITNESS))
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("refusing to overwrite", refused.stderr)
        optimized = run_module("--verify", str(WITNESS), optimized=True)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        for mode in (False, True):
            result = run_replay(mode)
            self.assertEqual(result.returncode, 0, result.stderr)
            output = json.loads(result.stdout)
            self.assertEqual(output["sha256"], HASH)
            self.assertTrue(output["byte_identical"])
            self.assertFalse(output["project_module_imported"])
            self.assertFalse(output["target_file_read"])
        self.assertEqual(digest(WITNESS), HASH)

    def test_12_invalid_inputs_explicit_checks_and_no_assert(self) -> None:
        calls = (lambda: adi.validate_order(2), lambda: adi.layer_exponent(3, 0),
                 lambda: adi.layer_defect(3, 2), lambda: adi.symmetric_source_size(3, 0),
                 lambda: adi.canonical_assignment(2),
                 lambda: adi.validate_assignment(4, (1, 1)),
                 lambda: adi.validate_assignment(4, (2, 1), anchored=True),
                 lambda: adi.row_layer(4, (1, 2), 2),
                 lambda: adi.diagonal_polynomial(4, (1, 1)),
                 lambda: adi.high_source_polynomial(2), lambda: adi.fan_polynomial(3, (2,)),
                 lambda: adi.persistent_assignment(2, anchored=False),
                 lambda: adi.saved_target_audit(ROOT / "不存在的目标.json"))
        for call in calls:
            with self.assertRaises(adi.VerificationError):
                call()
        for path in (ROOT / "src" / "typeb" / "rowmotion" /
                     "area_four_diagonal_identifiability.py", VERIFIER):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)), path)
        source = (ROOT / "src" / "typeb" / "rowmotion" /
                  "area_four_diagonal_identifiability.py").read_text(encoding="utf-8")
        self.assertNotIn("milp(", source)

    def test_13_documentation_registration_navigation_and_boundaries(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四对角识别障碍.md").read_text(encoding="utf-8")
        for phrase in ("定理123.1", "定理123.2", "定理123.3", "5913", "874",
                       "125411328000", "24883200", "NNNEENEE", "NNNEEENNEE",
                       "聚合", "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第117轮-2026-12-03.md").read_text(encoding="utf-8")
        self.assertIn(HASH, log)
        self.assertIn("一次", log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 128", registry)
        self.assertIn("id: T140", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("117", (ROOT / relative).read_text(encoding="utf-8"), relative)
        summary = self.rebuilt["summary"]
        self.assertFalse(summary["actual_target_assignment_identified"])
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["original_problem_solved"])
        for path, expected in ((OLD108, OLD108_HASH), (OLD111, OLD111_HASH),
                               (OLD116, OLD116_HASH)):
            self.assertEqual(digest(path), expected)


if __name__ == "__main__":
    unittest.main()
