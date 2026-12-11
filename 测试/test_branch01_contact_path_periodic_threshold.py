#!/usr/bin/env python3
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import branch01_contact_path_periodic_threshold as branch

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-contact-path-periodic-threshold.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第010轮接触路径周期阈值验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_contact_path_periodic_threshold.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
EXPECTED_WITNESS_SHA256 = "f741bdfb8df928773fbfb643da94634def39e61ce517816d9e09e3713b46c2a6"
EXPECTED_MODULE_SHA256 = "b34c5c6106919d531fdabe5c5a4c7df12994143ebc7e0dbd67dec2f3cc96a23f"
EXPECTED_INDEPENDENT_SHA256 = "4564dca3370d59f4edcba6333f20bd26b6016f129d4198350f9c26370f2deb73"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND9_WITNESS_SHA256 = "0b37dea99688162f0f03f8748f49a3f29287e86b5719d41d20ab5c53610dd22c"
ROUND9_MODULE_SHA256 = "ee04dcde856a180df937c10f412c0e790f0ff3a765e3e076cae85df8c28965a8"
ROUND9_INDEPENDENT_SHA256 = "c14bd5ce7b746b4a861704e2aa6228c49c2a23d66eaf7e9d62d6d1d791436329"
ROUND8_WITNESS_SHA256 = "57547763c4e851ea9b16b2af4eaaa81a04d5df56c104374d6286bdf73b9e2592"
ROUND7_WITNESS_SHA256 = "cc451b2615e98a94ece797ba909dba0731a860948b13e1789732145f672f3b74"
ROUND6_WITNESS_SHA256 = "ce051c0b8fcd75c2a442dc9d7defb02c88dafd6c22704aad57492366ae9ecab1"
ROUND5_WITNESS_SHA256 = "d8b893afcc4e3e278be5068ee9c337d10b47566368c84bd917211d120924420d"
ROUND4_WITNESS_SHA256 = "25d60b402c7d50bb00c26f4dc9ec2f9f7daa1222623da96ed58f4ba0320b3ecd"
ROUND3_WITNESS_SHA256 = "98a0b1df2b8a7e92c7ed312f9f08cc10dad52e6276262556b14555fa9aee9d27"
ROUND2_WITNESS_SHA256 = "a738875733903e007e0d93621c54ef6ff32ecf04ab19dfdec77755baf2def3f1"
ROUND1_WITNESS_SHA256 = "aa4808eaaa175f407c369c7266379400edf40b4f9447801c7049a29db1b499f4"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round010Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_unique_witness_metadata_scope_and_claims(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(len(self.raw), 123330)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 10))
        self.assertEqual(metadata["previous_round_commit"], branch.PREVIOUS_ROUND_COMMIT)
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "root_readme_modified",
                    "main_registry_modified", "full_repository_tests_run",
                    "cloud_operations_performed", "next_round_started",
                    "pointwise_optimal_threshold_for_every_m_claimed",
                    "unrestricted_gap_three_m_classified_for_m_at_least_three",
                    "arbitrary_gap_closed_form_multiplicities_classified",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key])
        for key in ("closed_path_coefficient_formula_proved",
                    "normalized_periodic_upward_closure_proved", "half_evaluation_bound_proved",
                    "uniform_three_m_minus_one_threshold_proved",
                    "uniform_three_m_minus_two_threshold_for_m_at_least_four_proved",
                    "uniform_three_m_minus_three_threshold_for_m_at_least_eleven_proved",
                    "first_three_uniform_offset_starts_optimal"):
            self.assertTrue(metadata[key])
        self.assertEqual([row["id"] for row in self.result["arbitrary_order_theorems"]],
                         [f"B01-T{index:03d}" for index in range(50, 54)])

    def test_02_closed_path_coefficients_and_brute_covers(self) -> None:
        audit = branch.coefficient_audit()
        self.assertEqual(audit, self.result["closed_coefficient_audit"])
        self.assertEqual(audit["closed_coefficients_checked"], 1952)
        self.assertEqual(audit["brute_cover_subsets_checked"], 2044)
        for d in range(31):
            self.assertEqual(branch.closed_form_g_polynomial(d), branch.path.g_polynomial(d))
        self.assertEqual(branch.closed_form_g_polynomial(4), (0, 0, 1, 6, 5, 1))
        self.assertEqual(branch.path_coefficient(9, 5), 6)
        self.assertEqual(branch.path_coefficient(9, 9), 10)

    def test_03_half_evaluation_bound_and_zero_base(self) -> None:
        audit = branch.half_evaluation_audit()
        self.assertEqual(audit, self.result["half_evaluation_audit"])
        self.assertEqual(branch.half_g_value(0), Fraction(3, 2))
        self.assertEqual(branch.half_g_value(1), Fraction(5, 4))
        self.assertEqual(branch.half_g_value(2), Fraction(11, 8))
        self.assertEqual(audit["maximizing_d"], [2])
        for d in range(1, 101):
            self.assertLessEqual(2 * branch.half_g_value(d), Fraction(11, 4))

    def test_04_normalized_ratio_and_upward_closure(self) -> None:
        audit = branch.normalized_comparison_audit()
        self.assertEqual(audit, self.result["normalized_comparison_audit"])
        self.assertEqual((audit["normalized_value_checks"],
                          audit["falling_factorial_ratio_checks"],
                          audit["nonperiodic_monotonicity_checks"]), (2924, 1378, 2600))
        self.assertEqual(branch.normalized_ratio(9, 24, 3), Fraction(7, 34))
        self.assertEqual(branch.normalized_path_value(9, 24, 0), Fraction(8, 3))
        self.assertEqual(branch.normalized_path_value(9, 24, 2), Fraction(46, 17))
        for m in range(1, 16):
            threshold = branch.proved_periodic_threshold(m)
            self.assertTrue(branch.dominance_row(m, threshold)["periodic_dominates"])
            self.assertTrue(branch.dominance_row(m, threshold + 1)["periodic_strictly_dominates"])

    def test_05_analytic_certificates_and_exact_bases(self) -> None:
        audit = branch.analytic_audit()
        self.assertEqual(audit, self.result["analytic_threshold_audit"])
        self.assertEqual(audit["certificate_count"], 159)
        bases = branch.exact_base_rows()
        self.assertEqual(bases, self.result["exact_base_rows"])
        self.assertEqual(len(bases), 8)
        self.assertFalse(bases[0]["periodic_strictly_dominates"])
        self.assertTrue(all(row["periodic_strictly_dominates"] for row in bases[1:]))
        self.assertEqual((bases[-1]["periodic_value"], bases[-1]["maximum_nonperiodic_value"]),
                         (54627300, 54367170))
        for offset in range(1, 4):
            self.assertEqual(branch.analytic_certificate(4 * offset, offset)["rank"],
                             11 * offset)

    def test_06_three_thresholds_and_reduced_exact_law(self) -> None:
        for m in range(1, 61):
            expected = 3 * m - (3 if m >= 11 else 2 if m >= 4 else 1)
            self.assertEqual(branch.proved_periodic_threshold(m), expected)
            self.assertEqual(branch.reduced_exact_rank_maximum(m, expected), math.comb(expected, m))
            self.assertEqual(branch.reduced_exact_rank_maximum(m, expected + 20),
                             math.comb(expected + 20, m))
        audit = branch.reduced_law_audit()
        self.assertEqual(audit, self.result["reduced_exact_law_audit"])
        self.assertEqual((audit["all_rank_values_checked"], audit["periodic_values_checked"]),
                         (730, 147))
        thresholds = branch.threshold_audit()
        self.assertEqual(thresholds, self.result["uniform_threshold_audit"])
        self.assertEqual(thresholds["one_rank_later_strict_count"], 60)

    def test_07_first_periodic_table_is_not_pointwise_optimality_claim(self) -> None:
        table = branch.first_periodic_table()
        self.assertEqual(table, self.result["finite_first_periodic_table"])
        self.assertEqual(len(table), 40)
        by_m = {row["core_count"]: row for row in table}
        self.assertEqual(by_m[1]["first_periodic_rank_at_least_m"], 2)
        self.assertEqual(by_m[4]["first_periodic_rank_at_least_m"], 10)
        self.assertEqual(by_m[19]["first_periodic_rank_at_least_m"], 53)
        self.assertEqual(by_m[19]["proved_uniform_threshold"], 54)
        self.assertFalse(by_m[19]["uniform_threshold_is_pointwise_optimal"])
        self.assertEqual(by_m[40]["first_periodic_rank_at_least_m"], 114)

    def test_08_uniform_start_counterexamples_and_check_levels(self) -> None:
        rows = branch.counterexample_rows()
        self.assertEqual(rows, self.result["uniform_start_counterexamples"])
        first, second, third = rows
        self.assertEqual((first["actual_nonperiodic_path_value"], first["periodic_value"],
                          first["strict_excess"]), (36, 35, 1))
        self.assertTrue(first["complete_fiber_enumerated"])
        self.assertEqual((second["actual_nonperiodic_path_value"], second["periodic_value"]),
                         (1326732, 1307504))
        self.assertEqual((third["actual_nonperiodic_path_value"], third["periodic_value"],
                          third["strict_excess"]), (8469175, 8436285, 32890))
        self.assertFalse(second["complete_fiber_enumerated"])
        self.assertFalse(third["complete_fiber_enumerated"])
        self.assertEqual(third["representative_replay"]["path_d"], 2)

    def test_09_threshold_actual_word_replays(self) -> None:
        rows = branch.threshold_replays()
        self.assertEqual(rows, self.result["threshold_actual_word_replays"])
        self.assertEqual(len(rows), 12)
        for row in rows:
            self.assertFalse(row["complete_fiber_enumerated"])
            self.assertTrue(row["is_maximizing_d"])
            self.assertEqual(row["path_d"], 0)
            self.assertEqual(row["path_cover_value"], math.comb(row["rank"], row["core_count"]))

    def test_10_evidence_summary_and_scope_boundary(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["analytic_certificate_count"], 159)
        self.assertEqual(summary["exact_base_count"], 8)
        self.assertEqual(summary["counterexample_count"], 3)
        self.assertTrue(summary["small_counterexample_complete_fiber_enumerated"])
        self.assertTrue(summary["large_counterexamples_do_not_enumerate_complete_fibers"])
        self.assertTrue(summary["finite_audits_are_not_the_arbitrary_m_or_rank_proof"])
        self.assertIn("no pointwise-optimal threshold formula", self.result["scope_boundary"])
        self.assertIn("do not classify unrestricted", self.result["scope_boundary"])

    def test_11_four_end_byte_identity(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH="src")
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_contact_path_periodic_threshold"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_contact_path_periodic_threshold"],
            [sys.executable, str(INDEPENDENT)],
            [sys.executable, "-O", str(INDEPENDENT)],
        ]
        for command in commands:
            with self.subTest(command=command):
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True)
                self.assertEqual(completed.stderr, b"")
                self.assertEqual(completed.stdout, self.raw)

    def test_12_no_overwrite_tamper_rejection_and_registry(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            branch.write_new(self.result, path)
            with self.assertRaises(branch.VerificationError):
                branch.write_new(self.result, path)
            path.write_bytes(path.read_bytes() + b" ")
            with self.assertRaises(branch.VerificationError):
                branch.verify_witness(path)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 10)
        self.assertEqual(registry["snapshot"]["claim_count"], 53)
        self.assertEqual(len(registry["claims"]), 53)
        self.assertTrue(registry["snapshot"]["uniform_three_m_minus_one_threshold_asserted"])
        self.assertTrue(registry["snapshot"]["uniform_three_m_minus_one_threshold_proved"])
        self.assertFalse(registry["snapshot"]["pointwise_optimal_periodic_threshold_classified"])
        for index, claim in enumerate(registry["claims"], 1):
            self.assertEqual(claim["id"], f"B01-T{index:03d}")
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["solver_used"])
            expected = (ROUND1_WITNESS_SHA256 if index <= 8 else
                        ROUND2_WITNESS_SHA256 if index <= 15 else
                        ROUND3_WITNESS_SHA256 if index <= 21 else
                        ROUND4_WITNESS_SHA256 if index <= 27 else
                        ROUND5_WITNESS_SHA256 if index <= 33 else
                        ROUND6_WITNESS_SHA256 if index <= 37 else
                        ROUND7_WITNESS_SHA256 if index <= 41 else
                        ROUND8_WITNESS_SHA256 if index <= 45 else
                        ROUND9_WITNESS_SHA256 if index <= 49 else EXPECTED_WITNESS_SHA256)
            self.assertEqual(claim["witnesses"][0]["sha256"], expected)

    def test_13_old_frozen_identities_and_unique_witness(self) -> None:
        matches = list((ROOT / "见证" / "运输").glob("*path-periodic-threshold*.json"))
        self.assertEqual(matches, [WITNESS])
        for path, expected in [
            (ROOT / "src" / "typeb" / "transport" / "branch01_contact_path_cover_rank_law.py", ROUND9_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第009轮接触路径覆盖验证.py", ROUND9_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-contact-path-cover-rank-law.json", ROUND9_WITNESS_SHA256),
            (ROOT / "见证" / "运输" / "branch01-contact-m-h-rank-law.json", ROUND8_WITNESS_SHA256),
            (ROOT / "README.md", EXPECTED_ROOT_README_SHA256),
        ]:
            self.assertEqual(sha256(path), expected, str(path))

    def test_14_frozen_identities_documents_ast_and_no_target_solver(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        theorem = ROOT / "文档" / "分支01" / "定理" / "接触路径周期支配与统一阈值.md"
        thought = ROOT / "思维过程" / "分支01" / "第010轮-2026-12-11.md"
        self.assertTrue(theorem.is_file())
        self.assertTrue(thought.is_file())
        ast.parse(MODULE.read_text(encoding="utf-8"))
        ast.parse(INDEPENDENT.read_text(encoding="utf-8"))
        combined = MODULE.read_text(encoding="utf-8") + INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("ortools", combined)
        self.assertNotIn("data/polynomials", combined)
        self.assertNotIn("saved_target_compared\": True", combined)
        self.assertNotIn("if False", combined)
        independent = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertNotIn("open(", independent)


if __name__ == "__main__":
    unittest.main(verbosity=2)
