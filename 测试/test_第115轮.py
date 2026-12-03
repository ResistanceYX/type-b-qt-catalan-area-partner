#!/usr/bin/env python3
from __future__ import annotations

import hashlib
import json
import math
import os
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from typeb.rowmotion import area_four_cohort_deadline as acd
from typeb.rowmotion import area_four_deep_birth_barrier as adb
from typeb.rowmotion import area_four_full_assignment_backlog as afb
from typeb.rowmotion import area_four_type_deadline_barrier as atd

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四类型分层截止障碍.json"
VERIFIER = ROOT / "测试" / "只读面积四类型分层截止障碍验证.py"
HASH = "5830b4156356400d9e84bdf48b7428509add734bd1c2d009eafdd124623bf87c"
OLD114 = ROOT / "见证" / "行运动" / "面积四资格截止加速.json"
OLD114_HASH = "0f90196329e4d989e2cf8a6e3343c0b1f63376ed217820b166c94c4593848c27"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_type_deadline_barrier", *args]
    return subprocess.run(command, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


class Round115Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = atd.build_analysis()
        cls.max_layer = atd.j_simple_deadline(atd.MAX_COHORT)
        cls.assignment = atd.j_simple_oldest_assignment(cls.max_layer)
        cls.locations = atd.j_simple_locations(cls.assignment)

    def test_01_hash_isolation_metadata_and_old114(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 42783)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "actual_target_assignment_identified",
                    "actual_individual_target_exponents_proved",
                    "stable_three_fan_rule_proved", "Z_n_equals_one_proved",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for key in ("j_simple_full_assignment_constructed",
                    "j_simple_pointwise_optimal_deadline_proved",
                    "j_simple_unrestricted_deadline_dichotomy_proved",
                    "j_simple_deadline_optimality_obstruction_proved",
                    "pair_acceleration_within_j_simple_proved"):
            self.assertTrue(metadata[key], key)
        self.assertEqual(digest(OLD114), OLD114_HASH)

    def test_02_pair_quota_eligibility_and_backlog_formulas(self) -> None:
        for k in range(1, 101):
            self.assertEqual(atd.pair_eligible_count(k), math.comb(k, 3))
            self.assertEqual(atd.pair_cumulative_quota(k), math.comb(k - 1, 2))
            self.assertEqual(atd.pair_backlog_count(k), math.comb(k - 1, 3))
            self.assertEqual(atd.pair_eligible_count(k) -
                             atd.pair_cumulative_quota(k), atd.pair_backlog_count(k))
        self.assertEqual([atd.pair_backlog_count(k) for k in range(1, 9)],
                         [0, 0, 0, 1, 4, 10, 20, 35])

    def test_03_pair_and_j_simple_deadlines(self) -> None:
        expected_B = [1, 1, 3, 5, 6, 8, 10, 13, 15, 17, 20, 23, 26, 29]
        expected_U = [2, 3, 4, 5, 6, 8, 10, 13, 15, 17, 20, 23, 26, 29]
        self.assertEqual([atd.pair_deadline(x) for x in range(1, 15)], expected_B)
        self.assertEqual([atd.j_simple_deadline(x) for x in range(1, 15)], expected_U)
        for x in range(1, 101):
            B = atd.pair_deadline(x)
            need = math.comb(x, 3)
            self.assertGreaterEqual(atd.pair_cumulative_quota(B), need)
            if B > 1:
                self.assertLess(atd.pair_cumulative_quota(B - 1), need)
            self.assertEqual(atd.j_simple_deadline(x), max(x + 1, B))
        self.assertEqual(atd.j_simple_deadline(50), 200)

    def test_04_exact_dichotomy_slack_criterion_and_first_obstruction(self) -> None:
        rows = self.rebuilt["cohort_deadlines"]
        for x in range(1, 101):
            L, U = acd.deadline_layer(x), atd.j_simple_deadline(x)
            H, D = atd.deadline_slack(x), atd.type_margin(x)
            self.assertIn(U - L, (0, 1))
            self.assertEqual(U == L, H >= D)
            self.assertEqual(atd.deadline_gap(x), U - L)
            self.assertEqual(H, math.comb(L, 2) - acd.eligible_count(x))
            self.assertEqual(D, L - x - 1)
        self.assertTrue(all(row["gap_U_minus_L"] == 0 for row in rows[:7]))
        first = rows[7]
        self.assertEqual((first["unrestricted_deadline_L_x"],
                          first["j_simple_lower_bound_U_x"],
                          first["pair_capacity_through_unrestricted_deadline"],
                          first["eligible_pair_count_C_x_3"],
                          first["unrestricted_deadline_slack_H_x"],
                          first["j_simple_type_margin_D_x"]), (12, 13, 55, 56, 2, 3))
        failures = [row["cohort_x"] for row in rows if row["gap_U_minus_L"] == 1]
        self.assertEqual(len(failures), 27)
        self.assertEqual(failures[0], 8)
        self.assertFalse(self.rebuilt["coverage_summary"][
            "j_simple_and_cohort_deadline_optimal_compatible"])

    def test_05_type_oldest_full_coverage_type_quotas_and_unit_j_delay(self) -> None:
        self.assertEqual(len(self.assignment), 200)
        self.assertEqual(len(self.locations), 19900)
        self.assertEqual(self.assignment[0], [])
        for k, row in enumerate(self.assignment[1:], 2):
            self.assertEqual(len(row), k - 1)
            self.assertEqual(sum(base[0] == "j1" for base in row), 1)
            self.assertEqual(sum(base[0] == "pair" for base in row), k - 2)
            self.assertTrue(all(afb.minimum_layer(base) <= k for base in row))
        for b in range(2, 52):
            self.assertEqual(self.locations[afb.j1(b)], b)
            self.assertEqual(self.locations[afb.j1(b)] - afb.minimum_layer(afb.j1(b)), 1)
        eligible = set(afb.eligible_bases(50))
        self.assertEqual(len(eligible), 19650)
        self.assertTrue(eligible <= set(self.locations))

    def test_06_type_oldest_pointwise_completions(self) -> None:
        for x in range(1, 51):
            B, U = atd.pair_deadline(x), atd.j_simple_deadline(x)
            completion = atd.completion_layers(self.locations, x)
            self.assertEqual(completion["j_completion"], x + 1)
            self.assertEqual(completion["pair_completion"], B if x >= 3 else 0)
            self.assertEqual(completion["overall_completion"], U)
            row = self.rebuilt["cohort_deadlines"][x - 1]
            self.assertEqual(row["type_oldest_overall_completion"], U)
            self.assertEqual(row["j_simple_lower_bound_U_x"], U)

    def test_07_stable_census_direct_membership_and_deep_lifts(self) -> None:
        census = self.rebuilt["stable_census"]
        self.assertEqual([row["n"] for row in census], list(range(3, 25)))
        self.assertEqual(sum(row["direct_deep_membership_checked"] for row in census), 10)
        for n in range(3, 13):
            targets = [afb.base_target(n, base) for k in range(1, n - 1)
                       for base in self.assignment[k - 1]]
            self.assertEqual(len(targets), math.comb(n - 2, 2))
            self.assertEqual(len(set(targets)), len(targets))
            self.assertTrue(set(targets) <= afb.direct_deep_targets(n))
        for n in range(3, 15):
            for k in range(1, n - 1):
                for base in self.assignment[k - 1]:
                    self.assertEqual(afb.base_target(n + 1, base),
                                     adb.deep_lift(n, afb.base_target(n, base)))

    def test_08_low_order_targets_and_round114_comparison(self) -> None:
        certificate = self.rebuilt["target_certificate"]
        rows = certificate["early_type_oldest_targets"]
        self.assertEqual([row["targets"] for row in rows], [
            [[6, 5, 1]],
            [[8, 7, 3, 2, 1], [8, 7, 4, 2]],
            [[10, 9, 5, 4, 3, 1], [10, 9, 6, 4, 2, 1], [10, 9, 6, 4, 3]],
        ])
        self.assertEqual([row["conditional_second_exponent"] for row in rows], [6, 11, 18])
        self.assertEqual([row["conditional_size_defect"] for row in rows], [3, 5, 7])
        self.assertTrue(certificate["order_5_layer_3_matches_round114_within_cohort_swap"])
        self.assertTrue(certificate["order_6_layer_4_differs_from_both_round114_assignments"])
        self.assertFalse(certificate["round114_oldest_first_is_j_simple"])
        self.assertFalse(certificate["round114_within_cohort_swap_is_j_simple"])
        self.assertFalse(certificate["early_type_choice_extends_to_deadline_optimal_j_simple_assignment"])
        self.assertFalse(certificate["actual_target_choice_proved"])

    def test_09_growth_and_pair_bound_counterexamples(self) -> None:
        growth = self.rebuilt["growth_certificate"]
        self.assertEqual(growth["pair_deadline_squared_asymptotic"], "B(x)^2/x^3 -> 1/3")
        self.assertEqual(growth["j_simple_deadline_squared_asymptotic"], "U(x)^2/x^3 -> 1/3")
        self.assertFalse(growth["asymptotic_proof_depends_on_finite_samples"])
        for row in growth["samples"]:
            x, B, U = row["x"], row["B_x"], row["U_x"]
            self.assertEqual(row["B_squared_over_x_cubed"], str(Fraction(B * B, x ** 3)))
            self.assertEqual(row["U_squared_over_x_cubed"], str(Fraction(U * U, x ** 3)))
        examples = {(row["bound_kind"], row["constant_C"]): row
                    for row in growth["finite_pair_bound_counterexamples"]}
        self.assertEqual((examples["additive", 4]["first_x_in_certified_range"],
                          examples["additive", 4]["B_x"]), (8, 13))
        self.assertEqual((examples["multiplicative", 2]["first_x_in_certified_range"],
                          examples["multiplicative", 2]["B_x"]), (14, 29))
        for row in examples.values():
            self.assertGreater(row["B_x"], row["comparison_rhs"])
        self.assertFalse(growth["uniform_additive_pair_delay_bound_exists_within_j_simple"])
        self.assertFalse(growth["uniform_linear_pair_layer_bound_exists_within_j_simple"])

    def test_10_tamper_overwrite_optimization_and_independent_replay(self) -> None:
        summary = atd.verify_witness(WITNESS)
        self.assertEqual(summary["first_j_simple_deadline_obstruction_cohort"], 8)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["j_simple_deadline_at_first_obstruction"] = 12
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(atd.VerificationError):
                atd.verify_witness(bad)
            independent_bad = subprocess.run(
                [sys.executable, str(VERIFIER), "--witness", str(bad)], cwd=ROOT,
                text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            self.assertNotEqual(independent_bad.returncode, 0)
            self.assertIn("witness hash mismatch", independent_bad.stderr)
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
        self.assertEqual(output["bytes"], 42783)
        self.assertTrue(output["full_witness_reconstructed"])
        self.assertTrue(output["byte_identical_reconstruction"])
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])
        self.assertFalse(output["solver_used"])

    def test_11_temporary_rebuild_is_byte_identical(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "重建.json"
            result = run_module("--output", str(output))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), self.raw_text)
            self.assertEqual(digest(output), HASH)
            second = run_module("--output", str(output))
            self.assertNotEqual(second.returncode, 0)
            self.assertIn("refusing to overwrite", second.stderr)
        self.assertEqual(digest(WITNESS), HASH)

    def test_12_deterministic_schema_summary_and_theorem_flags(self) -> None:
        self.assertEqual(self.raw["generation"]["cohorts"], [1, 50])
        self.assertEqual(self.raw["generation"]["finite_assignment_layers"], [1, 200])
        self.assertEqual(self.raw["generation"]["stable_census_orders"], [3, 24])
        self.assertEqual(self.raw["generation"]["direct_target_orders"], [3, 12])
        summary = self.raw["summary"]
        self.assertEqual(summary["maximum_unrestricted_deadline"], 199)
        self.assertEqual(summary["maximum_j_simple_deadline"], 200)
        self.assertEqual(summary["selected_bases_in_finite_assignment"], 19900)
        self.assertEqual(summary["pair_capacity_deficit_at_first_obstruction"], 1)
        self.assertEqual(summary["cohorts_with_one_layer_penalty_through_50"], 27)
        flags = self.raw["arbitrary_order_theorems"]
        for key in ("type_oldest_is_a_full_j_simple_assignment",
                    "every_j_simple_assignment_has_completion_at_least_U_x",
                    "type_oldest_attains_U_x_for_every_x",
                    "U_x_is_L_x_or_L_x_plus_one",
                    "no_j_simple_assignment_is_cohort_deadline_optimal",
                    "first_strict_cohort_is_x_8"):
            self.assertTrue(flags[key], key)
        self.assertFalse(flags["j_simplicity_is_implied_by_actual_path_geometry"])
        self.assertFalse(flags["type_oldest_determines_actual_target_rule"])

    def test_13_documentation_registration_navigation_and_invalid_inputs(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四类型分层截止障碍.md").read_text(encoding="utf-8")
        for phrase in ("定理121.1", "定理121.2", "定理121.3", "定理121.4",
                       "定理121.5", "类型最老优先", "精确二分律", "55<56",
                       "(8,7,4,2)", "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第115轮-2026-12-03.md").read_text(encoding="utf-8")
        self.assertIn(HASH, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 115", registry)
        self.assertIn("id: T138", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("115", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for call in (lambda: atd.pair_eligible_count(0),
                     lambda: atd.pair_cumulative_quota(0),
                     lambda: atd.pair_backlog_count(0),
                     lambda: atd.pair_deadline(0),
                     lambda: atd.j_simple_oldest_assignment(2),
                     lambda: atd.completion_layers({}, 1)):
            with self.assertRaises(atd.VerificationError):
                call()
        malformed = [list(layer) for layer in self.assignment[:4]]
        malformed[2] = [afb.j1(3), afb.j1(4)]
        with self.assertRaises(atd.VerificationError):
            atd.j_simple_locations(malformed)
        self.assertFalse(self.raw["summary"]["actual_target_assignment_identified"])
        self.assertFalse(self.raw["summary"]["natural_area_partner_constructed"])
        self.assertFalse(self.raw["summary"]["original_problem_solved"])


if __name__ == "__main__":
    unittest.main()
