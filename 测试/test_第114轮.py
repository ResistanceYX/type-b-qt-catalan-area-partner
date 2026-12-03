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

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四资格截止加速.json"
VERIFIER = ROOT / "测试" / "只读面积四资格截止加速验证.py"
HASH = "0f90196329e4d989e2cf8a6e3343c0b1f63376ed217820b166c94c4593848c27"
OLD113 = ROOT / "见证" / "行运动" / "面积四全覆盖分配积压.json"
OLD113_HASH = "c28fa4e6947c38fae897b057885720c02d2c6c9f5ee1cadcac42a6d5ca34fdc7"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_cohort_deadline", *args]
    return subprocess.run(command, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


class Round114Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = acd.build_analysis()
        cls.max_layer = acd.deadline_layer(acd.MAX_COHORT)
        cls.oldest = afb.oldest_first_assignment(cls.max_layer)
        cls.within = acd.within_cohort_swap_assignment(cls.oldest)
        cls.cross = acd.cross_cohort_swap_assignment(cls.oldest)

    def test_01_hash_isolation_metadata_and_old113(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 39777)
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
        for key in ("universal_cohort_deadline_proved",
                    "oldest_first_pointwise_deadline_optimal_proved",
                    "forced_superlinear_acceleration_proved",
                    "within_cohort_permutation_freedom_proved",
                    "second_deadline_optimal_assignment_constructed"):
            self.assertTrue(metadata[key], key)
        self.assertEqual(digest(OLD113), OLD113_HASH)

    def test_02_deadline_radical_quota_and_forced_waiting_formulas(self) -> None:
        self.assertEqual([acd.deadline_layer(x) for x in range(1, 11)],
                         [2, 3, 4, 5, 6, 8, 10, 12, 15, 17])
        for x in range(1, 101):
            E = acd.eligible_count(x)
            L = acd.deadline_layer(x)
            self.assertEqual(E, x + math.comb(x, 3))
            self.assertEqual(acd.radical_deadline_layer(x), L)
            self.assertLess(afb.cumulative_quota(L - 1), E)
            self.assertGreaterEqual(afb.cumulative_quota(L), E)
            if L > 1:
                self.assertLess(afb.cumulative_quota(L - 1), E)
            S = acd.forced_waiting_count(x)
            self.assertEqual(S, E - afb.cumulative_quota(L - 1))
            self.assertGreater(S, 0)
            self.assertLessEqual(S, E)
        self.assertEqual(acd.deadline_layer(50), 199)
        self.assertEqual(acd.eligible_count(50), 19650)
        self.assertEqual(acd.forced_waiting_count(50), 147)

    def test_03_all_cohort_completions_and_cross_swap_failure(self) -> None:
        rows = self.rebuilt["cohort_deadlines"]
        self.assertEqual(len(rows), 50)
        for x in range(1, 51):
            L = acd.deadline_layer(x)
            for assignment in (self.oldest, self.within):
                locations = acd.assignment_locations(assignment)
                self.assertEqual(acd.completion_layer(locations, x), L)
            cross_locations = acd.assignment_locations(self.cross)
            expected = 3 if x == 1 else L
            self.assertEqual(acd.completion_layer(cross_locations, x), expected)
            row = rows[x - 1]
            self.assertEqual(row["oldest_first_completion"], L)
            self.assertEqual(row["within_cohort_swap_completion"], L)
            self.assertEqual(row["cross_cohort_swap_completion"], expected)
            self.assertEqual(row["cross_cohort_swap_is_optimal"], x != 1)
        summary = self.rebuilt["coverage_summary"]
        self.assertEqual(summary["cross_cohort_swap_first_optimality_failure"], 1)
        self.assertEqual(summary["selected_bases_in_each_finite_assignment"], 19701)

    def test_04_growth_certificate_and_exact_rational_samples(self) -> None:
        growth = self.rebuilt["growth_certificate"]
        self.assertEqual(growth["equivalent_squared_limit"], "L(x)^2/x^3 -> 1/3")
        self.assertFalse(growth["asymptotic_proof_depends_on_finite_samples"])
        for row in growth["samples"]:
            x, L = row["x"], row["L_x"]
            ratio = Fraction(L * L, x ** 3)
            self.assertEqual(row["L_x_squared_over_x_cubed"], str(ratio))
            self.assertEqual(row["L_x_squared_over_x_cubed_float_for_display_only"],
                             float(ratio))
        examples = {(row["bound_kind"], row["constant_C"]): row
                    for row in growth["finite_bound_counterexamples"]}
        self.assertEqual((examples["additive", 4]["first_x_in_certified_range"],
                          examples["additive", 4]["L_x"]), (9, 15))
        self.assertEqual((examples["multiplicative", 2]["first_x_in_certified_range"],
                          examples["multiplicative", 2]["L_x"]), (15, 32))
        for row in examples.values():
            self.assertGreater(row["L_x"], row["comparison_rhs"])
        self.assertFalse(growth["uniform_additive_delay_bound_exists_for_any_full_assignment"])
        self.assertFalse(growth[
            "uniform_linear_in_earliest_layer_bound_exists_for_any_full_assignment"])

    def test_05_three_assignment_samples_and_swap_coordinates(self) -> None:
        j2, j3, j4, j5 = (afb.j1(value) for value in (2, 3, 4, 5))
        p3, p4 = afb.pair(3, 2, 3), afb.pair(4, 2, 3)
        self.assertEqual(self.oldest[1], [j2])
        self.assertEqual(self.cross[1], [j3])
        self.assertEqual(self.cross[2], [j2, j4])
        self.assertEqual(self.oldest[2], [j3, j4])
        self.assertEqual(self.oldest[3], [p3, j5, p4])
        self.assertEqual(self.within[2], [j3, p3])
        self.assertEqual(self.within[3], [j4, j5, p4])
        self.assertEqual(self.oldest[4:], self.within[4:])
        self.assertEqual(self.oldest[3:], self.cross[3:])
        self.assertEqual(afb.minimum_layer(j4), afb.minimum_layer(p3))
        self.assertNotEqual(afb.minimum_layer(j2), afb.minimum_layer(j3))

    def test_06_quotas_full_coverage_and_identical_base_unions(self) -> None:
        locations = [acd.assignment_locations(assignment)
                     for assignment in (self.oldest, self.within, self.cross)]
        self.assertEqual([len(place) for place in locations], [19701] * 3)
        self.assertEqual(set(locations[0]), set(locations[1]))
        self.assertEqual(set(locations[0]), set(locations[2]))
        eligible = set(afb.eligible_bases(50))
        self.assertEqual(len(eligible), 19650)
        for place in locations:
            self.assertTrue(eligible <= set(place))
        for assignment in (self.oldest, self.within, self.cross):
            for k, layer in enumerate(assignment, 1):
                self.assertEqual(len(layer), k - 1)
                self.assertTrue(all(afb.minimum_layer(base) <= k for base in layer))

    def test_07_stable_census_direct_membership_and_deep_lifts(self) -> None:
        census = self.rebuilt["stable_census_shared_counts"]
        self.assertEqual([row["n"] for row in census], list(range(3, 25)))
        self.assertEqual(sum(row["direct_deep_membership_checked_for_all_three"]
                             for row in census), 10)
        for n in range(3, 13):
            deep = afb.direct_deep_targets(n)
            for assignment in (self.oldest, self.within, self.cross):
                targets = [afb.base_target(n, base) for k in range(1, n - 1)
                           for base in assignment[k - 1]]
                self.assertEqual(len(targets), math.comb(n - 2, 2))
                self.assertEqual(len(set(targets)), len(targets))
                self.assertTrue(set(targets) <= deep)
        for assignment in (self.oldest, self.within, self.cross):
            for n in range(3, 15):
                for k in range(1, n - 1):
                    for base in assignment[k - 1]:
                        self.assertEqual(afb.base_target(n + 1, base),
                                         adb.deep_lift(n, afb.base_target(n, base)))

    def test_08_order_four_deadline_optimality_filter(self) -> None:
        certificate = self.rebuilt["target_alternatives"]["order_4"]
        rows = certificate["alternatives"]
        self.assertEqual([row["target"] for row in rows],
                         [[6, 5, 1], [6, 5, 1], [6, 3, 2, 1]])
        self.assertEqual([row["cohort_deadline_optimal"] for row in rows],
                         [True, True, False])
        self.assertTrue(all(row["conditional_second_exponent"] == 6 for row in rows))
        self.assertTrue(all(row["conditional_size_defect"] == 3 for row in rows))
        self.assertEqual(certificate["deadline_optimal_rules_conditionally_select"], [6, 5, 1])
        self.assertFalse(certificate["actual_target_choice_proved"])
        self.assertEqual(afb.direct_deep_targets(4), {(6, 5, 1), (6, 3, 2, 1)})

    def test_09_order_five_optimal_nonuniqueness(self) -> None:
        certificate = self.rebuilt["target_alternatives"]["order_5"]
        rows = certificate["optimal_assignment_alternatives"]
        self.assertEqual(rows[0]["targets"], [[8, 7, 3, 2, 1], [8, 5, 4, 3, 1]])
        self.assertEqual(rows[1]["targets"], [[8, 7, 3, 2, 1], [8, 7, 4, 2]])
        self.assertNotEqual(rows[0]["targets"], rows[1]["targets"])
        self.assertTrue(all(row["conditional_second_exponent"] == 11 for row in rows))
        self.assertTrue(all(row["conditional_size_defect"] == 5 for row in rows))
        deep = afb.direct_deep_targets(5)
        self.assertEqual(len(deep), 4)
        self.assertTrue({tuple(target) for row in rows for target in row["targets"]} <= deep)
        self.assertFalse(certificate["deadline_optimal_assignment_is_unique"])
        self.assertFalse(certificate["actual_target_choice_proved"])

    def test_10_within_cohort_permutation_formula_and_enumeration(self) -> None:
        rows = self.rebuilt["within_cohort_permutation_certificates"]
        self.assertEqual([row["cohort"] for row in rows], list(range(1, 11)))
        self.assertEqual([row["distinct_assignments_generated_by_within_cohort_permutations"]
                          for row in rows],
                         [1, 1, 2, 6, 21, 462, 360360, 142262120,
                          741073951800, 6055322318004960])
        self.assertEqual([row["finite_permutations_explicitly_enumerated"] for row in rows],
                         [1, 1, 2, 6, 0, 0, 0, 0, 0, 0])
        self.assertEqual(rows[2]["layer_multiplicities"],
                         [{"layer": 3, "count": 1}, {"layer": 4, "count": 1}])
        self.assertTrue(all(row["not_a_count_of_all_optimal_assignments"] for row in rows))
        for row in rows:
            product = math.prod(math.factorial(item["count"])
                                for item in row["layer_multiplicities"])
            self.assertEqual(row["distinct_assignments_generated_by_within_cohort_permutations"],
                             math.factorial(row["cohort_size"]) // product)

    def test_11_tamper_overwrite_optimization_and_independent_replay(self) -> None:
        summary = acd.verify_witness(WITNESS)
        self.assertEqual(summary["cohorts_certified"], 50)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["deadline_optimal_assignments_explicitly_constructed"] = 1
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(acd.VerificationError):
                acd.verify_witness(bad)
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
        self.assertEqual(output["bytes"], 39777)
        self.assertTrue(output["full_witness_reconstructed"])
        self.assertTrue(output["byte_identical_reconstruction"])
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])
        self.assertFalse(output["solver_used"])
        self.assertEqual(digest(WITNESS), HASH)

    def test_12_deterministic_witness_schema_and_summary(self) -> None:
        self.assertEqual(self.raw["generation"]["cohorts"], [1, 50])
        self.assertEqual(self.raw["generation"]["finite_assignment_layers"], [1, 199])
        self.assertEqual(self.raw["generation"]["stable_census_orders"], [3, 24])
        self.assertEqual(self.raw["generation"]["direct_target_orders"], [3, 12])
        self.assertEqual(self.raw["generation"]["permutation_formula_cohorts"], [1, 10])
        self.assertEqual(len(self.raw["cohort_deadlines"]), 50)
        summary = self.raw["summary"]
        self.assertEqual(summary["maximum_cohort_deadline"], 199)
        self.assertEqual(summary["eligible_bases_fully_covered_through_cohort_50"], 19650)
        self.assertEqual(summary["deadline_optimal_assignments_explicitly_constructed"], 2)
        self.assertEqual(summary["within_cohort_permutation_variants_at_cohort_10"],
                         6055322318004960)
        theorems = self.raw["arbitrary_order_theorems"]
        self.assertTrue(theorems["every_full_assignment_has_M_kappa_x_at_least_L_x"])
        self.assertTrue(theorems["oldest_first_attains_every_universal_cohort_deadline"])
        self.assertTrue(theorems["at_least_two_pointwise_deadline_optimal_full_assignments_exist"])
        self.assertFalse(theorems["deadline_optimality_determines_actual_target_rule"])

    def test_13_documentation_registration_navigation_and_invalid_inputs(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四资格截止加速.md").read_text(encoding="utf-8")
        for phrase in ("定理120.1", "定理120.2", "定理120.3", "命题120.4",
                       "定理120.5", "通用截止", "强制加速", "同 cohort",
                       "(6,5,1)", "(8,7,4,2)", "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第114轮-2026-12-03.md").read_text(encoding="utf-8")
        self.assertIn(HASH, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 115", registry)
        self.assertIn("id: T137", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("114", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for call in (lambda: acd.eligible_count(0), lambda: acd.newborn_count(0),
                     lambda: acd.deadline_layer(0), lambda: acd.radical_deadline_layer(-1),
                     lambda: acd.forced_waiting_count(0),
                     lambda: acd.cross_cohort_swap_assignment(self.oldest[:3]),
                     lambda: acd.within_cohort_swap_assignment(self.oldest[:3]),
                     lambda: acd.completion_layer({}, 1)):
            with self.assertRaises(acd.VerificationError):
                call()
        malformed = [list(layer) for layer in self.oldest[:4]]
        malformed[1] = [afb.j1(3)]
        with self.assertRaises(acd.VerificationError):
            acd.assignment_locations(malformed)
        wrong_quota = [list(layer) for layer in self.oldest[:4]]
        wrong_quota[2] = wrong_quota[2][:1]
        with self.assertRaises(acd.VerificationError):
            acd.assignment_locations(wrong_quota)
        summary = self.rebuilt["summary"]
        self.assertFalse(summary["actual_target_assignment_identified"])
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["original_problem_solved"])


if __name__ == "__main__":
    unittest.main()
