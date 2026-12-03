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
from pathlib import Path

from typeb.rowmotion import area_four_deep_birth_barrier as adb
from typeb.rowmotion import area_four_full_assignment_backlog as afb

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四全覆盖分配积压.json"
VERIFIER = ROOT / "测试" / "只读面积四全覆盖分配积压验证.py"
HASH = "c28fa4e6947c38fae897b057885720c02d2c6c9f5ee1cadcac42a6d5ca34fdc7"
OLD112 = ROOT / "见证" / "行运动" / "面积四深层出生障碍.json"
OLD112_HASH = "1c6241d81ebde2ccbe2a66211b0be840d981906ffab0d1a67a9902b0885e87d4"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_module(*args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command += ["-m", "typeb.rowmotion.area_four_full_assignment_backlog", *args]
    return subprocess.run(command, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


class Round113Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = afb.build_analysis()
        cls.oldest = afb.oldest_first_assignment()
        cls.swapped = afb.swapped_assignment(cls.oldest)

    def test_01_hash_isolation_metadata_and_old112(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 384691)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "round112_partial_rule_has_full_base_coverage",
                    "round112_partial_rule_admits_finite_full_coverage_patch",
                    "actual_target_assignment_identified",
                    "actual_individual_target_exponents_proved",
                    "stable_three_fan_rule_proved", "Z_n_equals_one_proved",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for key in ("full_assignment_criterion_proved", "forced_backlog_formula_proved",
                    "oldest_first_full_assignment_constructed",
                    "second_full_assignment_constructed_by_J2_J3_swap",
                    "full_assignment_nonunique"):
            self.assertTrue(metadata[key], key)
        self.assertEqual(digest(OLD112), OLD112_HASH)

    def test_02_eligibility_birth_orders_and_base_targets(self) -> None:
        for b in range(2, 31):
            base = afb.j1(b)
            self.assertEqual(afb.minimum_layer(base), b - 1)
            self.assertEqual(afb.first_deep_order(base), b + 1)
            for n in range(b + 1, b + 5):
                target = afb.base_target(n, base)
                self.assertEqual(afb.recursive_lifts(n, base), n - 1 - b)
                self.assertEqual(sum(target), n * n - 4)
                self.assertTrue(all(target[i] > target[i + 1]
                                    for i in range(len(target) - 1)))
        for b in range(3, 16):
            for i in range(2, b):
                for j in (i + 1, b):
                    if i >= j:
                        continue
                    base = afb.pair(b, i, j)
                    self.assertEqual(afb.minimum_layer(base), b)
                    self.assertEqual(afb.first_deep_order(base), b + 2)
                    for n in (b + 2, b + 3):
                        target = afb.base_target(n, base)
                        self.assertEqual(afb.recursive_lifts(n, base), n - 1 - b)
                        self.assertGreaterEqual(afb.recursive_lifts(n, base), 1)
                        self.assertEqual(sum(target), n * n - 4)

    def test_03_forced_backlog_and_candidate_formulas(self) -> None:
        expected = [1, 1, 1, 2, 5, 11, 21, 36, 57, 85]
        self.assertEqual([afb.backlog_count(k) for k in range(1, 11)], expected)
        for k in range(1, 101):
            eligible = afb.eligible_bases(k)
            newborn = afb.newborn_bases(k)
            self.assertEqual(len(eligible), k + math.comb(k, 3))
            self.assertEqual(len(newborn), 1 + math.comb(k - 1, 2))
            self.assertEqual(afb.eligible_count(k), len(eligible))
            self.assertEqual(afb.newborn_count(k), len(newborn))
            self.assertEqual(afb.cumulative_quota(k), math.comb(k, 2))
            self.assertEqual(afb.backlog_count(k),
                             k + math.comb(k, 3) - math.comb(k, 2))
            self.assertEqual(afb.backlog_count(k), k * (k * k - 6 * k + 11) // 6)
            self.assertGreater(afb.backlog_count(k), 0)
            self.assertEqual(afb.candidate_count(k),
                             afb.backlog_count(k - 1) + afb.newborn_count(k))
            self.assertEqual(afb.candidate_count(k),
                             afb.eligible_count(k) - math.comb(k - 1, 2))
            self.assertEqual(afb.candidate_count(k) - (k - 1), afb.backlog_count(k))
            self.assertTrue(all(afb.minimum_layer(base) == k for base in newborn))
            self.assertEqual(set(newborn), set(eligible) - set(afb.eligible_bases(k - 1))
                             if k > 1 else set(eligible))

    def test_04_oldest_first_order_and_first_layers(self) -> None:
        labels = [[afb.base_record(base) for base in layer]
                  for layer in self.oldest[:5]]
        kinds = [[(row["kind"], row["base_order"], row["pair_i"], row["pair_j"])
                  for row in layer] for layer in labels]
        self.assertEqual(kinds[0], [])
        self.assertEqual(kinds[1], [("j1", 2, None, None)])
        self.assertEqual(kinds[2], [("j1", 3, None, None), ("j1", 4, None, None)])
        self.assertEqual(kinds[3], [("pair", 3, 2, 3), ("j1", 5, None, None),
                                    ("pair", 4, 2, 3)])
        self.assertEqual(kinds[4], [("pair", 4, 2, 4), ("pair", 4, 3, 4),
                                    ("j1", 6, None, None), ("pair", 5, 2, 3)])
        backlog = []
        for k, selected in enumerate(self.oldest, 1):
            candidates = backlog + afb.newborn_bases(k)
            self.assertEqual(len(candidates), afb.candidate_count(k))
            self.assertEqual(selected, candidates[:k - 1])
            backlog = candidates[k - 1:]
            self.assertEqual(len(backlog), afb.backlog_count(k))
            self.assertTrue(all(afb.minimum_layer(a) <= afb.minimum_layer(b)
                                for a, b in zip(backlog, backlog[1:])))

    def test_05_assignment_quotas_targets_and_deep_lift_stability(self) -> None:
        for name, assignment in (("oldest_first", self.oldest),
                                 ("swapped_J2_J3", self.swapped)):
            certificate = afb.assignment_certificate(assignment, name=name)
            self.assertTrue(certificate["base_descriptors_unique"])
            self.assertFalse(certificate["actual_target_assignment_proved"])
            for k, layer in enumerate(assignment, 1):
                self.assertEqual(len(layer), k - 1)
                self.assertTrue(all(afb.minimum_layer(base) <= k for base in layer))
            for n in range(3, 31):
                for k in range(1, n - 1):
                    for base in afb.selected_bases(assignment, k):
                        target = afb.base_target(n, base)
                        self.assertEqual(afb.base_target(n + 1, base),
                                         adb.deep_lift(n, target))
            self.assertEqual(len(certificate["stable_census"]), 60)

    def test_06_swap_is_a_second_full_assignment(self) -> None:
        j2, j3, j4 = afb.j1(2), afb.j1(3), afb.j1(4)
        self.assertEqual(self.oldest[1], [j2])
        self.assertEqual(self.swapped[1], [j3])
        self.assertEqual(self.oldest[2], [j3, j4])
        self.assertEqual(self.swapped[2], [j2, j4])
        self.assertEqual(self.oldest[3:], self.swapped[3:])
        self.assertLessEqual(afb.minimum_layer(j3), 2)
        self.assertLessEqual(afb.minimum_layer(j2), 3)
        self.assertEqual({base for layer in self.oldest for base in layer},
                         {base for layer in self.swapped for base in layer})
        for k in range(3, 61):
            before = {base for layer in self.oldest[:k] for base in layer}
            after = {base for layer in self.swapped[:k] for base in layer}
            self.assertEqual(before, after)

    def test_07_full_coverage_certificate(self) -> None:
        coverage = afb.coverage_certificate(self.oldest, self.swapped)
        self.assertEqual(coverage["eligible_through_minimum_layer"], 20)
        eligible = set(afb.eligible_bases(20))
        self.assertEqual(len(eligible), 1160)
        for row in coverage["assignments"]:
            self.assertEqual(row["eligible_bases_checked"], 1160)
            self.assertEqual(row["missing_bases"], 0)
            assignment = self.oldest if row["assignment"] == "oldest_first" else self.swapped
            locations = {base for layer in assignment for base in layer}
            self.assertTrue(eligible <= locations)
            self.assertEqual(sum(item["newborn_count"] for item in row["by_minimum_layer"]),
                             1160)
        self.assertTrue(coverage[
            "finite_checks_reinforce_but_do_not_replace_arbitrary_order_proof"])

    def test_08_order_four_minimal_nonuniqueness_certificate(self) -> None:
        rows = self.rebuilt["nonuniqueness"]["order_4_layer_2_alternatives"]
        self.assertEqual([row["target"] for row in rows], [[6, 5, 1], [6, 3, 2, 1]])
        self.assertEqual([row["base"]["base_order"] for row in rows], [2, 3])
        self.assertTrue(all(row["conditional_second_exponent"] == 6 for row in rows))
        self.assertTrue(all(row["conditional_size_defect"] == 3 for row in rows))
        self.assertTrue(all(sum(row["target"]) == 12 for row in rows))
        deep = afb.direct_deep_targets(4)
        self.assertEqual(len(deep), 2)
        self.assertEqual(deep, {tuple(row["target"]) for row in rows})
        self.assertEqual(afb.base_target(4, afb.j1(2)), (6, 5, 1))
        self.assertEqual(afb.base_target(4, afb.j1(3)), (6, 3, 2, 1))
        self.assertFalse(self.rebuilt["nonuniqueness"][
            "actual_target_choice_between_alternatives_proved"])

    def test_09_round112_partial_rule_has_infinite_complement(self) -> None:
        partial = afb.round112_partial_rule_certificate()
        self.assertFalse(partial["full_base_coverage"])
        self.assertTrue(partial["omitted_family_is_infinite"])
        self.assertFalse(partial["finite_number_of_layer_changes_can_achieve_full_coverage"])
        self.assertTrue(partial["repair_requires_infinitely_many_layer_changes"])
        self.assertEqual(partial["finite_omitted_base_count"], afb.backlog_count(60))
        selected = set()
        for k in range(1, 61):
            if k >= 2:
                selected.add(afb.j1(k + 1))
            if k >= 3:
                selected.update(afb.pair(k, i, k) for i in range(2, k))
        self.assertEqual(len(selected), afb.cumulative_quota(60))
        omitted = set(afb.eligible_bases(60)) - selected
        self.assertEqual(len(omitted), afb.backlog_count(60))
        self.assertIn(afb.j1(2), omitted)
        self.assertIn(afb.pair(4, 2, 3), omitted)
        self.assertNotIn(afb.pair(4, 2, 4), omitted)
        self.assertNotIn(afb.j1(3), omitted)

    def test_10_direct_deep_membership_and_stable_census(self) -> None:
        for n in range(3, 13):
            deep = afb.direct_deep_targets(n)
            self.assertEqual(len(deep), len({afb.base_target(n, base)
                                             for base in afb.eligible_bases(n - 2)}))
            for assignment in (self.oldest, self.swapped):
                targets = [afb.base_target(n, base)
                           for k in range(1, n - 1)
                           for base in afb.selected_bases(assignment, k)]
                self.assertEqual(len(targets), math.comb(n - 2, 2))
                self.assertEqual(len(set(targets)), len(targets))
                self.assertTrue(set(targets) <= deep)
        census = self.rebuilt["stable_census_shared_by_both_assignments"]
        self.assertEqual([row["n"] for row in census], list(range(3, 63)))
        self.assertTrue(all(row["selected_target_total"] == math.comb(row["n"] - 2, 2)
                            for row in census))
        self.assertEqual(sum(row["direct_deep_membership_checked"] for row in census), 10)

    def test_11_tamper_overwrite_optimization_and_independent_replay(self) -> None:
        summary = afb.verify_witness(WITNESS)
        self.assertEqual(summary["assignment_layers_certified"], 60)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["order_4_full_assignment_alternatives"] = 1
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(afb.VerificationError):
                afb.verify_witness(bad)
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
        self.assertEqual(output["bytes"], 384691)
        self.assertTrue(output["full_witness_reconstructed"])
        self.assertTrue(output["byte_identical_reconstruction"])
        self.assertFalse(output["project_module_imported"])
        self.assertFalse(output["target_file_read"])
        self.assertFalse(output["solver_used"])
        self.assertEqual(digest(WITNESS), HASH)

    def test_12_deterministic_witness_schema_and_summary(self) -> None:
        self.assertEqual(self.raw["generation"]["assignment_layers"], [1, 60])
        self.assertEqual(self.raw["generation"]["stable_census_orders"], [3, 62])
        self.assertEqual(self.raw["generation"]["direct_target_orders"], [3, 12])
        self.assertEqual(self.raw["generation"]["coverage_eligible_layers"], [1, 20])
        self.assertEqual(len(self.raw["backlog_layers"]), 60)
        self.assertEqual(self.raw["summary"]["forced_backlog_at_layer_60"], 32510)
        self.assertEqual(self.raw["summary"]["full_assignments_explicitly_constructed"], 2)
        self.assertEqual(self.raw["summary"]["eligible_bases_fully_covered_through_layer_20"],
                         1160)
        theorems = self.raw["arbitrary_order_theorems"]
        self.assertTrue(theorems["eligibility_and_quota_criterion_is_necessary_and_sufficient"])
        self.assertTrue(theorems["oldest_first_assignment_covers_every_base_eventually"])
        self.assertTrue(theorems["at_least_two_full_assignments_exist"])
        self.assertFalse(theorems["actual_target_rule_determined_by_these_conditions"])

    def test_13_documentation_registration_navigation_and_invalid_inputs(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四全覆盖分配积压.md").read_text(encoding="utf-8")
        for phrase in ("定理119.1", "定理119.2", "定理119.3", "定理119.4",
                       "定理119.5", "资格—配额", "被迫积压", "最老优先",
                       "J_2/J_3", "(6,5,1)", "(6,3,2,1)", "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第113轮-2026-12-03.md").read_text(encoding="utf-8")
        self.assertIn(HASH, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 115", registry)
        self.assertIn("id: T136", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("113", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for call in (lambda: afb.j1(1), lambda: afb.pair(3, 1, 2),
                     lambda: afb.minimum_layer(("other", 3, None, None)),
                     lambda: afb.recursive_lifts(3, afb.j1(3)),
                     lambda: afb.recursive_lifts(4, afb.pair(3, 2, 3)),
                     lambda: afb.eligible_count(0), lambda: afb.backlog_count(-1),
                     lambda: afb.candidate_count(0), lambda: afb.direct_deep_targets(2),
                     lambda: afb.oldest_first_assignment(251),
                     lambda: afb.swapped_assignment(self.oldest[:2]),
                     lambda: afb.selected_bases(self.oldest, 61)):
            with self.assertRaises(afb.VerificationError):
                call()
        malformed = [list(layer) for layer in self.oldest[:4]]
        malformed[1] = [afb.j1(3)]
        with self.assertRaises(afb.VerificationError):
            afb.assignment_certificate(malformed, name="duplicate_J3")
        summary = self.rebuilt["summary"]
        self.assertFalse(summary["actual_target_assignment_identified"])
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["original_problem_solved"])


if __name__ == "__main__":
    unittest.main()
