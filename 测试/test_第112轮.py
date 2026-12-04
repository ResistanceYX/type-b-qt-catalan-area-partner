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
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import area_three_deficit_capacity as adc

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四深层出生障碍.json"
VERIFIER = ROOT / "测试" / "只读面积四深层出生障碍验证.py"
HASH = "1c6241d81ebde2ccbe2a66211b0be840d981906ffab0d1a67a9902b0885e87d4"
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
    command += ["-m", "typeb.rowmotion.area_four_deep_birth_barrier", *args]
    return subprocess.run(command, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


class Round112Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw_text = WITNESS.read_text(encoding="utf-8")
        cls.raw = json.loads(cls.raw_text)
        cls.rebuilt = adb.build_analysis()

    def test_01_hash_isolation_metadata_and_old111(self) -> None:
        self.assertEqual(len(self.raw_text.encode()), 2497584)
        self.assertEqual(digest(WITNESS), HASH)
        self.assertEqual(self.raw, self.rebuilt)
        metadata = self.raw["metadata"]
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "structural_rule_proved_for_actual_targets",
                    "actual_individual_target_exponents_proved",
                    "horizontal_pair_stability_retained_by_explicit_rule",
                    "stable_three_fan_rule_proved", "Z_n_equals_one_proved",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key], key)
        for key in ("unique_base_decomposition_proved",
                    "birth_barriers_proved_conditionally_on_lift_stable_deep_fan",
                    "double_stability_obstruction_proved",
                    "explicit_conditional_deep_rule_constructed",
                    "explicit_rule_saturates_birth_barriers"):
            self.assertTrue(metadata[key], key)
        self.assertEqual(digest(OLD111), OLD111_HASH)

    def test_02_base_constructors_sizes_and_strictness(self) -> None:
        for b in range(2, 31):
            base = adb.j1_base(b)
            self.assertEqual(sum(base), b * b - 3)
            self.assertTrue(all(base[index] > base[index + 1]
                                for index in range(len(base) - 1)))
            for r in range(4):
                lifted = adb.recursive_prepend(b, base, r)
                self.assertEqual(sum(lifted), (b + r) ** 2 - 3)
                self.assertEqual(lifted[:r], tuple(2 * order - 1
                                                   for order in range(b + r, b, -1)))
        for b in range(3, 20):
            for i, j in [(2, b), (b - 1, b), (2, 3)]:
                if not 2 <= i < j <= b:
                    continue
                base = adb.pair_base(b, i, j)
                self.assertEqual(sum(base), b * b - 3)
                self.assertEqual(base, asf.area_three_pair_target(b, i, j))

    def test_03_direct_unique_base_decode(self) -> None:
        for n in range(3, 14):
            lower = adc.area_three_target_records(n - 1)
            deep = [row for row in lower if row["tail_deficit"] in (1, 3)]
            decoded = [adb.decode_deep_record(n, row) for row in deep]
            self.assertEqual(len(decoded), 1 + adc.target_count(n - 2))
            self.assertEqual(len({tuple(row["target"]) for row in decoded}), len(decoded))
            for row in decoded:
                self.assertEqual(row["birth_order"] + row["recursive_lifts"], n - 1)
                if row["kind"] == "j1":
                    self.assertGreaterEqual(row["recursive_lifts"], 0)
                else:
                    self.assertGreaterEqual(row["recursive_lifts"], 1)
                    self.assertEqual(row["horizontally_reduced_pair"],
                                     row["pair_j"] == row["birth_order"])
            certificate = adb.deep_certificate(n, direct=True)
            self.assertTrue(certificate["direct_base_decode_and_selected_membership_checked"])
            self.assertEqual(certificate["direct_selected_census"], math.comb(n - 2, 2))

    def test_04_birth_barriers_and_horizontal_obstruction(self) -> None:
        barriers = self.rebuilt["birth_barriers"]
        self.assertEqual(barriers["j1_barrier"], "b<=k+1")
        self.assertEqual(barriers["pair_barrier"], "b<=k")
        self.assertFalse(barriers["doubly_stable_assignment_satisfying_deep_fan_exists"])
        orbit = barriers["horizontal_pair_orbit_2_3"]
        self.assertEqual(len(orbit), 38)
        previous = None
        for row in orbit:
            b = row["birth_order"]
            self.assertEqual(row["pair"], [2, 3])
            self.assertEqual(row["impossible_at_this_birth_if_k_less_than"], b)
            current = adb.pair_base(b, 2, 3)
            self.assertEqual(row["base_target"], list(current))
            if previous is not None:
                self.assertEqual(current, adb.horizontal_pair_lift(b - 1, 2, 3))
            previous = current
        # One fixed k cannot bound the unbounded birth orders in this horizontal orbit.
        for k in range(3, 12):
            self.assertTrue(any(row["birth_order"] > k for row in orbit))

    def test_05_explicit_rule_counts_and_saturates_barriers(self) -> None:
        for n in range(3, 101):
            selected = set()
            for k in range(1, n - 1):
                rows = adb.selected_layer_records(n, k)
                self.assertEqual(len(rows), k - 1)
                for row in rows:
                    if row["kind"] == "j1":
                        self.assertEqual(row["birth_order"], k + 1)
                    else:
                        self.assertEqual(row["birth_order"], k)
                        self.assertEqual(row["pair_j"], k)
                    self.assertEqual(row["conditional_second_exponent"],
                                     adb.layer_exponent(n, k))
                    self.assertEqual(row["conditional_size_defect"], n + k - 3)
                    selected.add(tuple(row["target"]))
            self.assertEqual(len(selected), math.comb(n - 2, 2))
            certificate = adb.deep_certificate(n)
            self.assertEqual(certificate["unselected_deep_capacity"],
                             1 + adc.target_count(n - 2) - math.comb(n - 2, 2))

    def test_06_deep_lift_stability(self) -> None:
        for n in range(3, 35):
            certificate = adb.lift_certificate(n, direct=n <= 12)
            self.assertEqual(certificate["lifted_selected_targets"], math.comb(n - 2, 2))
            for k in range(1, n - 1):
                for row in adb.selected_descriptors(n, k):
                    target = adb.selected_deep_target(n, k, row["kind"], row["pair_i"])
                    expected = adb.selected_deep_target(n + 1, k, row["kind"], row["pair_i"])
                    self.assertEqual(adb.deep_lift(n, target), expected)

    def test_07_explicit_rule_is_not_horizontally_stable(self) -> None:
        # (2,3) at birth three is selected for k=3; its horizontal lift at birth four is not.
        for n in range(6, 13):
            selected = {tuple(row["target"])
                        for k in range(1, n - 1) for row in adb.selected_layer_records(n, k)}
            lower = adc.area_three_target_records(n - 1)
            decoded = [adb.decode_deep_record(n, row) for row in lower
                       if row["tail_deficit"] in (1, 3)]
            original = next(row for row in decoded if row["kind"] == "pair" and
                            row["birth_order"] == 3 and (row["pair_i"], row["pair_j"]) == (2, 3))
            horizontal = next(row for row in decoded if row["kind"] == "pair" and
                              row["birth_order"] == 4 and (row["pair_i"], row["pair_j"]) == (2, 3))
            self.assertIn(tuple(original["target"]), selected)
            self.assertNotIn(tuple(horizontal["target"]), selected)
        self.assertFalse(self.raw["metadata"]["horizontal_pair_stability_retained_by_explicit_rule"])

    def test_08_order_ten_explicit_deep_targets(self) -> None:
        rows = self.rebuilt["predictions"]["order_10_deep_targets_by_layer"]
        self.assertEqual(len(rows), 28)
        self.assertEqual(len({tuple(row["target"]) for row in rows}), 28)
        for k in range(1, 9):
            layer = [row for row in rows if row["k"] == k]
            self.assertEqual(len(layer), k - 1)
            for row in layer:
                self.assertEqual(row["conditional_second_exponent"], 82 - 2 * k)
                self.assertEqual(row["conditional_size_defect"], k + 7)
                self.assertEqual(sum(row["target"]), 96)
        direct = adb.deep_certificate(10, direct=True)
        self.assertEqual(direct["direct_deep_census"], 64)
        self.assertEqual(direct["direct_selected_census"], 28)

    def test_09_order_eleven_all_twelve_target_coordinates(self) -> None:
        layer = self.rebuilt["predictions"]["order_11_new_ninth_layer"]
        self.assertEqual(layer["conditional_exponent"], 83)
        self.assertEqual(layer["conditional_coefficient"], 12)
        deep = layer["deep_targets"]
        self.assertEqual(len(deep), 8)
        self.assertEqual([row["pair_i"] for row in deep if row["kind"] == "pair"],
                         list(range(2, 9)))
        self.assertEqual(deep[0]["target"], [20, 17, 16, 15, 13, 11, 9, 7, 5, 3, 1])
        self.assertEqual(deep[-1]["target"], [20, 19, 16, 15, 13, 11, 9, 7, 5, 2])
        all_targets = [tuple(layer["j2_diagonal_target"]["target"])] + \
                      [tuple(row["target"]) for row in deep] + \
                      [tuple(row["target"]) for row in layer["shallow_pair_targets"]]
        self.assertEqual(len(all_targets), len(set(all_targets)), 12)
        self.assertTrue(all(sum(target) == 117 for target in all_targets))
        self.assertTrue(all((sum(target) - 83) // 2 == 17 for target in all_targets))
        self.assertEqual([row["rows"] for row in layer["shallow_pair_targets"]],
                         [[2, 7], [3, 6], [4, 5]])

    def test_10_full_conditional_layers_and_saved_audit_isolation(self) -> None:
        for n in range(3, 21):
            for k in range(1, n - 1):
                layer = adb.full_conditional_layer(n, k)
                self.assertEqual(layer["conditional_coefficient"], asf.fan_value(k))
                self.assertTrue(layer["all_component_targets_distinct"])
                self.assertFalse(layer["actual_target_exponents_proved"])
        before = json.dumps(self.rebuilt, sort_keys=True, ensure_ascii=False)
        with self.assertRaises(adb.VerificationError):
            adb.saved_target_audit(ROOT / "data" / "definitely-missing-r112.json")
        after = json.dumps(adb.build_analysis(), sort_keys=True, ensure_ascii=False)
        self.assertEqual(before, after)
        audit = adb.saved_target_audit(ROOT / "data" / "polynomials.json")
        self.assertTrue(audit["target_file_read"])
        self.assertFalse(audit["deep_coordinate_rule_confirmed"])
        self.assertFalse(audit["individual_deep_target_predictions_confirmed"])
        self.assertEqual(audit["aggregate_round111_audit"]["predicted_C10_5"], 24)

    def test_11_tamper_overwrite_optimization_and_independent_replay(self) -> None:
        summary = adb.verify_witness(WITNESS)
        self.assertEqual(summary["deep_orders"], 98)
        with tempfile.TemporaryDirectory() as folder:
            bad = Path(folder) / "bad.json"
            changed = json.loads(self.raw_text)
            changed["summary"]["order_11_explicit_deep_targets_at_83"] = 9
            bad.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(adb.VerificationError):
                adb.verify_witness(bad)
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

    def test_12_deterministic_witness_schema_and_predictions(self) -> None:
        self.assertEqual(self.raw["generation"]["deep_orders"], [3, 100])
        self.assertEqual(self.raw["generation"]["direct_target_orders"], [3, 12])
        self.assertEqual(self.raw["generation"]["deep_lift_orders"], [3, 99])
        self.assertEqual(self.raw["summary"]["deep_lift_orders"], 97)
        self.assertEqual(self.raw["summary"]["conditional_birth_barriers"], 2)
        self.assertFalse(self.raw["summary"]["doubly_stable_assignment_exists"])
        self.assertTrue(self.raw["summary"]["explicit_conditional_rule_deep_lift_stable"])
        predictions = self.rebuilt["predictions"]
        self.assertFalse(predictions["predictions_use_saved_target_coefficients"])
        self.assertFalse(predictions["predictions_are_actual_target_theorems"])
        self.assertTrue(predictions["horizontal_lifts_of_selected_pair_bases_are_not_assigned_the_same_layer"])

    def test_13_documentation_registration_navigation_and_invalid_inputs(self) -> None:
        theorem = (ROOT / "文档" / "定理" / "面积四深层出生障碍.md").read_text(encoding="utf-8")
        for phrase in ("定理118.1", "定理118.2", "定理118.3", "定理118.5",
                       "出生阶障碍", "双重稳定分配不存在", "最新出生—末行对",
                       "83", "28", "条件", "原问题仍未解决"):
            self.assertIn(phrase, theorem)
        log = (ROOT / "思维过程" / "第112轮-2026-12-03.md").read_text(encoding="utf-8")
        self.assertIn(HASH, log)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("through_round: 128", registry)
        self.assertIn("id: T135", registry)
        self.assertIn(HASH, registry)
        for relative in ("README.md", "成果.md", "文档/复现.md", "测试/README.md",
                         "文档/定理/README.md", "文档/路线图.md", "测试/快速检查.py"):
            self.assertIn("112", (ROOT / relative).read_text(encoding="utf-8"), relative)
        for call in (lambda: adb.layer_exponent(3, 0), lambda: adb.j1_base(1),
                     lambda: adb.pair_base(3, 1, 2),
                     lambda: adb.recursive_prepend(2, adb.j1_base(2), -1),
                     lambda: adb.deep_from_base(4, "pair", 3, 0, 2),
                     lambda: adb.selected_deep_target(4, 1, "j1"),
                     lambda: adb.selected_deep_target(5, 2, "pair", 2),
                     lambda: adb.horizontal_pair_lift(3, 2, 4),
                     lambda: adb.deep_certificate(2)):
            with self.assertRaises(adb.VerificationError):
                call()
        summary = self.rebuilt["summary"]
        self.assertFalse(summary["actual_individual_target_exponents_proved"])
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["original_problem_solved"])


if __name__ == "__main__":
    unittest.main()
