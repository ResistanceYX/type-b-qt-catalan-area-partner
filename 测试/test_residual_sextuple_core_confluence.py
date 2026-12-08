#!/usr/bin/env python3
"""Round 202 focused acceptance for the two residual sextuple confluence cores."""
from __future__ import annotations

import ast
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

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from typeb.transport import residual_sextuple_core_confluence as confluence

WITNESS = ROOT / "见证/运输/residual-sextuple-core-confluence.json"
INDEPENDENT = ROOT / "测试/只读剩余六元核心汇流验证.py"
EXPECTED_SIZE = 3062665
EXPECTED_SHA256 = "ad17beaa5b6c546912eb906a546477535c3ea7e9501fd46fa9341204ec1c73b7"
ROUND201_SHA256 = "ed3a272f31851f762c57437409b23743b7a955841294d9ca253dd985d784bc22"
ROUND200_SHA256 = "fdba20f6bdc3208d2abeffe99c24b11cb1ce277e2faa3d72a5bbe2697bb5057c"
ROUND199_SHA256 = "36cb42c49c6b1efc7a575df82c55d45e21faf7a9a33fc120207f054eafe25012"
ROUND198_SHA256 = "27ee559a6c6a285422ac81062355f32e06d20ff300ce9f83a9fe81002dc187e3"
ROUND197_SHA256 = "e77e0ca58edc3babfb0d89872c32880a92b1def5cbfc9b6d8c37b9b417438f25"


def run_python(*arguments: str, optimized: bool = False) -> subprocess.CompletedProcess:
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(SRC) + (
        os.pathsep + environment["PYTHONPATH"] if environment.get("PYTHONPATH") else "")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(arguments)
    return subprocess.run(command, cwd=ROOT, env=environment, capture_output=True, check=False)


class Round202ResidualSextupleCoreConfluenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_and_complete_read_only_rebuild(self) -> None:
        self.assertEqual((len(self.raw), hashlib.sha256(self.raw).hexdigest()),
                         (EXPECTED_SIZE, EXPECTED_SHA256))
        self.assertEqual(self.raw, confluence.canonical_bytes(self.result))
        rebuilt = confluence.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(confluence.canonical_bytes(rebuilt), self.raw)
        report = confluence.verify_witness()
        self.assertEqual((report["round"], report["bytes"], report["sha256"]),
                         (202, EXPECTED_SIZE, EXPECTED_SHA256))
        metadata = self.result["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_formal_witnesses_modified"])
        self.assertTrue(metadata["packaging_deferred_until_after_round_205"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读剩余六元核心汇流验证.py", optimized=optimized)
                self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
                self.assertEqual(done.stdout, self.raw)
                self.assertEqual(done.stderr, b"")
                self.assertEqual(hashlib.sha256(done.stdout).hexdigest(), EXPECTED_SHA256)

    def test_03_fifty_four_dual_core_records_and_seed_groups(self) -> None:
        rows = self.result["dual_core_confluence_replays"]
        self.assertEqual(len(rows), 54)
        self.assertEqual(len({(row["order"], row["merged_area"]) for row in rows}), 20)
        self.assertEqual(confluence.dual_confluence_record(13, ()), rows[0])
        for row in rows:
            m = len(row["padding_rows"])
            self.assertEqual((row["seed_area"], row["merged_area"]), (9 + m, 10 + m))
            self.assertEqual(row["shift_k"], row["order"] - 13)
            self.assertEqual(row["shared_noninert_row"], row["shift_k"] + 2)
            self.assertEqual(row["new_output_key_count"], 2)
            self.assertEqual(row["new_output_weighted_deficit_lower_bound"], 10)
            self.assertTrue(row["different_even_descent_cardinalities"])
            for family, sizes in (("three_heavy", (3, 3)),
                                  ("terminal_compression", (2, 4))):
                core = row[family]
                self.assertEqual(core["shared_noninert_row"], row["shift_k"] + 2)
                self.assertEqual((core["near_seed_distance_from_shared_row_to_support"],
                                  core["far_seed_distance_from_shared_row_to_support"]), (1, 3))
                self.assertFalse(core["is_round197_common_inert_propagation"])
                self.assertEqual((core["near_seed_constructed_size"],
                                  core["far_seed_constructed_size"]), sizes)
                self.assertEqual((core["constructed_seed_path_count"],
                                  core["constructed_seed_key_count"],
                                  core["constructed_seed_deficit"]), (6, 2, 4))
                self.assertEqual((core["constructed_merged_path_count"],
                                  core["constructed_merged_key_count"],
                                  core["constructed_merged_deficit"]), (6, 1, 5))
                self.assertEqual(core["confluence_deficit_gain"], 1)
                self.assertTrue(core["seed_keys_pass_common_row_even_gate"])
                self.assertFalse(core["general_fiber_claimed_exactly_sextuple"])
                first, second = core["seed_constructed_keys"]
                self.assertNotEqual(first["descent_positions"], second["descent_positions"])
                self.assertEqual(first["common_even_descent_positions"],
                                 second["common_even_descent_positions"])
                self.assertEqual([key["constructed_family_size"]
                                  for key in core["seed_constructed_keys"]], list(sizes))
                self.assertEqual(core["merged_constructed_key"]["constructed_family_size"], 6)
                self.assertEqual(core["merged_constructed_key"]
                                 ["proved_actual_global_fiber_size_at_least"], 6)
                self.assertFalse(core["merged_constructed_key"]["actual_global_fiber_size_claimed"])
                self.assertEqual(len(core["seed_members"]), 6)
                self.assertEqual(len(core["merged_members"]), 6)
                self.assertEqual(len({member["word"] for member in core["seed_members"] +
                                      core["merged_members"]}), 12)
                self.assertTrue(all(member["strict_inverse_checked"]
                                    for member in core["seed_members"] + core["merged_members"]))

    def test_04_residual_count_minimal_orders_and_high_order_boundaries(self) -> None:
        for area in range(10, 31):
            for n in range(1, 70):
                expected = math.comb(n - area - 3, area - 10) if n >= 2 * area - 7 else 0
                self.assertEqual(confluence.residual_bound(n, area), expected, (n, area))
            minimal_n = 2 * area - 7
            canonical = confluence.canonical_padding_rows(area)
            confluence.validate_padding(minimal_n, canonical)
            self.assertEqual(confluence.residual_bound(minimal_n, area), 1)
            if area <= 20:
                self.assertEqual(confluence.confluence_padding_choices(minimal_n, area - 10),
                                 [canonical])
        minimal = self.result["minimal_order_area_replays"]
        self.assertEqual([row["merged_area"] for row in minimal], list(range(10, 21)))
        for row in minimal:
            self.assertEqual(row["order"], 2 * row["merged_area"] - 7)
            self.assertEqual(tuple(row["padding_rows"]),
                             confluence.canonical_padding_rows(row["merged_area"]))
            self.assertTrue(row["minimal_order_for_this_general_construction"])
            for family in confluence.RESIDUAL_FAMILIES:
                core = row[family]
                self.assertTrue(all(member["strict_inverse_checked"]
                                    for member in core["seed_members"] + core["merged_members"]))
        high = self.result["high_order_selected_replays"]
        self.assertEqual(len(high), 11)
        self.assertEqual([row["order"] for row in high], [50] * 5 + [1000] * 6)
        for row in high:
            self.assertEqual(row["arithmetic_residual_bound_per_family"],
                             confluence.residual_bound(row["order"], row["merged_area"]))
            self.assertFalse(row["full_area_fiber_enumerated"])
            self.assertFalse(row["strict_partition_inverse_replayed"])
            for family in confluence.RESIDUAL_FAMILIES:
                self.assertFalse(row[family]["general_fiber_claimed_exactly_sextuple"])

    def test_05_seven_family_even_separation_and_weighting(self) -> None:
        rows = self.result["seven_family_even_cell_separation"]
        self.assertEqual(len(rows), 20)
        names = confluence.FAMILY_NAMES
        totals = [sum(row[f"{name}_constructed_key_count"] for row in rows) for name in names]
        self.assertEqual(totals, [129, 63, 176, 133, 54, 54, 54])
        self.assertEqual(sum(totals), 663)
        for row in rows:
            area, n = row["area"], row["order"]
            for name in ("binary", "ternary"):
                self.assertEqual(row[f"{name}_even_descent_count"], area - 3)
            for name in ("quadruple", "quintuple", "two_heavy_sextuple"):
                self.assertEqual(row[f"{name}_even_descent_count"], area - 6)
            self.assertEqual(row["three_heavy_sextuple_even_descent_count"], area - 9)
            self.assertEqual(row["terminal_compression_sextuple_even_descent_count"], area - 7)
            self.assertEqual(row["three_heavy_core_even_descents"], [2 * n - 20])
            self.assertEqual(row["terminal_compression_core_even_descents"],
                             [2 * n - 20, 2 * n - 14, 2 * n - 4])
            self.assertTrue(row["all_seven_constructed_even_sets_pairwise_disjoint"])
            self.assertTrue(row["all_seven_constructed_key_sets_pairwise_disjoint"])
            self.assertEqual(row["at_least_sextuple_constructed_key_lower_bound_in_cell"],
                             sum(row[f"{name}_constructed_key_count"] for name in names[-3:]))
            self.assertEqual(row["collision_key_lower_bound_in_cell"],
                             sum(row[f"{name}_constructed_key_count"] for name in names))
            self.assertEqual(row["cardinality_weighted_deficit_lower_bound_in_cell"],
                             sum(weight * row[f"{name}_constructed_key_count"]
                                 for weight, name in zip(confluence.FAMILY_WEIGHTS, names)))
            self.assertFalse(row["actual_full_fibers_enumerated"])

    def test_06_loss_three_even_gate_and_noninert_increments(self) -> None:
        dual = confluence.dual_confluence_record(13, ())
        for family in confluence.RESIDUAL_FAMILIES:
            core = dual[family]
            self.assertEqual(core["contains_genuine_loss_three_member"],
                             family == "terminal_compression")
            for seed, merged in zip(core["seed_members"], core["merged_members"]):
                self.assertEqual(sum(dict(map(tuple, seed["base_losses"])).values()), 9)
                self.assertEqual(sum(dict(map(tuple, merged["base_losses"])).values()), 10)
                self.assertEqual(set(merged["even_descent_positions"]) -
                                 set(seed["even_descent_positions"]), {6})
                self.assertEqual(set(seed["even_descent_positions"]) -
                                 set(merged["even_descent_positions"]), set())
                expected_zero = {2} if seed["seed_key_code"] == "near_seed" else {2, 3}
                self.assertEqual(set(merged["odd_zero_rows"]) -
                                 set(seed["odd_zero_rows"]), expected_zero)
                self.assertEqual(set(seed["odd_zero_rows"]) -
                                 set(merged["odd_zero_rows"]), set())
                self.assertEqual(set(merged["odd_zero_rows_added_by_merge"]), expected_zero)
                self.assertEqual(merged["even_descents_added_by_merge"], [6])
                self.assertLessEqual(seed["maximum_loss"], 3)
                self.assertLessEqual(merged["maximum_loss"], 3)
            if family == "three_heavy":
                self.assertTrue(all(member["maximum_loss"] == 2
                                    for member in core["merged_members"]))
            else:
                loss_three = [member for member in core["merged_members"]
                              if member["maximum_loss"] == 3]
                self.assertEqual(len(loss_three), 3)
                self.assertTrue(all(any(loss == 3 for _row, loss in member["base_losses"])
                                    for member in loss_three))
        simple = dual["three_heavy"]["merged_constructed_key"]
        complex_ = dual["terminal_compression"]["merged_constructed_key"]
        self.assertEqual(simple["common_even_descent_positions"], [6])
        self.assertEqual(complex_["common_even_descent_positions"], [6, 12, 22])
        self.assertNotEqual(simple["descent_positions"], complex_["descent_positions"])

    def test_07_complete_order_thirteen_area_ten_census(self) -> None:
        census = self.result["order_thirteen_exact_census"]
        self.assertEqual(census["order"], 13)
        self.assertEqual(census["all_shifted_ballot_paths_at_order"], 10400600)
        self.assertTrue(census["complete_path_enumeration_performed"])
        self.assertEqual(census["areas_scanned"], [9, 10])
        self.assertTrue(census["area_nine_only_four_new_seed_signatures_tracked"])
        self.assertTrue(census["area_ten_complete_key_cardinality_census_performed"])
        self.assertEqual(census["area_ten_path_count"], 24147)
        self.assertEqual(census["area_ten_different_key_count"], 19892)
        self.assertEqual(census["area_ten_key_deficit"], 4255)
        histogram = [(row["fiber_size"], row["key_count"])
                     for row in census["area_ten_fiber_size_histogram"]]
        self.assertEqual(histogram, [(1, 16390), (2, 2906), (3, 474),
                                     (4, 90), (5, 29), (6, 3)])
        self.assertEqual(census["area_ten_maximum_actual_fiber_size"], 6)
        self.assertEqual(census["area_ten_six_member_actual_fiber_count"], 3)
        self.assertTrue(census["all_three_area_ten_sextuple_fibers_classified"])
        self.assertTrue(census["all_seven_target_fibers_saturated_at_order_thirteen"])
        self.assertFalse(census["area_nine_complete_classification_claimed"])
        self.assertFalse(census["general_arbitrary_order_saturation_claimed"])
        self.assertFalse(census["area_ten_arbitrary_order_classification_claimed"])
        self.assertFalse(census["general_seven_or_larger_fibers_excluded"])
        fibers = census["target_fibers"]
        self.assertEqual([row["fiber_code"] for row in fibers], [
            "three_heavy_near_seed", "three_heavy_far_seed",
            "terminal_compression_near_seed", "terminal_compression_far_seed",
            "two_heavy_sextuple", "three_heavy_sextuple",
            "terminal_compression_sextuple",
        ])
        self.assertEqual([row["actual_global_fiber_size"] for row in fibers],
                         [3, 3, 2, 4, 6, 6, 6])
        for fiber in fibers:
            self.assertEqual(fiber["actual_words"], fiber["constructed_words"])
            self.assertEqual(fiber["extra_actual_words"], [])
            self.assertEqual(fiber["missing_constructed_words"], [])
            self.assertTrue(fiber["constructed_family_saturated_here"])
            self.assertTrue(fiber["exact_for_order_thirteen_and_this_area_only"])

    def test_08_write_new_refuses_overwrite_and_tamper_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            confluence.write_new(self.result, path)
            self.assertEqual(path.read_bytes(), self.raw)
            with self.assertRaises(confluence.VerificationError):
                confluence.write_new(self.result, path)
            path.write_bytes(b"{}")
            with self.assertRaises(confluence.VerificationError):
                confluence.verify_witness(path)
            changed = dict(self.result)
            changed["metadata"] = dict(self.result["metadata"])
            changed["metadata"]["round"] = 203
            path.write_bytes(confluence.canonical_bytes(changed))
            with self.assertRaises(confluence.VerificationError):
                confluence.verify_witness(path)
        done = run_python("-m", "typeb.transport.residual_sextuple_core_confluence", "--verify",
                          optimized=True)
        self.assertEqual(done.returncode, 2)
        self.assertIn(b"optimized mode is refused", done.stderr)

    def test_09_independent_replayer_is_read_only_and_project_independent(self) -> None:
        source = INDEPENDENT.read_text(encoding="utf-8")
        tree = ast.parse(source)
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.update(alias.name.split(".")[0] for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported.add(node.module.split(".")[0])
        self.assertNotIn("typeb", imported)
        self.assertNotIn("pathlib", imported)
        self.assertNotIn("open(", source)
        self.assertNotIn("Path(", source)
        self.assertNotIn("read_bytes(", source)
        self.assertNotIn("read_text(", source)
        self.assertNotIn("write_bytes(", source)
        self.assertNotIn("write_text(", source)
        self.assertIn("sys.stdout.buffer.write", source)

    def test_10_two_volume_registry_and_new_claims(self) -> None:
        done = run_python("测试/检查登记02.py")
        self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
        report = json.loads(done.stdout)
        self.assertEqual((report["base_claims_checked"], report["segment_claims_checked"],
                          report["combined_claims"], report["through_round"]),
                         (300, 60, 360, 205))
        raw = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(raw["snapshot"]["through_round"], 205)
        claims = {claim["id"]: claim for claim in raw["claims"]}
        self.assertEqual([claim["id"] for claim in raw["claims"][44:47]], ["T331", "T332", "T333"])
        for identifier in ("T331", "T332", "T333"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertFalse(claims[identifier]["conditional_target"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_SHA256)

    def test_11_navigation_theorem_log_and_reproduction(self) -> None:
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "成果02.md").read_text(encoding="utf-8")
        roadmap = (ROOT / "文档/路线图02.md").read_text(encoding="utf-8")
        theorem_index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "文档/复现02.md").read_text(encoding="utf-8")
        theorem = (ROOT / "文档/定理/剩余六元核心汇流.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程/第202轮-2026-12-08.md").read_text(encoding="utf-8")
        self.assertIn("当前正式成果到第205轮", readme)
        self.assertIn("residual-sextuple-core-confluence.json", readme)
        self.assertIn(EXPECTED_SHA256, readme)
        self.assertIn("T331—T333", outcomes)
        self.assertIn("两卷合计360条", outcomes)
        self.assertIn("当前全局路线裁决（第205轮）", roadmap)
        self.assertIn("不自动开始第205轮", roadmap)
        self.assertIn("| 208 |", theorem_index)
        self.assertIn("第202轮-2026-12-08.md", theorem_index)
        self.assertIn("第202轮聚焦验收记录", reproduction)
        self.assertIn(EXPECTED_SHA256, reproduction)
        self.assertIn("定理208.3", theorem)
        self.assertIn("2+4\\to6", theorem)
        self.assertIn("不自动开始第203轮", theorem)
        self.assertIn("开始第202轮", log)
        self.assertIn(EXPECTED_SHA256, log)

    def test_12_summary_boundaries_and_old_fixed_hashes(self) -> None:
        summary = self.result["summary"]
        self.assertEqual(summary["saved_dual_core_records_including_separate_replay_sections"], 76)
        self.assertEqual(summary["saved_seed_member_path_records_including_separate_replay_sections"], 912)
        self.assertEqual(summary["saved_merged_member_path_records_including_separate_replay_sections"], 912)
        self.assertEqual(summary["saved_all_member_path_records_including_separate_replay_sections"], 1824)
        self.assertEqual(summary["strict_inverse_checks_in_replay_and_minimal_sections"], 1560)
        self.assertEqual(summary["mixed_all_constructed_keys_checked"], 663)
        self.assertEqual(summary["new_seed_fibers_proved_saturated"], 4)
        self.assertEqual(summary["new_merged_fibers_proved_exactly_sextuple"], 2)
        self.assertEqual(summary["area_ten_maximum_actual_fiber_size"], 6)
        self.assertEqual(summary["area_ten_six_member_actual_fiber_count"], 3)
        self.assertTrue(summary["area_ten_all_six_member_fibers_classified"])
        self.assertFalse(summary["high_order_full_fibers_enumerated"])
        self.assertFalse(summary["general_actual_fibers_claimed_exactly_sextuple"])
        self.assertFalse(summary["area_nine_classified_for_arbitrary_order"])
        self.assertFalse(summary["area_ten_classified_for_arbitrary_order"])
        self.assertFalse(summary["higher_area_complete_classification_claimed"])
        self.assertFalse(summary["original_problem_solved"])
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["natural_area_partner_excluded"])
        expected = {
            "见证/运输/multikey-even-gate-confluence.json": ROUND201_SHA256,
            "见证/运输/mixed-cardinality-core-confluence.json": ROUND200_SHA256,
            "见证/运输/noninert-core-confluence.json": ROUND199_SHA256,
            "见证/运输/nonbinary-inert-fiber-propagation.json": ROUND198_SHA256,
            "见证/运输/inert-corner-collision-propagation.json": ROUND197_SHA256,
            "主张登记.yaml": "7749a207ea2932e451196b3f84129224e599d7379cb0f77efa16a290489f641b",
            "成果.md": "4c0fa68f7cb61d203c89eb2431b55d6e035c6f22351033cd1d655919a02dd503",
        }
        for path, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / path).read_bytes()).hexdigest(), digest, path)


if __name__ == "__main__":
    unittest.main(verbosity=2)
