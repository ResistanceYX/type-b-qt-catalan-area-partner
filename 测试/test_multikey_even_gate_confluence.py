#!/usr/bin/env python3
"""Round 201 focused acceptance for the even gate and 3+3 confluence."""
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

from typeb.transport import multikey_even_gate_confluence as confluence

WITNESS = ROOT / "见证/运输/multikey-even-gate-confluence.json"
INDEPENDENT = ROOT / "测试/只读多键偶数递降闸门汇流验证.py"
EXPECTED_SIZE = 1454800
EXPECTED_SHA256 = "ed3a272f31851f762c57437409b23743b7a955841294d9ca253dd985d784bc22"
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


class Round201MultikeyEvenGateConfluenceTests(unittest.TestCase):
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
                         (201, EXPECTED_SIZE, EXPECTED_SHA256))
        metadata = self.result["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_formal_witnesses_modified"])
        self.assertTrue(metadata["packaging_deferred_until_after_round_205"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读多键偶数递降闸门汇流验证.py", optimized=optimized)
                self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
                self.assertEqual(done.stdout, self.raw)
                self.assertEqual(done.stderr, b"")
                self.assertEqual(hashlib.sha256(done.stdout).hexdigest(), EXPECTED_SHA256)

    def test_03_fifty_four_multikey_confluence_records(self) -> None:
        rows = self.result["multikey_confluence_replays"]
        self.assertEqual(len(rows), 54)
        self.assertEqual(len({(row["order"], row["merged_area"]) for row in rows}), 20)
        self.assertEqual(confluence.confluence_record(13, ()), rows[0])
        for row in rows:
            m = len(row["padding_rows"])
            self.assertEqual((row["seed_area"], row["merged_area"]), (9 + m, 10 + m))
            self.assertEqual(row["shift_k"], row["order"] - 13)
            self.assertEqual(row["shared_noninert_row"], row["shift_k"] + 1)
            self.assertEqual((row["near_seed_distance_from_shared_row_to_support"],
                              row["far_seed_distance_from_shared_row_to_support"]), (1, 3))
            self.assertFalse(row["is_round197_common_inert_propagation"])
            self.assertEqual((row["constructed_seed_path_count"],
                              row["constructed_seed_key_count"],
                              row["constructed_seed_deficit"]), (6, 2, 4))
            self.assertEqual((row["constructed_merged_path_count"],
                              row["constructed_merged_key_count"],
                              row["constructed_merged_deficit"]), (6, 1, 5))
            self.assertEqual(row["confluence_deficit_gain"], 1)
            self.assertTrue(row["seed_keys_pass_common_row_even_gate"])
            self.assertFalse(row["general_fiber_claimed_exactly_sextuple"])
            self.assertEqual([key["constructed_family_size"] for key in row["seed_constructed_keys"]],
                             [3, 3])
            first, second = row["seed_constructed_keys"]
            self.assertNotEqual(first["descent_positions"], second["descent_positions"])
            self.assertEqual(first["common_even_descent_positions"],
                             second["common_even_descent_positions"])
            self.assertEqual(row["merged_constructed_key"]["constructed_family_size"], 6)
            self.assertEqual(row["merged_constructed_key"]["proved_actual_global_fiber_size_at_least"], 6)
            self.assertFalse(row["merged_constructed_key"]["actual_global_fiber_size_claimed"])
            self.assertEqual(len(row["seed_members"]), 6)
            self.assertEqual(len(row["merged_members"]), 6)
            self.assertEqual(len({member["word"] for member in row["seed_members"] +
                                  row["merged_members"]}), 12)
            self.assertTrue(all(member["strict_inverse_checked"]
                                for member in row["seed_members"] + row["merged_members"]))

    def test_04_sextuple_count_minimal_orders_and_high_order_boundaries(self) -> None:
        for area in range(10, 31):
            for n in range(1, 70):
                expected = math.comb(n - area - 3, area - 10) if n >= 2 * area - 7 else 0
                self.assertEqual(confluence.sextuple_bound(n, area), expected, (n, area))
            minimal_n = 2 * area - 7
            canonical = confluence.canonical_sextuple_padding_rows(area)
            confluence.validate_padding(minimal_n, canonical)
            self.assertEqual(confluence.sextuple_bound(minimal_n, area), 1)
            if area <= 20:
                self.assertEqual(confluence.confluence_padding_choices(minimal_n, area - 10),
                                 [canonical])
        minimal = self.result["minimal_order_area_replays"]
        self.assertEqual([row["merged_area"] for row in minimal], list(range(10, 21)))
        for row in minimal:
            self.assertEqual(row["order"], 2 * row["merged_area"] - 7)
            self.assertEqual(tuple(row["padding_rows"]),
                             confluence.canonical_sextuple_padding_rows(row["merged_area"]))
            self.assertTrue(all(member["strict_inverse_checked"]
                                for member in row["seed_members"] + row["merged_members"]))
        high = self.result["high_order_selected_replays"]
        self.assertEqual(len(high), 11)
        self.assertEqual([row["order"] for row in high], [50] * 5 + [1000] * 6)
        for row in high:
            self.assertEqual(row["arithmetic_sextuple_bound"],
                             confluence.sextuple_bound(row["order"], row["merged_area"]))
            self.assertFalse(row["full_area_fiber_enumerated"])
            self.assertFalse(row["strict_partition_inverse_replayed"])
            self.assertFalse(row["general_fiber_claimed_exactly_sextuple"])

    def test_05_five_family_even_separation_and_weighting(self) -> None:
        rows = self.result["five_family_even_cell_separation"]
        self.assertEqual(len(rows), 20)
        names = confluence.FAMILY_NAMES
        totals = [sum(row[f"{name}_constructed_key_count"] for row in rows) for name in names]
        self.assertEqual(totals, [129, 63, 176, 133, 54])
        self.assertEqual(sum(totals), 555)
        for row in rows:
            area, n = row["area"], row["order"]
            for name in ("binary", "ternary"):
                self.assertEqual(row[f"{name}_even_descent_count"], area - 3)
            for name in ("quadruple", "quintuple", "sextuple"):
                self.assertEqual(row[f"{name}_even_descent_count"], area - 6)
            self.assertEqual(row["binary_maximum_even_descent"], 2 * n - 8)
            self.assertEqual(row["ternary_maximum_even_descent"], 2 * n - 4)
            self.assertEqual(row["quadruple_maximum_even_descent"], 2 * n - 8)
            self.assertEqual(row["quintuple_maximum_even_descent"], 2 * n - 4)
            self.assertEqual(row["sextuple_maximum_even_descent"], 2 * n - 4)
            self.assertEqual(row["quintuple_marker_even_descent"], 2 * n - 20)
            self.assertTrue(row["marker_present_in_every_quintuple_key"])
            self.assertTrue(row["marker_absent_from_every_sextuple_key"])
            self.assertTrue(row["all_five_constructed_even_sets_pairwise_disjoint"])
            self.assertTrue(row["all_five_constructed_key_sets_pairwise_disjoint"])
            self.assertFalse(row["distinct_output_keys_can_pass_common_row_even_gate"])
            self.assertFalse(row["one_common_row_can_compose_distinct_output_keys"])
            self.assertEqual(row["collision_key_lower_bound_in_cell"],
                             sum(row[f"{name}_constructed_key_count"] for name in names))
            self.assertEqual(row["cardinality_weighted_deficit_lower_bound_in_cell"],
                             sum(weight * row[f"{name}_constructed_key_count"]
                                 for weight, name in zip(confluence.FAMILY_WEIGHTS, names)))
            self.assertFalse(row["actual_full_fibers_enumerated"])

    def test_06_even_gate_nonterminal_terminal_and_output_block(self) -> None:
        row = confluence.confluence_record(13, ())
        for seed, merged in zip(row["seed_members"], row["merged_members"]):
            old, new = confluence.ordinary_row_even_increment(
                13, tuple(seed["support_rows"]), tuple(seed["heavy_rows"]), 1)
            self.assertEqual(new - old, {4})
            self.assertEqual(sorted(new), merged["even_descent_positions"])
        # The (2,5) seed lacks terminal row 12; adding it is legal and leaves E unchanged.
        support, heavy = confluence.decoration_spec(13, (), 2, 5, False)
        old, new = confluence.ordinary_row_even_increment(13, support, heavy, 12)
        self.assertEqual(old, new)
        # At order thirteen, area ten, one old quintuple and one new sextuple output
        # have the same |E| and maximum but different E, so no common-row merger exists.
        quintuple_choice = confluence.quintuple.confluence_padding_choices(13, 1)[0]
        quintuple_record = confluence.quintuple.confluence_record(13, quintuple_choice, False, False)
        quintuple_members = quintuple_record["merged_members"]
        sextuple_members = row["merged_members"]
        self.assertNotEqual(quintuple_record["merged_constructed_key"]
                            ["common_even_descent_positions"],
                            row["merged_constructed_key"]["common_even_descent_positions"])
        for left in quintuple_members:
            for right in sextuple_members:
                common_rows = set(range(13)) - set(left["support_rows"]) - set(right["support_rows"])
                for added in common_rows:
                    try:
                        new_left = confluence.base.decorated_record(
                            13, tuple(sorted(left["support_rows"] + [added])),
                            tuple(left["heavy_rows"]), False, False)
                        new_right = confluence.base.decorated_record(
                            13, tuple(sorted(right["support_rows"] + [added])),
                            tuple(right["heavy_rows"]), False, False)
                    except confluence.VerificationError:
                        continue
                    self.assertNotEqual(new_left["descent_positions"], new_right["descent_positions"])

    def test_07_targeted_complete_order_thirteen_census(self) -> None:
        census = self.result["order_thirteen_targeted_exact_census"]
        self.assertEqual(census["order"], 13)
        self.assertEqual(census["all_shifted_ballot_paths_at_order"], 10400600)
        self.assertTrue(census["complete_path_enumeration_performed"])
        self.assertEqual(census["areas_scanned_for_target_signatures"], [9, 10])
        self.assertTrue(census["only_three_target_fibers_saved"])
        self.assertFalse(census["other_fibers_classified"])
        self.assertFalse(census["general_arbitrary_order_saturation_claimed"])
        fibers = census["target_fibers"]
        self.assertEqual([row["fiber_code"] for row in fibers],
                         ["far_triple", "near_triple", "merged_sextuple"])
        self.assertEqual([row["actual_global_fiber_size"] for row in fibers], [3, 3, 6])
        direct = confluence.confluence_record(13, (), False, False)
        expected_words = {group["seed_key_code"]: group["words"]
                          for group in direct["seed_constructed_keys"]}
        expected_words["merged_sextuple"] = direct["merged_constructed_key"]["words"]
        for fiber in fibers:
            self.assertEqual(fiber["actual_words"], expected_words[fiber["fiber_code"]])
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
            changed["metadata"]["round"] = 202
            path.write_bytes(confluence.canonical_bytes(changed))
            with self.assertRaises(confluence.VerificationError):
                confluence.verify_witness(path)
        done = run_python("-m", "typeb.transport.multikey_even_gate_confluence", "--verify",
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
        self.assertEqual([claim["id"] for claim in raw["claims"][41:44]], ["T328", "T329", "T330"])
        for identifier in ("T328", "T329", "T330"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertFalse(claims[identifier]["conditional_target"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_SHA256)

    def test_11_navigation_theorem_log_and_reproduction(self) -> None:
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "成果02.md").read_text(encoding="utf-8")
        roadmap = (ROOT / "文档/路线图02.md").read_text(encoding="utf-8")
        theorem_index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "文档/复现02.md").read_text(encoding="utf-8")
        theorem = (ROOT / "文档/定理/多键偶数递降闸门汇流.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程/第201轮-2026-12-08.md").read_text(encoding="utf-8")
        self.assertIn("当前正式成果到第205轮", readme)
        self.assertIn("multikey-even-gate-confluence.json", readme)
        self.assertIn(EXPECTED_SHA256, readme)
        self.assertIn("T328—T330", outcomes)
        self.assertIn("两卷合计360条", outcomes)
        self.assertIn("当前全局路线裁决（第205轮）", roadmap)
        self.assertIn("不自动开始第205轮", roadmap)
        self.assertIn("| 207 |", theorem_index)
        self.assertIn("第201轮-2026-12-08.md", theorem_index)
        self.assertIn("第202轮聚焦验收记录", reproduction)
        self.assertIn(EXPECTED_SHA256, reproduction)
        self.assertIn("定理207.1", theorem)
        self.assertIn("3+3\\to6", theorem)
        self.assertIn("不自动开始第202轮", theorem)
        self.assertIn("开始第201轮", log)
        self.assertIn(EXPECTED_SHA256, log)

    def test_12_summary_boundaries_and_old_fixed_hashes(self) -> None:
        summary = self.result["summary"]
        self.assertEqual(summary["saved_confluence_records_including_separate_replay_sections"], 76)
        self.assertEqual(summary["saved_all_member_path_records_including_separate_replay_sections"], 912)
        self.assertEqual(summary["strict_inverse_checks_in_replay_and_minimal_sections"], 780)
        self.assertFalse(summary["five_output_families_one_common_row_composition_possible"])
        self.assertFalse(summary["general_actual_fibers_claimed_exactly_sextuple"])
        self.assertFalse(summary["area_nine_classified_for_arbitrary_order"])
        self.assertFalse(summary["area_ten_classified_for_arbitrary_order"])
        self.assertFalse(summary["original_problem_solved"])
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["natural_area_partner_excluded"])
        expected = {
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
