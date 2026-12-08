#!/usr/bin/env python3
"""Focused Round 199 tests for noninert confluence and quadruple weighting."""
from __future__ import annotations

import ast
from collections import Counter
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

from typeb.transport import inert_corner_collision_propagation as binary
from typeb.transport import nonbinary_inert_fiber_propagation as ternary
from typeb.transport import noninert_core_confluence as confluence

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/noninert-core-confluence.json"
INDEPENDENT = ROOT / "测试/只读非惰性核心汇流验证.py"
EXPECTED_SIZE = 997751
EXPECTED_SHA256 = "36cb42c49c6b1efc7a575df82c55d45e21faf7a9a33fc120207f054eafe25012"
ROUND198_SHA256 = "27ee559a6c6a285422ac81062355f32e06d20ff300ce9f83a9fe81002dc187e3"
ROUND197_SHA256 = "e77e0ca58edc3babfb0d89872c32880a92b1def5cbfc9b6d8c37b9b417438f25"
ROUND196_SHA256 = "1f61479f28e024384e25d46364dbc8b620a6d3f9e3a012787fbb25d56d61be6b"
ROUND195_SHA256 = "d1f7b2e368d9fe7030564841cc4acb9a73e7c91fff83a0f66b034fe4a9990390"
ROUND194_SHA256 = "7f1e660783fe247841c09dc166429549786678d50b871f0d2f950c05ea1519bd"
ROUND193_SHA256 = "5d6e63a8859535fc282c4791ef86839507ec107b4ae8154f2064bf462f341a46"
ROUND192_SHA256 = "19c2f9899b5d78c2573676b536cfe55bf1c61feb5301644d17dd245b77b430f3"
ROUND191_SHA256 = "7cc2897a609fb904f2c95fcdcdef6f4dcc6e3447c33170bfb9b1842a7809f565"
BASE_REGISTRY_SHA256 = "7749a207ea2932e451196b3f84129224e599d7379cb0f77efa16a290489f641b"
BASE_OVERVIEW_SHA256 = "4c0fa68f7cb61d203c89eb2431b55d6e035c6f22351033cd1d655919a02dd503"


def run_python(relative: str, *args: str, optimized: bool = False,
               with_source: bool = True) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    if with_source:
        env["PYTHONPATH"] = str(ROOT / "src")
    else:
        env.pop("PYTHONPATH", None)
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend((str(ROOT / relative), *args))
    return subprocess.run(command, cwd=ROOT, env=env, capture_output=True, timeout=300)


def run_module(module: str, *args: str, optimized: bool = False) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(("-m", module, *args))
    return subprocess.run(command, cwd=ROOT, env=env, capture_output=True, timeout=300)


class Round199NoninertConfluenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_complete_rebuild_and_target_separation(self) -> None:
        self.assertEqual(len(self.raw), EXPECTED_SIZE)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(self.raw, confluence.canonical_bytes(self.result))
        rebuilt = confluence.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(confluence.canonical_bytes(rebuilt), self.raw)
        report = confluence.verify_witness()
        self.assertEqual((report["round"], report["bytes"], report["sha256"]),
                         (199, EXPECTED_SIZE, EXPECTED_SHA256))
        metadata = self.result["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_formal_witnesses_modified"])
        self.assertTrue(metadata["packaging_deferred_until_after_round_205"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读非惰性核心汇流验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_all_confluence_replays_have_two_seed_keys_and_one_merged_key(self) -> None:
        records = self.result["noninert_confluence_replays"]
        self.assertEqual(len(records), 54)
        cells = {}
        for record in records:
            n, area = record["order"], record["merged_area"]
            rows = tuple(record["padding_rows"])
            k = n - 10
            self.assertIn(rows, confluence.confluence_padding_choices(n, len(rows)))
            self.assertEqual((record["seed_area"], area), (7 + len(rows), 8 + len(rows)))
            self.assertEqual(record["shared_noninert_row"], k)
            self.assertFalse(record["is_round197_common_inert_propagation"])
            self.assertEqual(record["near_seed_distance_from_shared_row_to_support"], 1)
            self.assertEqual(record["far_seed_distance_from_shared_row_to_support"], 3)
            self.assertEqual(len(record["seed_members"]), 4)
            self.assertEqual(len(record["merged_members"]), 4)
            self.assertEqual(len({row["word"] for row in
                                  record["seed_members"] + record["merged_members"]}), 8)
            self.assertEqual(len(record["seed_constructed_keys"]), 2)
            self.assertEqual(len({tuple(row["descent_positions"]) for row in
                                  record["seed_members"]}), 2)
            merged = record["merged_constructed_key"]
            self.assertEqual(merged["constructed_family_size"], 4)
            self.assertEqual(merged["proved_actual_global_fiber_size_at_least"], 4)
            self.assertFalse(merged["actual_global_fiber_size_claimed"])
            expected_zero = (set(rows) | {row + 1 for row in rows} |
                             {k, k + 1, k + 3, k + 5, k + 6, k + 8})
            expected_even = {2 * row + 2 for row in rows} | {2 * k + 2, 2 * k + 12}
            self.assertEqual(set(merged["common_odd_zero_rows"]), expected_zero)
            self.assertEqual(set(merged["common_even_descent_positions"]), expected_even)
            self.assertEqual((record["constructed_seed_deficit"],
                              record["constructed_merged_deficit"],
                              record["confluence_deficit_gain"]), (2, 3, 1))
            self.assertFalse(record["general_fiber_claimed_exactly_quadruple"])
            cells.setdefault((n, area), set()).add(tuple(merged["descent_positions"]))
        self.assertEqual(len(cells), 20)
        for (n, area), keys in cells.items():
            self.assertEqual(len(keys), confluence.quadruple_bound(n, area))

    def test_04_noninert_increment_differs_between_near_and_far(self) -> None:
        for n, rows in ((10, ()), (14, (0, 2))):
            with self.subTest(n=n, rows=rows):
                record = confluence.confluence_record(n, rows)
                k = n - 10
                for seed, merged in zip(record["seed_members"], record["merged_members"]):
                    expected = {k} if seed["x_offset_from_k"] == 1 else {k, k + 1}
                    self.assertEqual(set(merged["odd_zero_rows"]) -
                                     set(seed["odd_zero_rows"]), expected)
                    self.assertEqual(set(merged["even_descent_positions"]) -
                                     set(seed["even_descent_positions"]), {2 * k + 2})
                    self.assertEqual(merged["area"], seed["area"] + 1)
                    self.assertTrue(seed["strict_inverse_checked"])
                    self.assertTrue(merged["strict_inverse_checked"])
                near, far = record["seed_constructed_keys"]
                self.assertIn(k + 1, near["common_odd_zero_rows"])
                self.assertNotIn(k + 1, far["common_odd_zero_rows"])
                self.assertEqual(near["common_even_descent_positions"],
                                 far["common_even_descent_positions"])

    def test_05_binomial_area_band_minimal_and_high_order_boundaries(self) -> None:
        for n in range(10, 31):
            for added in range(0, 6):
                choices = confluence.confluence_padding_choices(n, added)
                area = 8 + added
                if n >= 2 * area - 6:
                    self.assertEqual(len(choices), confluence.quadruple_bound(n, area))
                    self.assertEqual(len(choices), math.comb(n - area - 2, added))
            maximum_area = (n + 6) // 2
            self.assertGreaterEqual(confluence.quadruple_bound(n, maximum_area), 1)
        for area in range(8, 21):
            n = 2 * area - 6
            self.assertEqual(confluence.quadruple_bound(n, area), 1)
            self.assertEqual(confluence.canonical_quadruple_padding_rows(area),
                             tuple(range(0, 2 * (area - 8), 2)))
        self.assertEqual(confluence.quadruple_bound(10, 9), 0)
        minimal = self.result["minimal_order_area_replays"]
        self.assertEqual(len(minimal), 13)
        for area, record in zip(range(8, 21), minimal):
            self.assertEqual((record["order"], record["merged_area"]), (2 * area - 6, area))
            self.assertEqual(record["padding_rows"],
                             list(confluence.canonical_quadruple_padding_rows(area)))
            self.assertTrue(record["minimal_order_for_this_general_construction"])
        high = self.result["high_order_selected_replays"]
        self.assertEqual(len(high), 11)
        self.assertEqual(Counter(row["order"] for row in high), {50: 5, 1000: 6})
        for record in high:
            self.assertFalse(record["full_area_fiber_enumerated"])
            self.assertFalse(record["strict_partition_inverse_replayed"])
            self.assertEqual(record["arithmetic_quadruple_bound"],
                             confluence.quadruple_bound(record["order"], record["merged_area"]))
            for member in record["seed_members"] + record["merged_members"]:
                self.assertFalse(member["strict_inverse_checked"])
                self.assertNotIn("strict_partition", member)

    def test_06_three_constructed_key_families_are_pairwise_disjoint(self) -> None:
        rows = self.result["mixed_binary_ternary_quadruple_cell_separation"]
        self.assertEqual(len(rows), 20)
        self.assertEqual(sum(row["binary_constructed_key_count"] for row in rows), 155)
        self.assertEqual(sum(row["ternary_constructed_key_count"] for row in rows), 51)
        self.assertEqual(sum(row["quadruple_constructed_key_count"] for row in rows), 54)
        for row in rows:
            n, area = row["order"], row["area"]
            m = area - 8
            self.assertEqual(row["binary_constructed_key_count"], binary.padding_bound(n, area))
            self.assertEqual(row["ternary_constructed_key_count"], ternary.triple_bound(n, area))
            self.assertEqual(row["quadruple_constructed_key_count"],
                             confluence.quadruple_bound(n, area))
            self.assertEqual((row["binary_even_descent_count"],
                              row["quadruple_even_descent_count"]), (m + 5, m + 2))
            self.assertEqual(row["binary_and_quadruple_maximum_even_descent"], 2 * n - 8)
            self.assertEqual(row["ternary_maximum_even_descent"], 2 * n - 4)
            self.assertTrue(row["all_three_constructed_key_sets_pairwise_disjoint"])
            self.assertEqual(row["cardinality_weighted_deficit_lower_bound_in_cell"],
                             row["binary_constructed_key_count"] +
                             2 * row["ternary_constructed_key_count"] +
                             3 * row["quadruple_constructed_key_count"])
            self.assertFalse(row["actual_full_fibers_enumerated"])
        # Direct replay in one mixed cell, independent of the saved boolean.
        n, area = 14, 10
        binary_keys = {tuple(binary.signature_from_components(n, *confluence.binary_components(n, f)))
                       for f in binary.padding_choices(n, area - 4)}
        ternary_keys = {tuple(binary.signature_from_components(n, *ternary.hhh_components(n, f)))
                        for f in ternary.triple_padding_choices(n, area - 6)}
        quadruple_keys = {tuple(binary.signature_from_components(n, *confluence.confluence_components(n, f)))
                          for f in confluence.confluence_padding_choices(n, area - 8)}
        self.assertTrue(binary_keys.isdisjoint(ternary_keys))
        self.assertTrue(binary_keys.isdisjoint(quadruple_keys))
        self.assertTrue(ternary_keys.isdisjoint(quadruple_keys))

    def test_07_order_ten_full_census_and_finite_exact_saturation(self) -> None:
        census = self.result["order_ten_exact_path_census"]
        self.assertEqual(census["all_shifted_ballot_paths_at_order"], 184756)
        self.assertEqual(census["areas_fully_censused"], [7, 8])
        expected = [
            (7, 1220, 1101, 119, [(1, 989), (2, 105), (3, 7)]),
            (8, 1657, 1435, 222, [(1, 1235), (2, 181), (3, 16), (4, 3)]),
        ]
        for row, wanted in zip(census["area_census"], expected):
            area, paths, keys, deficit, histogram = wanted
            self.assertEqual((row["area"], row["path_count"], row["key_count"],
                              row["key_deficit"]), (area, paths, keys, deficit))
            self.assertEqual([(item["fiber_size"], item["key_count"])
                              for item in row["fiber_size_histogram"]], histogram)
            self.assertTrue(row["complete_for_this_order_and_area"])
        self.assertEqual(len(census["seed_exact_global_fibers"]), 2)
        self.assertTrue(all(row["actual_global_fiber_size"] == 2 and len(row["words"]) == 2
                            for row in census["seed_exact_global_fibers"]))
        merged = census["merged_exact_global_fiber"]
        self.assertEqual(merged["actual_global_fiber_size"], 4)
        self.assertEqual(len(merged["words"]), 4)
        self.assertFalse(census["other_orders_or_areas_classified"])
        self.assertFalse(census["general_arbitrary_order_saturation_claimed"])

    def test_08_tamper_overwrite_refusal_and_optimized_main_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            confluence.write_new(self.result, path)
            with self.assertRaises(confluence.VerificationError):
                confluence.write_new(self.result, path)
            changed = json.loads(path.read_text(encoding="utf-8"))
            changed["summary"]["original_problem_solved"] = True
            path.write_bytes(confluence.canonical_bytes(changed))
            with self.assertRaises(confluence.VerificationError):
                confluence.verify_witness(path)
        optimized = run_module("typeb.transport.noninert_core_confluence",
                               "--verify", optimized=True)
        self.assertEqual(optimized.returncode, 2)

    def test_09_registry_combined_counts_and_witness_attribution(self) -> None:
        base_path = ROOT / "主张登记.yaml"
        overview_path = ROOT / "成果.md"
        self.assertEqual(hashlib.sha256(base_path.read_bytes()).hexdigest(), BASE_REGISTRY_SHA256)
        self.assertEqual(hashlib.sha256(overview_path.read_bytes()).hexdigest(), BASE_OVERVIEW_SHA256)
        base = yaml.safe_load(base_path.read_text(encoding="utf-8"))
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(base["snapshot"]["through_round"], 186)
        self.assertEqual(len(base["claims"]), 300)
        self.assertEqual(registry["snapshot"]["through_round"], 205)
        self.assertEqual([claim["id"] for claim in registry["claims"]],
                         [f"T{number}" for number in range(287, 347)])
        self.assertTrue(all(not claim["conditional_target"] for claim in registry["claims"]))
        for index, claim in enumerate(registry["claims"]):
            self.assertEqual(claim["reads_target_coefficients"], index == 7)
        expected_dependencies = [
            ["T123", "T298", "T316", "T319"],
            ["T317", "T318", "T320", "T321", "T322"],
            ["T321", "T322", "T323"],
        ]
        for claim, dependencies in zip(registry["claims"][35:38], expected_dependencies):
            self.assertEqual(claim["depends_on"], dependencies)
            self.assertEqual(claim["witnesses"][0]["path"],
                             "见证/运输/noninert-core-confluence.json")
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
        checked = run_python("测试/检查登记02.py")
        self.assertEqual(checked.returncode, 0, checked.stderr.decode())
        report = json.loads(checked.stdout)
        self.assertEqual((report["combined_claims"],
                          report["segment_witness_hash_records_checked"],
                          report["through_round"]), (360, 60, 205))
        base_checked = run_python("测试/检查登记.py")
        self.assertEqual(base_checked.returncode, 0, base_checked.stderr.decode())
        base_report = json.loads(base_checked.stdout)
        self.assertEqual((base_report["claims_checked"],
                          base_report["witness_hash_records_checked"]), (300, 294))

    def test_10_documentation_navigation_and_quick_entries(self) -> None:
        document = (ROOT / "文档/定理/非惰性核心汇流.md").read_text(encoding="utf-8")
        for text in ("第205节", "定理205.1", "定理205.2", "引理205.3", "定理205.4",
                     "非惰性", "不自动开始第200轮", "第205轮"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读非惰性核心汇流验证.py")', quick)
        self.assertIn('run("-m", "typeb.transport.noninert_core_confluence", "--verify")', quick)
        for path, text in (
            (ROOT / "README.md", "当前正式成果到第205轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第199轮"),
            (ROOT / "文档/路线图02.md", "当前全局路线裁决（第205轮）"),
            (ROOT / "文档/定理/README02.md", "非惰性核心汇流.md"),
            (ROOT / "文档/复现02.md", "第199轮聚焦验收记录"),
            (ROOT / "思维过程/第199轮-2026-12-08.md", "第199轮"),
        ):
            self.assertIn(text, path.read_text(encoding="utf-8"), str(path))

    def test_11_read_only_scope_boundaries_and_old_fixed_hashes(self) -> None:
        source = INDEPENDENT.read_text(encoding="utf-8")
        tree = ast.parse(source)
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.update(alias.name.split(".")[0] for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported.add(node.module.split(".")[0])
        self.assertLessEqual(imported, {"__future__", "collections", "itertools", "json", "math", "sys"})
        self.assertNotIn("typeb", imported)
        self.assertNotIn("pathlib", imported)
        self.assertNotIn("open(", source)
        main_source = (ROOT / "src/typeb/transport/noninert_core_confluence.py").read_text(encoding="utf-8")
        for text in (main_source, source):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("area_shape_low_order_target_audit", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        theorem = self.result["arbitrary_order_theorem"]
        self.assertFalse(theorem["general_fibers_claimed_exactly_quadruple"])
        self.assertFalse(theorem["five_or_larger_actual_fibers_excluded"])
        self.assertFalse(theorem["area_seven_or_higher_arbitrary_order_classification_claimed"])
        self.assertFalse(theorem["natural_area_partner_constructed_or_excluded"])
        for key in ("saved_target_coefficients_used", "solver_used",
                    "area_seven_classified_for_arbitrary_order",
                    "higher_area_complete_classification_claimed", "high_order_full_fibers_enumerated",
                    "general_actual_fibers_claimed_exactly_quadruple", "natural_area_partner_constructed",
                    "natural_area_partner_excluded", "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved", "complete_target_decomposition_constructed",
                    "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])
        expected = {
            "nonbinary-inert-fiber-propagation.json": (448811, ROUND198_SHA256),
            "inert-corner-collision-propagation.json": (546958, ROUND197_SHA256),
            "area-six-descent-set-collisions.json": (10587569, ROUND196_SHA256),
            "area-six-descent-set-nonbinary.json": (9426804, ROUND195_SHA256),
            "area-five-descent-set-collisions.json": (10486517, ROUND194_SHA256),
            "area-four-descent-set-collisions.json": (2783564, ROUND193_SHA256),
            "area-three-descent-set-completeness.json": (907423, ROUND192_SHA256),
            "area-descent-set-completeness.json": (777463, ROUND191_SHA256),
            "hawkes-self-conjugate-obstruction.json": (
                19376, "d52d0133943aeccbe2cd6bfedd9a66acedd4793fdf3ac8d192167f9282308f41"),
            "central-dyck-cell-fold.json": (
                413659, "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c"),
        }
        for name, fixed in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual((len(raw), hashlib.sha256(raw).hexdigest()), fixed, name)

    def test_12_weighted_deficit_and_saved_record_accounting(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["quadruple_key_count"],
                         "q_a(n)=binomial(n-a-2,a-8) for a>=8 and n>=2a-6; otherwise q_a(n)=0")
        self.assertEqual(theorem["at_least_quadruple_key_lower_bound"], "c_a^{(4+)}(n)>=q_a(n)")
        summary = self.result["summary"]
        saved = summary["saved_confluence_records_including_separate_replay_sections"]
        self.assertEqual(saved, summary["noninert_confluence_records"] +
                         summary["minimal_order_area_records"] +
                         summary["high_order_selected_records"])
        self.assertEqual(saved, 78)
        self.assertEqual(summary["saved_seed_member_path_records_including_separate_replay_sections"], 312)
        self.assertEqual(summary["saved_merged_member_path_records_including_separate_replay_sections"], 312)
        self.assertEqual(summary["saved_all_member_path_records_including_separate_replay_sections"], 624)
        self.assertEqual(summary["strict_inverse_checks_in_replay_and_minimal_sections"], 536)
        self.assertEqual(summary["mixed_all_constructed_keys_checked"], 260)
        for n, area in ((10, 8), (14, 10), (16, 11), (20, 12), (50, 25), (1000, 100)):
            q = confluence.quadruple_bound(n, area)
            b = binary.padding_bound(n, area)
            t = ternary.triple_bound(n, area)
            self.assertGreaterEqual(b + 2 * t + 3 * q, 3 * q)
            self.assertGreaterEqual(q, 1)
        # Separate evidence sections may repeat a mechanism; 78 is not a global class count.


if __name__ == "__main__":
    unittest.main()
