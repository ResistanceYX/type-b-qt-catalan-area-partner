#!/usr/bin/env python3
"""Focused Round 198 tests for nonbinary propagation and weighted key deficit."""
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
from typeb.transport import nonbinary_inert_fiber_propagation as propagation

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/nonbinary-inert-fiber-propagation.json"
INDEPENDENT = ROOT / "测试/只读非二元惰性纤维传播验证.py"
EXPECTED_SIZE = 448811
EXPECTED_SHA256 = "27ee559a6c6a285422ac81062355f32e06d20ff300ce9f83a9fe81002dc187e3"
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


class Round198NonbinaryInertFiberTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_complete_rebuild_and_target_separation(self) -> None:
        self.assertEqual(len(self.raw), EXPECTED_SIZE)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(self.raw, propagation.canonical_bytes(self.result))
        rebuilt = propagation.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(propagation.canonical_bytes(rebuilt), self.raw)
        report = propagation.verify_witness()
        self.assertEqual((report["round"], report["bytes"], report["sha256"]),
                         (198, EXPECTED_SIZE, EXPECTED_SHA256))
        metadata = self.result["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_formal_witnesses_modified"])
        self.assertTrue(metadata["packaging_deferred_until_after_round_205"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读非二元惰性纤维传播验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_all_hhh_padding_replays_and_component_formulas(self) -> None:
        triples = self.result["nonconsecutive_hhh_padding_replays"]
        self.assertEqual(len(triples), 88)
        cells = {}
        for triple in triples:
            n, area = triple["order"], triple["area"]
            rows = tuple(triple["padding_rows"])
            self.assertIn(rows, propagation.triple_padding_choices(n, len(rows)))
            self.assertEqual(area, 6 + len(rows))
            self.assertEqual(triple["seed_code"], "HHH")
            self.assertEqual(triple["single_rows"], [n - 9, n - 6, n - 3])
            self.assertEqual(triple["heavy_choices"], [n - 8, n - 5, n - 2])
            self.assertEqual(len(triple["members"]), 3)
            self.assertEqual(len({member["word"] for member in triple["members"]}), 3)
            self.assertEqual(len({tuple(member["descent_positions"])
                                  for member in triple["members"]}), 1)
            expected_zero = (set(rows) | {row + 1 for row in rows} |
                             {n - 9, n - 8, n - 6, n - 5, n - 3, n - 2})
            expected_even = ({2 * row + 2 for row in rows} |
                             {2 * n - 16, 2 * n - 10, 2 * n - 4})
            self.assertEqual(set(triple["common_odd_zero_rows"]), expected_zero)
            self.assertEqual(set(triple["common_even_descent_positions"]), expected_even)
            key = triple["constructed_collision_key"]
            self.assertEqual(key["constructed_family_size"], 3)
            self.assertEqual(key["proved_actual_global_fiber_size_at_least"], 3)
            self.assertFalse(key["actual_global_fiber_size_claimed"])
            self.assertTrue(triple["constructed_triple_not_an_exhaustive_fiber_classification"])
            for member in triple["members"]:
                self.assertEqual(member["area"], area)
                self.assertTrue(member["strict_inverse_checked"])
                self.assertTrue(member["strict_vector_validated"])
            cells.setdefault((n, area), set()).add(tuple(key["descent_positions"]))
        self.assertEqual(len(cells), 25)
        for (n, area), signatures in cells.items():
            self.assertEqual(len(signatures), propagation.triple_bound(n, area))
        self.assertEqual(sum(map(len, cells.values())), 88)

    def test_04_finite_family_single_corner_propagation_increments(self) -> None:
        old = propagation.padding_triple(11, ())
        new = propagation.padding_triple(11, (0,))
        self.assertEqual((old["area"], new["area"]), (6, 7))
        self.assertEqual(len({member["word"] for member in new["members"]}), 3)
        for before, after in zip(old["members"], new["members"]):
            self.assertEqual(before["heavy_choice"], after["heavy_choice"])
            self.assertEqual(set(after["odd_zero_rows"]) -
                             set(before["odd_zero_rows"]), {0, 1})
            self.assertEqual(set(after["even_descent_positions"]) -
                             set(before["even_descent_positions"]), {2})
            self.assertEqual(after["descent_positions"], new["members"][0]["descent_positions"])
            self.assertEqual(after["area"], before["area"] + 1)
            self.assertTrue(after["strict_inverse_checked"])

    def test_05_binomial_area_band_minimal_and_high_order_boundaries(self) -> None:
        for n in range(9, 31):
            for added in range(0, 6):
                choices = propagation.triple_padding_choices(n, added)
                area = 6 + added
                if n >= 2 * area - 3:
                    self.assertEqual(len(choices), propagation.triple_bound(n, area))
                    self.assertEqual(len(choices), math.comb(n - area - 3, added))
            maximum_area = (n + 3) // 2
            self.assertGreaterEqual(propagation.triple_bound(n, maximum_area), 1)
        for area in range(6, 21):
            n = 2 * area - 3
            self.assertEqual(propagation.triple_bound(n, area), 1)
            self.assertEqual(propagation.canonical_triple_padding_rows(area),
                             tuple(range(0, 2 * (area - 6), 2)))
        self.assertEqual(propagation.triple_bound(9, 7), 0)
        minimal = self.result["minimal_order_area_replays"]
        self.assertEqual(len(minimal), 15)
        for area, triple in zip(range(6, 21), minimal):
            self.assertEqual((triple["order"], triple["area"]), (2 * area - 3, area))
            self.assertEqual(triple["padding_rows"],
                             list(propagation.canonical_triple_padding_rows(area)))
            self.assertTrue(triple["minimal_order_for_this_general_construction"])
            self.assertTrue(all(member["strict_inverse_checked"] for member in triple["members"]))
        high = self.result["high_order_selected_replays"]
        self.assertEqual(len(high), 11)
        self.assertEqual(Counter(triple["order"] for triple in high), {50: 5, 1000: 6})
        for triple in high:
            self.assertFalse(triple["full_area_fiber_enumerated"])
            self.assertFalse(triple["strict_partition_inverse_replayed"])
            self.assertEqual(triple["arithmetic_triple_bound"],
                             propagation.triple_bound(triple["order"], triple["area"]))
            for member in triple["members"]:
                self.assertFalse(member["strict_inverse_checked"])
                self.assertNotIn("strict_partition", member)


    def test_06_mixed_cells_have_strictly_disjoint_constructed_keys(self) -> None:
        rows = self.result["mixed_binary_ternary_cell_separation"]
        self.assertEqual(len(rows), 25)
        self.assertEqual(sum(row["binary_constructed_key_count"] for row in rows), 530)
        self.assertEqual(sum(row["ternary_constructed_key_count"] for row in rows), 88)
        for row in rows:
            n, area = row["order"], row["area"]
            self.assertEqual(row["binary_constructed_key_count"], binary.padding_bound(n, area))
            self.assertEqual(row["ternary_constructed_key_count"], propagation.triple_bound(n, area))
            self.assertEqual(row["binary_maximum_even_descent"], 2 * n - 8)
            self.assertEqual(row["ternary_maximum_even_descent"], 2 * n - 4)
            self.assertEqual(row["collision_key_lower_bound_in_cell"],
                             row["binary_constructed_key_count"] +
                             row["ternary_constructed_key_count"])
            self.assertEqual(row["cardinality_weighted_deficit_lower_bound_in_cell"],
                             row["binary_constructed_key_count"] +
                             2 * row["ternary_constructed_key_count"])
            self.assertTrue(row["constructed_key_sets_disjoint"])
            self.assertFalse(row["actual_full_fibers_enumerated"])
        # One direct mixed-cell replay, independent of the saved boolean.
        n, area = 11, 7
        binary_keys = {tuple(binary.padding_pair(n, choice)["constructed_collision_key"]
                             ["descent_positions"])
                       for choice in binary.padding_choices(n, area - 4)}
        ternary_keys = {tuple(propagation.padding_triple(n, choice)["constructed_collision_key"]
                              ["descent_positions"])
                        for choice in propagation.triple_padding_choices(n, area - 6)}
        self.assertTrue(binary_keys.isdisjoint(ternary_keys))
        self.assertEqual((len(binary_keys), len(ternary_keys)), (1, 1))

    def test_07_area_six_exact_formula_consistency_is_not_replacement(self) -> None:
        rows = self.result["old_area_six_exact_formula_consistency"]
        self.assertEqual(len(rows), 12)
        self.assertEqual([row["order"] for row in rows], list(range(9, 21)))
        for row in rows:
            n = row["order"]
            exact_binary = (3 * n * n - 25 * n + 44) // 2
            constructed = binary.padding_bound(n, 6)
            self.assertEqual(row["binary_constructed_key_lower_bound"], constructed)
            self.assertEqual(row["ternary_constructed_key_lower_bound"], 1)
            self.assertEqual(row["proved_exact_binary_collision_class_count"], exact_binary)
            self.assertEqual(row["proved_exact_collision_class_count"], exact_binary + 1)
            self.assertEqual(row["proved_exact_key_deficit"], exact_binary + 2)
            self.assertEqual(row["combined_collision_key_lower_bound"], constructed + 1)
            self.assertEqual(row["combined_weighted_deficit_lower_bound"], constructed + 2)
            self.assertEqual(row["exact_collision_count_minus_new_bound"], (n - 6) * (n + 1))
            self.assertEqual(row["exact_deficit_minus_new_bound"], (n - 6) * (n + 1))
            self.assertFalse(row["old_exact_formulas_replaced"])

    def test_08_tamper_overwrite_refusal_and_optimized_main_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            propagation.write_new(self.result, path)
            with self.assertRaises(propagation.VerificationError):
                propagation.write_new(self.result, path)
            changed = json.loads(path.read_text(encoding="utf-8"))
            changed["summary"]["original_problem_solved"] = True
            path.write_bytes(propagation.canonical_bytes(changed))
            with self.assertRaises(propagation.VerificationError):
                propagation.verify_witness(path)
        optimized = run_module("typeb.transport.nonbinary_inert_fiber_propagation",
                               "--verify", optimized=True)
        self.assertEqual(optimized.returncode, 2)

    def test_09_registry_combined_counts_and_witness_attribution(self) -> None:
        base_path = ROOT / "主张登记.yaml"
        overview_path = ROOT / "成果.md"
        self.assertEqual(hashlib.sha256(base_path.read_bytes()).hexdigest(),
                         BASE_REGISTRY_SHA256)
        self.assertEqual(hashlib.sha256(overview_path.read_bytes()).hexdigest(),
                         BASE_OVERVIEW_SHA256)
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
            ["T311", "T316"],
            ["T318", "T319"],
            ["T315", "T317", "T318", "T319", "T320"],
        ]
        for claim, dependencies in zip(registry["claims"][32:35], expected_dependencies):
            self.assertEqual(claim["depends_on"], dependencies)
            self.assertEqual(claim["witnesses"][0]["path"],
                             "见证/运输/nonbinary-inert-fiber-propagation.json")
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
        document = (ROOT / "文档/定理/非二元惰性纤维传播.md").read_text(encoding="utf-8")
        for text in ("第204节", "定理204.1", "定理204.2", "定理204.3", "定理204.5",
                     "构造三元", "不自动开始第199轮", "第205轮"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读非二元惰性纤维传播验证.py")', quick)
        self.assertIn('run("-m", "typeb.transport.nonbinary_inert_fiber_propagation", "--verify")',
                      quick)
        for path, text in (
            (ROOT / "README.md", "当前正式成果到第205轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第198轮"),
            (ROOT / "文档/路线图02.md", "当前全局路线裁决（第205轮）"),
            (ROOT / "文档/定理/README02.md", "非二元惰性纤维传播.md"),
            (ROOT / "文档/复现02.md", "第198轮聚焦验收记录"),
            (ROOT / "思维过程/第198轮-2026-12-08.md", "第198轮"),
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
        self.assertLessEqual(imported,
                             {"__future__", "collections", "itertools", "json", "math", "sys"})
        self.assertNotIn("typeb", imported)
        self.assertNotIn("pathlib", imported)
        self.assertNotIn("open(", source)
        main_source = (ROOT /
                       "src/typeb/transport/nonbinary_inert_fiber_propagation.py").read_text(
                           encoding="utf-8")
        for text in (main_source, source):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("area_shape_low_order_target_audit", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        theorem = self.result["arbitrary_order_theorem"]
        self.assertTrue(theorem["constructed_fibers_are_not_claimed_to_be_exactly_ternary"])
        self.assertFalse(theorem["larger_actual_fibers_excluded"])
        self.assertFalse(theorem["area_seven_or_higher_complete_classification_claimed"])
        self.assertFalse(theorem["old_area_six_exact_formulas_replaced"])
        self.assertFalse(theorem["natural_area_partner_constructed_or_excluded"])
        for key in ("saved_target_coefficients_used", "solver_used", "area_seven_classified",
                    "higher_area_complete_classification_claimed", "high_order_full_fibers_enumerated",
                    "actual_fibers_claimed_exactly_ternary", "natural_area_partner_constructed",
                    "natural_area_partner_excluded", "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])
        expected = {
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
        self.assertEqual(theorem["area_six_exact_minus_combined_bounds"],
                         "(n-6)(n+1) for n>=9")
        for n in (9, 10, 12, 16, 20, 50, 1000):
            exact = (3 * n * n - 25 * n + 44) // 2
            constructed = binary.padding_bound(n, 6)
            self.assertEqual(exact - constructed, (n - 6) * (n + 1))
            self.assertGreaterEqual(exact + 2, constructed + 2 * propagation.triple_bound(n, 6))
        summary = self.result["summary"]
        saved = summary["saved_constructed_triple_records_including_separate_replay_sections"]
        self.assertEqual(saved, summary["hhh_padding_triples"] +
                         summary["minimal_order_area_triples"] +
                         summary["high_order_selected_triples"])
        self.assertEqual(saved, 114)
        self.assertEqual(summary["saved_member_path_records_including_separate_replay_sections"],
                         3 * saved)
        self.assertEqual(summary["strict_inverse_checks_in_padding_and_minimal_sections"], 309)
        self.assertEqual(summary["mixed_all_constructed_keys_checked"], 618)
        # Separate evidence sections may repeat a mechanism; 114 is not a global class count.


if __name__ == "__main__":
    unittest.main()
