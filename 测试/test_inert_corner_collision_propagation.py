#!/usr/bin/env python3
"""Focused Round 197 tests for inert-corner propagation and padding bounds."""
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

from typeb.transport import inert_corner_collision_propagation as propagation

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/inert-corner-collision-propagation.json"
INDEPENDENT = ROOT / "测试/只读惰性删角碰撞传播验证.py"
EXPECTED_SIZE = 546958
EXPECTED_SHA256 = "e77e0ca58edc3babfb0d89872c32880a92b1def5cbfc9b6d8c37b9b417438f25"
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


class Round197InertCornerCollisionTests(unittest.TestCase):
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
                         (197, EXPECTED_SIZE, EXPECTED_SHA256))
        metadata = self.result["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_formal_witnesses_modified"])
        self.assertTrue(metadata["packaging_deferred_until_after_round_205"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读惰性删角碰撞传播验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_complete_decoration_parameter_box_and_strict_inverses(self) -> None:
        scan = self.result["decoration_parameter_scan"]
        records = scan["records"]
        self.assertEqual(scan["orders"], list(range(2, 8)))
        self.assertEqual(scan["maximum_area"], 7)
        self.assertEqual(len(records), 736)
        self.assertEqual(scan["legal_decoration_count"], 736)
        self.assertEqual(sum(not row["heavy_rows"] for row in records), 246)
        self.assertEqual(sum(bool(row["heavy_rows"]) for row in records), 490)
        self.assertTrue(scan["all_signatures_match_complete_parity_formula"])
        self.assertTrue(scan["all_words_match_strict_partition_inverse"])
        self.assertTrue(scan["complete_for_stated_decoration_parameter_box_only"])
        self.assertTrue(scan["not_a_complete_shifted_ballot_path_census"])
        for row in records:
            support = tuple(row["support_rows"])
            heavy = tuple(row["heavy_rows"])
            self.assertEqual(row["area"], len(support) + len(heavy))
            zero, even = propagation.decorated_components(row["order"], support, heavy)
            self.assertEqual(row["odd_zero_rows"], sorted(zero))
            self.assertEqual(row["even_descent_positions"], sorted(even))
            self.assertEqual(row["descent_positions"],
                             propagation.signature_from_components(row["order"], zero, even))
            self.assertTrue(row["strict_inverse_checked"])
            self.assertTrue(row["strict_vector_validated"])

    def test_04_even_formula_removes_heavy_row_and_successor(self) -> None:
        n, support, heavy = 8, (1, 2, 3, 6), (2,)
        zero, even = propagation.decorated_components(n, support, heavy)
        self.assertNotIn(6, even)  # 2*h+2 for h=2
        self.assertNotIn(8, even)  # 2*(h+1)+2, the essential A+1 correction
        self.assertEqual(even, {4, 14})  # 4 is the legitimate ordinary row h-1 contribution
        self.assertEqual(zero, {1, 2, 4, 6, 7})
        actual = propagation.decorated_record(n, support, heavy)
        self.assertEqual(actual["descent_positions"],
                         propagation.signature_from_components(n, zero, even))

    def test_05_single_corner_propagation_has_exact_component_increments(self) -> None:
        n = 10
        left = ((5, 6, 7), (6,))
        right = ((5, 8, 9), (8,))
        row = 0
        self.assertTrue(propagation.isolated_nonterminal_row(
            n, (left[0], right[0]), row))
        old_first = propagation.decorated_record(n, *left)
        old_second = propagation.decorated_record(n, *right)
        self.assertEqual(old_first["descent_positions"], old_second["descent_positions"])
        new = propagation.propagate_decorated_pair(n, left, right, row)
        self.assertEqual((new["old_area"], new["new_area"]), (4, 5))
        self.assertNotEqual(new["first"]["word"], new["second"]["word"])
        self.assertEqual(new["first"]["descent_positions"],
                         new["second"]["descent_positions"])
        for old, augmented in ((old_first, new["first"]), (old_second, new["second"])):
            self.assertEqual(set(augmented["odd_zero_rows"]) -
                             set(old["odd_zero_rows"]), {0, 1})
            self.assertEqual(set(augmented["even_descent_positions"]) -
                             set(old["even_descent_positions"]), {2})
            self.assertEqual(augmented["area"], old["area"] + 1)
            self.assertTrue(augmented["strict_inverse_checked"])
        self.assertTrue(new["strictly_legal_augmentation_checked"])

    def test_06_padding_replays_have_distinct_constructed_keys_only(self) -> None:
        pairs = self.result["nonconsecutive_padding_replays"]
        self.assertEqual(len(pairs), 88)
        cells = {}
        for pair in pairs:
            n, area = pair["order"], pair["area"]
            rows = tuple(pair["padding_rows"])
            self.assertIn(rows, propagation.padding_choices(n, len(rows)))
            self.assertEqual(area, 4 + len(rows))
            self.assertEqual(pair["seed_code"], "00101")
            self.assertNotEqual(pair["first"]["word"], pair["second"]["word"])
            self.assertEqual(pair["first"]["descent_positions"],
                             pair["second"]["descent_positions"])
            expected_zero = (set(rows) | {row + 1 for row in rows} |
                             {n - 5, n - 4, n - 2})
            expected_even = {2 * row + 2 for row in rows} | {2 * n - 8}
            self.assertEqual(set(pair["common_odd_zero_rows"]), expected_zero)
            self.assertEqual(set(pair["common_even_descent_positions"]), expected_even)
            key = pair["constructed_collision_key"]
            self.assertEqual(key["constructed_pair_size"], 2)
            self.assertFalse(key["actual_global_fiber_size_claimed"])
            self.assertTrue(pair["constructed_pair_not_an_exhaustive_fiber_classification"])
            self.assertTrue(pair["first"]["strict_inverse_checked"])
            self.assertTrue(pair["second"]["strict_inverse_checked"])
            cells.setdefault((n, area), set()).add(tuple(key["descent_positions"]))
        for (n, area), signatures in cells.items():
            self.assertEqual(len(signatures), propagation.padding_bound(n, area))
        self.assertEqual(sum(map(len, cells.values())), 88)

    def test_07_binomial_bound_area_band_minimal_and_high_order_boundaries(self) -> None:
        for n in range(5, 31):
            for added in range(0, 6):
                choices = propagation.padding_choices(n, added)
                area = 4 + added
                if n >= 2 * area - 3:
                    self.assertEqual(len(choices), propagation.padding_bound(n, area))
                    self.assertEqual(len(choices), math.comb(n - area - 1, added))
            maximum_area = (n + 3) // 2
            self.assertGreaterEqual(propagation.padding_bound(n, maximum_area), 1)
        for area in range(4, 21):
            n = 2 * area - 3
            self.assertEqual(propagation.padding_bound(n, area), 1)
            self.assertEqual(propagation.canonical_padding_rows(area),
                             tuple(range(0, 2 * (area - 4), 2)))
        self.assertEqual(propagation.padding_bound(6, 5), 0)
        minimal = self.result["minimal_order_area_replays"]
        self.assertEqual(len(minimal), 17)
        for area, pair in zip(range(4, 21), minimal):
            self.assertEqual((pair["order"], pair["area"]), (2 * area - 3, area))
            self.assertEqual(pair["padding_rows"],
                             list(propagation.canonical_padding_rows(area)))
            self.assertTrue(pair["minimal_order_for_this_general_construction"])
            self.assertTrue(pair["first"]["strict_inverse_checked"])
        high = self.result["high_order_selected_replays"]
        self.assertEqual(len(high), 13)
        self.assertEqual(Counter(pair["order"] for pair in high), {50: 6, 1000: 7})
        for pair in high:
            self.assertFalse(pair["full_area_fiber_enumerated"])
            self.assertFalse(pair["strict_partition_inverse_replayed"])
            self.assertFalse(pair["first"]["strict_inverse_checked"])
            self.assertFalse(pair["second"]["strict_inverse_checked"])
            self.assertNotIn("strict_partition", pair["first"])
            self.assertEqual(pair["arithmetic_padding_bound"],
                             propagation.padding_bound(pair["order"], pair["area"]))
        consistency = self.result["old_exact_formula_consistency"]
        self.assertEqual(len(consistency), 42)
        self.assertEqual(Counter(row["area"] for row in consistency), {4: 16, 5: 14, 6: 12})
        for row in consistency:
            n, area = row["order"], row["area"]
            self.assertEqual(row["constructed_lower_bound"], propagation.padding_bound(n, area))
            self.assertGreaterEqual(row["exact_minus_constructed_bound"], 0)
            if area == 4:
                self.assertEqual(row["proved_exact_collision_class_count"], 1)
            elif area == 5:
                self.assertEqual(row["exact_minus_constructed_bound"], n - 2)
            else:
                self.assertEqual(row["exact_minus_constructed_bound"], (n - 6) * (n + 1))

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
        optimized = run_python(
            "src/typeb/transport/inert_corner_collision_propagation.py", "--verify",
            optimized=True)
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
            ["T302", "T305"], ["T306", "T316"],
            ["T306", "T309", "T315", "T317"],
        ]
        for claim, dependencies in zip(registry["claims"][29:32], expected_dependencies):
            self.assertEqual(claim["depends_on"], dependencies)
            self.assertEqual(claim["witnesses"][0]["path"],
                             "见证/运输/inert-corner-collision-propagation.json")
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
        document = (ROOT / "文档/定理/惰性删角碰撞传播.md").read_text(encoding="utf-8")
        for text in ("第203节", "引理203.1", "定理203.2", "定理203.4",
                     "构造键", "不自动开始第198轮", "第205轮"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读惰性删角碰撞传播验证.py")', quick)
        self.assertIn('run("src/typeb/transport/inert_corner_collision_propagation.py", "--verify")', quick)
        for path, text in (
            (ROOT / "README.md", "当前正式成果到第205轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第197轮"),
            (ROOT / "文档/路线图02.md", "当前全局路线裁决（第205轮）"),
            (ROOT / "文档/定理/README02.md", "惰性删角碰撞传播.md"),
            (ROOT / "文档/复现02.md", "第197轮聚焦验收记录"),
            (ROOT / "思维过程/第197轮-2026-12-08.md", "第197轮"),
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
                       "src/typeb/transport/inert_corner_collision_propagation.py").read_text(
                           encoding="utf-8")
        for text in (main_source, source):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("area_shape_low_order_target_audit", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        theorem = self.result["arbitrary_order_theorem"]
        self.assertTrue(theorem["different_padding_rows_give_different_keys"])
        self.assertTrue(theorem["constructed_fibers_are_not_claimed_to_be_binary"])
        self.assertFalse(theorem["area_seven_or_higher_complete_classification_claimed"])
        self.assertFalse(theorem["outside_stated_range_injective_claimed"])
        self.assertFalse(theorem["global_key_injective_claimed"])
        self.assertFalse(theorem["natural_area_partner_constructed_or_excluded"])
        for key in ("saved_target_coefficients_used", "solver_used", "area_seven_classified",
                    "higher_area_complete_classification_claimed", "high_order_full_fibers_enumerated",
                    "natural_area_partner_constructed", "natural_area_partner_excluded",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])
        expected = {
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

    def test_12_exact_old_formulas_remain_unmodified(self) -> None:
        # The new construction is a lower bound, not a replacement for T306/T309/T315.
        self.assertEqual(self.result["arbitrary_order_theorem"]["area_six_exact_minus_bound"],
                         "(n-6)(n+1) for n>=9")
        for n in (9, 10, 12, 16, 20, 50, 1000):
            exact = (3 * n * n - 25 * n + 44) // 2
            self.assertEqual(exact - propagation.padding_bound(n, 6), (n - 6) * (n + 1))
        summary = self.result["summary"]
        self.assertEqual(summary["saved_constructed_pair_records_including_separate_replay_sections"],
                         summary["padding_pairs"] + summary["minimal_order_area_pairs"] +
                         summary["high_order_selected_pairs"])
        self.assertEqual(summary["saved_constructed_pair_records_including_separate_replay_sections"],
                         118)
        # The three evidence sections may repeat a mechanism; 118 is not a global class count.


if __name__ == "__main__":
    unittest.main()
