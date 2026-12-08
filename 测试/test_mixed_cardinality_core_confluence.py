#!/usr/bin/env python3
"""Round 200 focused acceptance for mixed-cardinality core confluence."""
from __future__ import annotations

import ast
import hashlib
import json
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

from typeb.transport import mixed_cardinality_core_confluence as confluence

WITNESS = ROOT / "见证/运输/mixed-cardinality-core-confluence.json"
INDEPENDENT = ROOT / "测试/只读混合基数核心汇流验证.py"
EXPECTED_SIZE = 1235012
EXPECTED_SHA256 = "fdba20f6bdc3208d2abeffe99c24b11cb1ce277e2faa3d72a5bbe2697bb5057c"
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


class Round200MixedCardinalityCoreConfluenceTests(unittest.TestCase):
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
                         (200, EXPECTED_SIZE, EXPECTED_SHA256))
        metadata = self.result["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_formal_witnesses_modified"])
        self.assertTrue(metadata["packaging_deferred_until_after_round_205"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读混合基数核心汇流验证.py", optimized=optimized)
                self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
                self.assertEqual(done.stdout, self.raw)
                self.assertEqual(done.stderr, b"")
                self.assertEqual(hashlib.sha256(done.stdout).hexdigest(), EXPECTED_SHA256)

    def test_03_fifty_four_mixed_confluence_records(self) -> None:
        rows = self.result["mixed_cardinality_confluence_replays"]
        self.assertEqual(len(rows), 54)
        self.assertEqual(len({(row["order"], row["merged_area"]) for row in rows}), 20)
        direct = confluence.confluence_record(11, ())
        self.assertEqual(direct, rows[0])
        for row in rows:
            m = len(row["padding_rows"])
            self.assertEqual((row["seed_area"], row["merged_area"]), (8 + m, 9 + m))
            self.assertEqual(row["shift_k"], row["order"] - 11)
            self.assertEqual(row["shared_noninert_row"], row["shift_k"])
            self.assertEqual((row["near_seed_distance_from_shared_row_to_support"],
                              row["far_seed_distance_from_shared_row_to_support"]), (1, 3))
            self.assertFalse(row["is_round197_common_inert_propagation"])
            self.assertEqual((row["constructed_seed_path_count"],
                              row["constructed_seed_key_count"],
                              row["constructed_seed_deficit"]), (5, 2, 3))
            self.assertEqual((row["constructed_merged_path_count"],
                              row["constructed_merged_key_count"],
                              row["constructed_merged_deficit"]), (5, 1, 4))
            self.assertEqual(row["confluence_deficit_gain"], 1)
            self.assertFalse(row["general_fiber_claimed_exactly_quintuple"])
            self.assertEqual([key["constructed_family_size"] for key in row["seed_constructed_keys"]],
                             [3, 2])
            self.assertNotEqual(row["seed_constructed_keys"][0]["descent_positions"],
                                row["seed_constructed_keys"][1]["descent_positions"])
            self.assertEqual(row["merged_constructed_key"]["constructed_family_size"], 5)
            self.assertEqual(row["merged_constructed_key"]["proved_actual_global_fiber_size_at_least"], 5)
            self.assertFalse(row["merged_constructed_key"]["actual_global_fiber_size_claimed"])
            self.assertEqual(len(row["seed_members"]), 5)
            self.assertEqual(len(row["merged_members"]), 5)
            self.assertEqual(len({member["word"] for member in row["seed_members"] +
                                  row["merged_members"]}), 10)
            self.assertTrue(all(member["strict_inverse_checked"]
                                for member in row["seed_members"] + row["merged_members"]))

    def test_04_quintuple_count_minimal_orders_and_high_order_boundaries(self) -> None:
        for area in range(9, 31):
            for n in range(1, 70):
                expected = 0
                if n >= 2 * area - 7:
                    import math
                    expected = math.comb(n - area - 2, area - 9)
                self.assertEqual(confluence.quintuple_bound(n, area), expected, (n, area))
            minimal_n = 2 * area - 7
            canonical = confluence.canonical_quintuple_padding_rows(area)
            confluence.validate_padding(minimal_n, canonical)
            self.assertEqual(confluence.quintuple_bound(minimal_n, area), 1)
            if area <= 20:
                # At larger minimal orders, filtering every raw combination is
                # needlessly exponential even though exactly one is nonconsecutive.
                self.assertEqual(confluence.confluence_padding_choices(minimal_n, area - 9),
                                 [canonical])
        minimal = self.result["minimal_order_area_replays"]
        self.assertEqual([row["merged_area"] for row in minimal], list(range(9, 21)))
        for row in minimal:
            self.assertEqual(row["order"], 2 * row["merged_area"] - 7)
            self.assertEqual(tuple(row["padding_rows"]),
                             confluence.canonical_quintuple_padding_rows(row["merged_area"]))
            self.assertTrue(all(member["strict_inverse_checked"]
                                for member in row["seed_members"] + row["merged_members"]))
        high = self.result["high_order_selected_replays"]
        self.assertEqual(len(high), 11)
        self.assertEqual([row["order"] for row in high], [50] * 5 + [1000] * 6)
        for row in high:
            self.assertEqual(row["arithmetic_quintuple_bound"],
                             confluence.quintuple_bound(row["order"], row["merged_area"]))
            self.assertFalse(row["full_area_fiber_enumerated"])
            self.assertFalse(row["strict_partition_inverse_replayed"])
            self.assertFalse(row["general_fiber_claimed_exactly_quintuple"])

    def test_05_four_family_cell_separation_and_weighting(self) -> None:
        rows = self.result["mixed_binary_ternary_quadruple_quintuple_cell_separation"]
        self.assertEqual(len(rows), 20)
        totals = [sum(row[f"{name}_constructed_key_count"] for row in rows)
                  for name in ("binary", "ternary", "quadruple", "quintuple")]
        self.assertEqual(totals, [92, 41, 79, 54])
        for row in rows:
            m = row["area"] - 9
            self.assertEqual(row["binary_even_descent_count"], m + 6)
            self.assertEqual(row["ternary_even_descent_count"], m + 6)
            self.assertEqual(row["quadruple_even_descent_count"], m + 3)
            self.assertEqual(row["quintuple_even_descent_count"], m + 3)
            self.assertEqual(row["quadruple_maximum_even_descent"], 2 * row["order"] - 8)
            self.assertEqual(row["quintuple_maximum_even_descent"], 2 * row["order"] - 4)
            self.assertTrue(row["all_four_constructed_key_sets_pairwise_disjoint"])
            self.assertEqual(row["collision_key_lower_bound_in_cell"],
                             sum(row[f"{name}_constructed_key_count"]
                                 for name in ("binary", "ternary", "quadruple", "quintuple")))
            self.assertEqual(row["cardinality_weighted_deficit_lower_bound_in_cell"],
                             sum(weight * row[f"{name}_constructed_key_count"]
                                 for weight, name in zip((1, 2, 3, 4),
                                                         ("binary", "ternary", "quadruple", "quintuple"))))
            self.assertFalse(row["actual_full_fibers_enumerated"])

    def test_06_complete_order_eleven_to_thirteen_censuses(self) -> None:
        census = self.result["order_eleven_to_thirteen_exact_path_censuses"]
        self.assertEqual(census["orders_fully_enumerated"], [11, 12, 13])
        expected = {
            (11, 8): (705432, 3285, 2879, 406, [2512, 331, 33, 3, 0, 0]),
            (11, 9): (705432, 4442, 3737, 705, [3129, 530, 62, 13, 3, 0]),
            (12, 8): (2704156, 6218, 5528, 690, [4903, 564, 57, 4, 0, 0]),
            (12, 9): (2704156, 8883, 7554, 1329, [6409, 990, 129, 23, 3, 0]),
            (13, 8): (10400600, 11303, 10188, 1115, [9165, 940, 74, 9, 0, 0]),
            (13, 9): (10400600, 17025, 14669, 2356, [12621, 1784, 226, 32, 6, 0]),
            (13, 10): (10400600, 24147, 19892, 4255, [16390, 2906, 474, 90, 29, 3]),
        }
        seen = set()
        for order_row in census["order_censuses"]:
            n = order_row["order"]
            for row in order_row["area_census"]:
                seen.add((n, row["area"]))
                total, paths, keys, deficit, histogram = expected[(n, row["area"])]
                self.assertEqual(order_row["all_shifted_ballot_paths_at_order"], total)
                self.assertEqual((row["path_count"], row["key_count"], row["key_deficit"]),
                                 (paths, keys, deficit))
                self.assertEqual(paths - keys, deficit)
                actual_histogram = [0] * 6
                for item in row["fiber_size_histogram"]:
                    actual_histogram[item["fiber_size"] - 1] = item["key_count"]
                self.assertEqual(actual_histogram, histogram)
                self.assertTrue(row["complete_for_this_order_and_area"])
            self.assertFalse(order_row["other_orders_or_areas_classified"])
        self.assertEqual(seen, set(expected))
        self.assertEqual(sum(row["all_shifted_ballot_paths_at_order"]
                             for row in census["order_censuses"]), 13810188)

    def test_07_exact_quintuples_and_seed_antisaturation_are_separate(self) -> None:
        census = self.result["order_eleven_to_thirteen_exact_path_censuses"]
        selected = [case for row in census["order_censuses"] for case in row["selected_exact_cases"]]
        self.assertEqual([(case["order"], case["padding_rows"]) for case in selected],
                         [(11, []), (12, []), (13, []), (13, [0])])
        self.assertEqual(census["selected_case_count"], 4)
        self.assertEqual(census["selected_merged_keys_proved_exactly_quintuple"], 4)
        self.assertEqual(census["selected_cases_with_all_constructed_seeds_saturated"], 3)
        self.assertEqual(census["selected_cases_with_a_larger_actual_seed_fiber"], 1)
        self.assertFalse(census["general_arbitrary_order_saturation_claimed"])
        self.assertFalse(census["seed_saturation_implied_by_merged_saturation"])
        for case in selected:
            merged = case["merged_exact_global_fiber"]
            self.assertEqual(merged["actual_global_fiber_size"], 5)
            self.assertEqual(merged["constructed_family_size"], 5)
            self.assertTrue(merged["constructed_family_saturated_here"])
            self.assertEqual(merged["extra_actual_words"], [])
            self.assertFalse(case["general_arbitrary_order_saturation_claimed"])
        antisaturated = selected[-1]
        near, far = antisaturated["seed_exact_global_fibers"]
        self.assertFalse(antisaturated["all_seed_constructed_families_saturated_here"])
        self.assertEqual((near["constructed_family_size"], near["actual_global_fiber_size"]), (3, 5))
        self.assertEqual((far["constructed_family_size"], far["actual_global_fiber_size"]), (2, 2))
        self.assertEqual(len(near["extra_actual_words"]), 2)
        self.assertEqual(near["extra_actual_words"],
                         ["NNENNEEENENNNEENEENENNEENE", "NNENNEENNEEENENNEENENNEENE"])
        # Both extra seed words already contain shared row k=2; they cannot be
        # added as two more inputs to the common augmentation from seed area 9.
        self.assertEqual(antisaturated["order"] - 11, 2)
        # Both extra seed words already contain shared row k=2; they cannot be
        # added as two more inputs to the common augmentation from seed area 9.
        self.assertEqual(antisaturated["order"] - 11, 2)
        extra_decorations = [([0, 1, 2, 3, 4, 7, 10], [1, 3]),
                             ([0, 1, 2, 5, 6, 7, 10], [1, 5])]
        self.assertTrue(all(2 in support for support, _heavy in extra_decorations))
        rebuilt_extra_words = set()
        for support, heavy in extra_decorations:
            path = confluence.base.decorated_record(13, tuple(support), tuple(heavy))
            rebuilt_extra_words.add(path["word"])
            self.assertEqual(path["area"], 9)
            self.assertIn(2, path["support_rows"])
        self.assertEqual(rebuilt_extra_words, set(near["extra_actual_words"]))

    def test_08_no_overwrite_canonical_tamper_and_optimized_main_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory) / "witness.json"
            confluence.write_new(self.result, target)
            self.assertEqual(target.read_bytes(), self.raw)
            with self.assertRaises(confluence.VerificationError):
                confluence.write_new(self.result, target)
            target.write_bytes(self.raw + b" ")
            with self.assertRaises(confluence.VerificationError):
                confluence.verify_witness(target)
        done = run_python("-m", "typeb.transport.mixed_cardinality_core_confluence",
                          "--verify", optimized=True)
        self.assertEqual(done.returncode, 2)
        self.assertIn(b"optimized mode is refused", done.stderr)
        self.assertEqual(WITNESS.read_bytes(), self.raw)

    def test_09_saved_record_accounting_and_general_theorem_scope(self) -> None:
        summary = self.result["summary"]
        saved = summary["saved_confluence_records_including_separate_replay_sections"]
        self.assertEqual(saved, 54 + 12 + 11)
        self.assertEqual(saved, 77)
        self.assertEqual(summary["saved_seed_member_path_records_including_separate_replay_sections"], 385)
        self.assertEqual(summary["saved_merged_member_path_records_including_separate_replay_sections"], 385)
        self.assertEqual(summary["saved_all_member_path_records_including_separate_replay_sections"], 770)
        self.assertEqual(summary["strict_inverse_checks_in_replay_and_minimal_sections"], 660)
        self.assertEqual(summary["mixed_all_constructed_keys_checked"], 266)
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["quintuple_key_count"],
                         "u_a(n)=binomial(n-a-2,a-9) for a>=9 and n>=2a-7; otherwise u_a(n)=0")
        self.assertEqual(theorem["at_least_quintuple_key_lower_bound"], "c_a^{(5+)}(n)>=u_a(n)")
        self.assertFalse(theorem["general_fibers_claimed_exactly_quintuple"])
        self.assertFalse(theorem["six_or_larger_actual_fibers_excluded"])
        self.assertFalse(theorem["area_eight_or_higher_arbitrary_order_classification_claimed"])
        self.assertFalse(theorem["natural_area_partner_constructed_or_excluded"])
        for key in ("saved_target_coefficients_used", "solver_used", "high_order_full_fibers_enumerated",
                    "area_eight_classified_for_arbitrary_order", "higher_area_complete_classification_claimed",
                    "general_actual_fibers_claimed_exactly_quintuple", "natural_area_partner_constructed",
                    "natural_area_partner_excluded", "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved", "complete_target_decomposition_constructed",
                    "original_problem_solved"):
            self.assertFalse(summary[key])
        self.assertTrue(summary["arbitrary_area_at_least_quintuple_existence_proved"])
        self.assertTrue(summary["arbitrary_area_weighted_deficit_lower_bound_proved"])

    def test_10_registry_navigation_and_formal_text(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 205)
        self.assertEqual(registry["snapshot"]["base_through_round"], 186)
        self.assertEqual(len(registry["claims"]), 60)
        round200_claims = registry["claims"][38:41]
        self.assertEqual(round200_claims[0]["id"], "T325")
        self.assertEqual([claim["id"] for claim in round200_claims],
                         ["T325", "T326", "T327"])
        for claim in round200_claims:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
        base = yaml.safe_load((ROOT / "主张登记.yaml").read_text(encoding="utf-8"))
        self.assertEqual((len(base["claims"]), len(registry["claims"])), (300, 60))
        for relative, phrases in {
            "README.md": ("当前正式成果到第205轮", "第206节", "1235012字节", EXPECTED_SHA256),
            "成果02.md": ("第200轮", "T325—T327", "两卷合计360条"),
            "文档/路线图02.md": ("当前全局路线裁决（第205轮）", "第206节"),
            "文档/定理/README02.md": ("| 206 |", "混合基数核心汇流.md"),
            "文档/复现02.md": ("第202轮聚焦验收记录", "T287—T327", EXPECTED_SHA256),
            "思维过程/第200轮-2026-12-08.md": ("3+2", "反饱和", "不自动开始第201轮"),
        }.items():
            text = (ROOT / relative).read_text(encoding="utf-8")
            for phrase in phrases:
                self.assertIn(phrase, text, (relative, phrase))
        theorem = (ROOT / "文档/定理/混合基数核心汇流.md").read_text(encoding="utf-8")
        for phrase in ("定理206.1", "引理206.2", "定理206.3", "引理206.4", "定理206.5",
                       "b_a(n)+2t_a(n)+3q_a(n)+4u_a(n)", "不自动开始第201轮"):
            self.assertIn(phrase, theorem)

    def test_11_read_only_scope_and_old_fixed_hashes(self) -> None:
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
        main_source = (ROOT / "src/typeb/transport/mixed_cardinality_core_confluence.py").read_text(encoding="utf-8")
        for text in (main_source, source):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("area_shape_low_order_target_audit", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        expected = {
            "noninert-core-confluence.json": (997751, ROUND199_SHA256),
            "nonbinary-inert-fiber-propagation.json": (448811, ROUND198_SHA256),
            "inert-corner-collision-propagation.json": (546958, ROUND197_SHA256),
            "area-six-descent-set-collisions.json": (
                10587569, "1f61479f28e024384e25d46364dbc8b620a6d3f9e3a012787fbb25d56d61be6b"),
            "area-six-descent-set-nonbinary.json": (
                9426804, "d1f7b2e368d9fe7030564841cc4acb9a73e7c91fff83a0f66b034fe4a9990390"),
            "area-five-descent-set-collisions.json": (
                10486517, "7f1e660783fe247841c09dc166429549786678d50b871f0d2f950c05ea1519bd"),
            "area-four-descent-set-collisions.json": (
                2783564, "5d6e63a8859535fc282c4791ef86839507ec107b4ae8154f2064bf462f341a46"),
            "area-three-descent-set-completeness.json": (
                907423, "19c2f9899b5d78c2573676b536cfe55bf1c61feb5301644d17dd245b77b430f3"),
            "area-descent-set-completeness.json": (
                777463, "7cc2897a609fb904f2c95fcdcdef6f4dcc6e3447c33170bfb9b1842a7809f565"),
            "hawkes-self-conjugate-obstruction.json": (
                19376, "d52d0133943aeccbe2cd6bfedd9a66acedd4793fdf3ac8d192167f9282308f41"),
            "central-dyck-cell-fold.json": (
                413659, "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c"),
        }
        for name, fixed in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual((len(raw), hashlib.sha256(raw).hexdigest()), fixed, name)
        for name, size, digest in (
            ("主张登记.yaml", 678510, "7749a207ea2932e451196b3f84129224e599d7379cb0f77efa16a290489f641b"),
            ("成果.md", 261696, "4c0fa68f7cb61d203c89eb2431b55d6e035c6f22351033cd1d655919a02dd503"),
        ):
            raw = (ROOT / name).read_bytes()
            self.assertEqual((len(raw), hashlib.sha256(raw).hexdigest()), (size, digest))

    def test_12_formal_witness_remains_fixed_after_all_checks(self) -> None:
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, self.raw)
        self.assertEqual((len(raw), hashlib.sha256(raw).hexdigest()),
                         (EXPECTED_SIZE, EXPECTED_SHA256))
        self.assertEqual(self.result["summary"]["selected_merged_keys_proved_exactly_quintuple"], 4)
        self.assertEqual(self.result["summary"]["selected_cases_with_a_larger_actual_seed_fiber"], 1)
        self.assertFalse(self.result["summary"]["general_actual_fibers_claimed_exactly_quintuple"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
