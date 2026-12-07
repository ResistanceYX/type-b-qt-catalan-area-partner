#!/usr/bin/env python3
"""Focused Round 192 tests for area-three full-descent-set completeness."""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.rowmotion import global_strict_partition as strict
from typeb.transport import area_three_descent_set_completeness as completeness

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/area-three-descent-set-completeness.json"
INDEPENDENT = ROOT / "测试/只读面积三递降集完备性验证.py"
EXPECTED_SIZE = 907423
EXPECTED_SHA256 = "19c2f9899b5d78c2573676b536cfe55bf1c61feb5301644d17dd245b77b430f3"
ROUND191_SHA256 = "7cc2897a609fb904f2c95fcdcdef6f4dcc6e3447c33170bfb9b1842a7809f565"
ROUND190_SHA256 = "d771678e8a8599b1676bfbfbcf0a3f74c0f3edc125898dff0a3396665a7aa6fa"
ROUND189_MAIN_SHA256 = "de8aedae77304f2bee85a94e275d2b91c13d7ca554511650afd28254b3df388d"
ROUND189_AUDIT_SHA256 = "009e9ccfecc6d971103b945dec970d1c5fcc72447d08d8251e2498d33fe6e454"
ROUND188_SHA256 = "6106ee51ea0b294bb4f774af12b1f234c87fcbf7c0a48192c34572027e0c210a"
DURFEE_SHA256 = "773f08f52e3ce4d541ac3c9e2843f9dbfe075f7c83be32c88bd7caeb4a0c6c77"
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


def documented_adjacent_word(n: int, i: int) -> str:
    if i == n - 2:
        return "NE" * (n - 2) + "NNNE"
    return "NE" * i + "NNNEEE" + "NE" * (n - i - 3)


class Round192AreaThreeDescentSetCompletenessTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_and_complete_rebuild(self) -> None:
        self.assertEqual(len(self.raw), EXPECTED_SIZE)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(self.raw, completeness.canonical_bytes(self.result))
        rebuilt = completeness.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(completeness.canonical_bytes(rebuilt), self.raw)
        self.assertEqual(completeness.verify_witness()["metadata"]["round"], 192)
        self.assertFalse(self.result["metadata"]["target_file_read"])
        self.assertFalse(self.result["metadata"]["saved_target_compared"])
        self.assertFalse(self.result["metadata"]["solver_used"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积三递降集完备性验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_complete_classification_and_exact_finite_censuses(self) -> None:
        expected_counts = [0, 1, 3, 7, 14, 25, 41, 63]
        total_paths = total_area_three = 0
        for n, expected_count in enumerate(expected_counts, 1):
            with self.subTest(order=n):
                rows = completeness.area_three_records(n)
                self.assertEqual(len(rows), math.comb(n, 3) + n - 1)
                self.assertEqual(len(rows), expected_count)
                self.assertEqual(sum(row["family"] == "triple_corner" for row in rows),
                                 math.comb(n, 3))
                self.assertEqual(sum(row["family"] == "adjacent_two_one" for row in rows), n - 1)
                census = completeness.census_order(n)
                self.assertEqual(census["area_three_path_count"], expected_count)
                self.assertEqual(census["area_three_key_count"], expected_count)
                self.assertEqual(census["area_three_collision_classes"], [])
                self.assertTrue(census["matches_complete_closed_form_classification"])
                self.assertTrue(census["exhaustive_for_this_order_only"])
                total_paths += census["all_paths_checked"]
                total_area_three += expected_count
        self.assertEqual((total_paths, total_area_three), (17576, 154))

    def test_04_general_corner_runs_and_gap_boundaries(self) -> None:
        self.assertEqual(completeness.maximal_runs([0, 1, 2, 4, 5, 7]),
                         [(0, 3), (4, 2), (7, 1)])
        self.assertEqual(completeness.corner_word(3, (0, 2)), "NNEENN")
        self.assertEqual(completeness.corner_word(4, (1, 2, 3)), "NENNENEN")
        self.assertEqual(completeness.corner_word(4, (0, 1)), "NNENEENE")
        self.assertEqual(completeness.corner_word(4, ()), "NENENENE")
        rows = self.result["general_corner_run_replays"]
        self.assertEqual(len(rows), 510)
        self.assertEqual(sum(not row["deleted_corner_rows"] for row in rows), 8)
        for row in rows:
            n = row["order"]
            deleted = row["deleted_corner_rows"]
            self.assertEqual(row["maximal_runs"],
                             [list(run) for run in completeness.maximal_runs(deleted)])
            self.assertEqual(row["word"], completeness.corner_word(n, deleted))
            self.assertEqual(row["word"], strict.path_from_partition(
                n, tuple(row["strict_partition"])))
            self.assertEqual(row["even_descent_positions"],
                             [2 * r + 2 for r in deleted if r < n - 1])
            self.assertEqual(row["area"], len(deleted))

    def test_05_triple_corner_even_inverse_and_cross_family_separation(self) -> None:
        checked = 0
        for n in (3, 4, 5, 6, 12, 20):
            for i, j, k in itertools.combinations(range(n), 3):
                row = completeness.triple_corner_record(n, i, j, k)
                expected_even = [2 * i + 2, 2 * j + 2] + ([2 * k + 2] if k < n - 1 else [])
                self.assertEqual(row["even_descent_positions"], expected_even)
                self.assertEqual(row["terminal_corner"], k == n - 1)
                self.assertEqual(completeness.inverse_area_three_signature(
                    n, row["descent_positions"]), ("triple_corner", (i, j, k)))
                checked += 1
        self.assertEqual(checked, 1 + 4 + 10 + 20 + 220 + 1140)
        for n in range(2, 13):
            rows = completeness.area_three_records(n)
            triple = [row for row in rows if row["family"] == "triple_corner"]
            adjacent = [row for row in rows if row["family"] == "adjacent_two_one"]
            self.assertTrue(all(row["even_descent_positions"] for row in triple))
            self.assertTrue(all(not row["even_descent_positions"] for row in adjacent))
            self.assertEqual(len({tuple(row["descent_positions"]) for row in rows}), len(rows))

    def test_06_adjacent_two_one_words_signatures_and_terminal_case(self) -> None:
        checked = 0
        for n in tuple(range(2, 13)) + (20, 50):
            for i in range(n - 1):
                row = completeness.adjacent_two_one_record(n, i)
                self.assertEqual(row["word"], documented_adjacent_word(n, i))
                self.assertEqual(row["descent_positions"],
                                 completeness.adjacent_two_one_signature(n, i))
                self.assertEqual(row["first_missing_odd_position"], 2 * i + 1)
                self.assertEqual(row["even_descent_positions"], [])
                self.assertEqual(completeness.inverse_area_three_signature(
                    n, row["descent_positions"]), ("adjacent_two_one", (i,)))
                checked += 1
        self.assertEqual(checked, sum(n - 1 for n in tuple(range(2, 13)) + (20, 50)))
        self.assertEqual(completeness.adjacent_two_one_word(2, 0), "NNNE")
        self.assertEqual(completeness.path_record("NNNE")["descent_positions"], [3])

    def test_07_inverse_rejects_invalid_or_non_area_three_signatures(self) -> None:
        valid_triple = completeness.triple_corner_record(5, 0, 2, 4)["descent_positions"]
        valid_adjacent = completeness.adjacent_two_one_record(5, 2)["descent_positions"]
        invalid = [
            [], [2], [2, 4], [2, 4, 6], [0, 2, 4], [2, 4, 10],
            valid_triple[:-1], valid_triple + [9], valid_adjacent[:-1],
            valid_adjacent + [2], list(reversed(valid_triple)),
            [1, 3, 5, 7, 9],
        ]
        for signature in invalid:
            with self.subTest(signature=signature):
                with self.assertRaises(completeness.VerificationError):
                    completeness.inverse_area_three_signature(5, signature)
        with self.assertRaises(completeness.VerificationError):
            completeness.inverse_area_three_signature(1, [])
        with self.assertRaises(completeness.VerificationError):
            completeness.inverse_area_three_signature(5, tuple(valid_triple))

    def test_08_formula_totals_and_high_order_boundary_scope(self) -> None:
        formulas = self.result["closed_form_area_three_replays"]
        self.assertEqual([row["order"] for row in formulas],
                         list(tuple(range(1, 13)) + (20,)))
        self.assertEqual(sum(row["area_three_path_count"] for row in formulas), 1940)
        self.assertTrue(all(row["closed_form_replay_not_the_arbitrary_order_proof"]
                            for row in formulas))
        high = self.result["high_order_boundary_replays"]
        self.assertEqual([row["order"] for row in high], [50, 1000])
        self.assertEqual([row["arithmetic_area_three_count"] for row in high],
                         [19649, 166167999])
        self.assertEqual(sum(len(row["representatives"]) for row in high), 14)
        for row in high:
            self.assertFalse(row["full_fiber_enumerated"])
            self.assertFalse(row["strict_partition_bijection_replayed_at_this_order"])
            self.assertTrue(all(not item["strict_inverse_checked"]
                                for item in row["representatives"]))

    def test_09_write_protection_tampering_and_optimized_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            completeness.write_new(self.result, path)
            with self.assertRaises(completeness.VerificationError):
                completeness.write_new(self.result, path)
            changed = json.loads(path.read_text(encoding="utf-8"))
            changed["summary"]["original_problem_solved"] = True
            path.write_bytes(completeness.canonical_bytes(changed))
            with self.assertRaises(completeness.VerificationError):
                completeness.verify_witness(path)
        optimized = run_python(
            "src/typeb/transport/area_three_descent_set_completeness.py", "--verify",
            optimized=True,
        )
        self.assertEqual(optimized.returncode, 2)

    def test_10_registry_combined_counts_and_witness_attribution(self) -> None:
        base_path = ROOT / "主张登记.yaml"
        overview_path = ROOT / "成果.md"
        self.assertEqual(hashlib.sha256(base_path.read_bytes()).hexdigest(), BASE_REGISTRY_SHA256)
        self.assertEqual(hashlib.sha256(overview_path.read_bytes()).hexdigest(), BASE_OVERVIEW_SHA256)
        base = yaml.safe_load(base_path.read_text(encoding="utf-8"))
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(base["snapshot"]["through_round"], 186)
        self.assertEqual(len(base["claims"]), 300)
        self.assertEqual(registry["snapshot"]["through_round"], 195)
        self.assertEqual(registry["snapshot"]["base_through_round"], 186)
        self.assertEqual([claim["id"] for claim in registry["claims"]],
                         [f"T{number}" for number in range(287, 313)])
        self.assertTrue(all(not claim["conditional_target"] for claim in registry["claims"]))
        for index, claim in enumerate(registry["claims"]):
            self.assertEqual(claim["reads_target_coefficients"], index == 7)
        for claim in registry["claims"][14:17]:
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
            self.assertFalse(claim["reads_target_coefficients"])
        self.assertEqual(registry["claims"][14]["depends_on"], ["T059", "T129"])
        self.assertEqual(registry["claims"][15]["depends_on"], ["T059", "T301"])
        self.assertEqual(registry["claims"][16]["depends_on"], ["T299", "T300", "T301", "T302"])
        checked = run_python("测试/检查登记02.py")
        self.assertEqual(checked.returncode, 0, checked.stderr.decode())
        report = json.loads(checked.stdout)
        self.assertEqual((report["combined_claims"],
                          report["segment_witness_hash_records_checked"]), (326, 26))
        base_checked = run_python("测试/检查登记.py")
        self.assertEqual(base_checked.returncode, 0, base_checked.stderr.decode())
        base_report = json.loads(base_checked.stdout)
        self.assertEqual((base_report["claims_checked"],
                          base_report["witness_hash_records_checked"]), (300, 294))

    def test_11_documentation_navigation_and_quick_entries(self) -> None:
        document = (ROOT / "文档/定理/面积三递降集完备性.md").read_text(encoding="utf-8")
        for text in (
            "第198节", "定理198.1", "引理198.2", "定理198.4", "面积0、1、2、3",
            "不是 partner 存在性证明", "不自动开始第193轮",
        ):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读面积三递降集完备性验证.py")', quick)
        self.assertIn('run("src/typeb/transport/area_three_descent_set_completeness.py", "--verify")', quick)
        for path, text in (
            (ROOT / "README.md", "当前正式成果到第195轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第192轮"),
            (ROOT / "文档/路线图02.md", "当前全局路线裁决（第195轮）"),
            (ROOT / "文档/定理/README02.md", "面积三递降集完备性.md"),
            (ROOT / "文档/复现02.md", "第192轮聚焦验收记录"),
            (ROOT / "思维过程/第192轮-2026-12-07.md", "第192轮"),
        ):
            self.assertIn(text, path.read_text(encoding="utf-8"), str(path))

    def test_12_target_separation_scope_and_old_witness_hashes(self) -> None:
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
        main_source = (ROOT /
                       "src/typeb/transport/area_three_descent_set_completeness.py").read_text(
                           encoding="utf-8")
        for text in (main_source, source):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("area_shape_low_order_target_audit", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["areas_proved_complete_at_every_order"], [0, 1, 2, 3])
        self.assertFalse(theorem["global_key_injective_claimed"])
        self.assertTrue(theorem["global_noninjectivity_from_round_191_unchanged"])
        self.assertFalse(theorem["area_four_or_higher_completeness_claimed"])
        for key in ("saved_target_coefficients_used", "solver_used",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])
        expected = {
            "area-descent-set-completeness.json": (777463, ROUND191_SHA256),
            "durfee-square-fiber-obstruction.json": (30304, DURFEE_SHA256),
            "hawkes-self-conjugate-obstruction.json": (
                19376, "d52d0133943aeccbe2cd6bfedd9a66acedd4793fdf3ac8d192167f9282308f41"),
            "central-dyck-cell-fold.json": (
                413659, "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c"),
            "two-row-shape-partner-obstruction.json": (50341, ROUND188_SHA256),
            "area-shape-partner-obstruction.json": (58058, ROUND189_MAIN_SHA256),
            "area-shape-low-order-target-audit.json": (7128, ROUND189_AUDIT_SHA256),
            "area-shape-descent-partner-obstruction.json": (49720, ROUND190_SHA256),
        }
        for name, fixed in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual((len(raw), hashlib.sha256(raw).hexdigest()), fixed, name)


if __name__ == "__main__":
    unittest.main()
