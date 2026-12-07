#!/usr/bin/env python3
"""Focused Round 191 tests for the area--full-descent-set completeness boundary."""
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

from typeb.transport import area_descent_set_completeness as completeness
from typeb.transport import area_shape_partner_obstruction as area_two

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/area-descent-set-completeness.json"
INDEPENDENT = ROOT / "测试/只读面积递降集完备性验证.py"
EXPECTED_SIZE = 777463
EXPECTED_SHA256 = "7cc2897a609fb904f2c95fcdcdef6f4dcc6e3447c33170bfb9b1842a7809f565"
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


def documented_double_corner_word(n: int, i: int, j: int) -> str:
    """The explicit word blocks printed in Section 197.4."""
    if j < n - 1:
        if j == i + 1:
            core = "NNENEE"
        else:
            core = "NNEE" + "NE" * (j - i - 2) + "NNEE"
        return "NE" * i + core + "NE" * (n - j - 2)
    if i == n - 2:
        return "NE" * (n - 2) + "NNEN"
    return "NE" * i + "NNEE" + "NE" * (n - i - 3) + "NN"


class Round191AreaDescentSetCompletenessTests(unittest.TestCase):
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
        self.assertEqual(completeness.verify_witness()["metadata"]["round"], 191)
        self.assertFalse(self.result["metadata"]["target_file_read"])
        self.assertFalse(self.result["metadata"]["saved_target_compared"])
        self.assertFalse(self.result["metadata"]["solver_used"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积递降集完备性验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_exact_finite_censuses_and_order_five_collision_list(self) -> None:
        expected = {
            1: (2, 2, 0, 0, 1), 2: (6, 6, 0, 0, 1),
            3: (20, 20, 0, 0, 1), 4: (70, 70, 0, 0, 1),
            5: (252, 249, 3, 6, 2), 6: (924, 900, 24, 48, 2),
        }
        for n, values in expected.items():
            with self.subTest(order=n):
                row = completeness.census_order(n)
                actual = (row["paths_checked"], row["distinct_area_descent_set_keys"],
                          row["collision_class_count"], row["colliding_path_count"],
                          row["maximum_fiber_size"])
                self.assertEqual(actual, values)
                self.assertEqual(row["globally_injective_at_this_order"], n <= 4)
                self.assertTrue(row["exhaustive_for_this_order_only"])
        collisions = self.result["finite_global_censuses"][4]["collision_classes"]
        self.assertEqual([(row["area"], row["descent_positions"], row["words"])
                          for row in collisions], [
            (4, [2, 5, 9], ["NNEENENNNE", "NNENNEEENE"]),
            (5, [2, 5], ["NNEENENNNN", "NNENNEEENN"]),
            (8, [3, 6], ["NNNEENENNN", "NNNENNEEEE"]),
        ])

    def test_04_ne_suspension_coordinates_on_every_saved_path(self) -> None:
        rows = self.result["suspension_replays"]
        self.assertEqual(len(rows), 1274)
        for row in rows:
            n = len(row["word"]) // 2
            self.assertEqual(row["lifted_word"], "NE" + row["word"])
            self.assertEqual(row["descent_positions_after"], [1] + [
                d + 2 for d in row["descent_positions_before"]])
            self.assertTrue(row["strict_partition_prepend_checked"])
            self.assertLessEqual(row["area"], n * n)
        for word in ("NE", "NN", "NNEE", "NENN", "NNENNEEENE"):
            row = completeness.suspension_coordinates(word)
            self.assertEqual(row["area"], completeness.path_record(word)["area"])

    def test_05_area_zero_one_formulas_and_descent_only_inverse(self) -> None:
        for n in (1, 2, 3, 4, 5, 12, 20, 50, 1000):
            with self.subTest(order=n):
                zero = completeness.area_zero_record(n)
                self.assertEqual(zero["area"], 0)
                self.assertEqual(zero["descent_positions"], list(range(1, 2 * n, 2)))
                rows = completeness.area_one_signature_records(n)
                self.assertEqual(len(rows), n)
                self.assertEqual(len({tuple(row["descent_positions"]) for row in rows}), n)
                for row in rows[:-1]:
                    j = row["index_j"]
                    even = [d for d in row["descent_positions"] if d % 2 == 0]
                    self.assertEqual(even, [2 * j + 2])
                self.assertFalse([d for d in rows[-1]["descent_positions"] if d % 2 == 0])

    def test_06_area_two_word_blocks_signatures_and_inverse(self) -> None:
        checked = 0
        for n in tuple(range(2, 13)) + (20, 50):
            rows = completeness.area_two_signature_records(n)
            self.assertEqual(len(rows), math.comb(n, 2))
            for row in rows:
                i, j = row["index_i"], row["index_j"]
                self.assertEqual(row["word"], documented_double_corner_word(n, i, j))
                self.assertEqual(row["word"], area_two.double_corner_word(n, i, j))
                self.assertEqual(completeness.inverse_area_two_signature(
                    n, row["descent_positions"]), (i, j))
                even = [d for d in row["descent_positions"] if d % 2 == 0]
                self.assertEqual(even, [2 * i + 2] + ([2 * j + 2] if j < n - 1 else []))
                checked += 1
        self.assertEqual(checked, 1701)

    def test_07_three_collision_families_propagate_to_every_replay_order(self) -> None:
        rows = self.result["collision_propagation_replays"]
        self.assertEqual(len(rows), 33)
        for row in rows:
            n = row["order"]
            k = n - 5
            base = next(base for base in completeness.BASE_COLLISIONS
                        if base["id"] == row["collision_id"])
            self.assertEqual(row["prefix_count"], k)
            self.assertEqual(row["words"], ["NE" * k + word for word in base["base_words"]])
            self.assertEqual(row["descent_positions"],
                             completeness.expected_suspended_descents(
                                 base["base_descent_positions"], k))
            self.assertEqual(row["area"], base["area"])
            self.assertTrue(row["paths_are_distinct"])
            self.assertTrue(row["collision_verified"])
        for n in (5, 6, 20, 1000):
            for base in completeness.BASE_COLLISIONS:
                self.assertTrue(completeness.collision_propagation_record(base, n)
                                ["collision_verified"])

    def test_08_write_protection_witness_tampering_and_optimized_refusal(self) -> None:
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
            "src/typeb/transport/area_descent_set_completeness.py", "--verify",
            optimized=True,
        )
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
        self.assertEqual(registry["snapshot"]["through_round"], 195)
        self.assertEqual(registry["snapshot"]["base_through_round"], 186)
        self.assertEqual([claim["id"] for claim in registry["claims"]],
                         [f"T{number}" for number in range(287, 313)])
        self.assertTrue(all(not claim["conditional_target"] for claim in registry["claims"]))
        for index, claim in enumerate(registry["claims"]):
            self.assertEqual(claim["reads_target_coefficients"], index == 7)
        for claim in registry["claims"][11:14]:
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
        self.assertEqual(registry["claims"][11]["depends_on"], ["T021", "T059"])
        self.assertEqual(registry["claims"][12]["depends_on"], ["T288", "T292"])
        self.assertEqual(registry["claims"][13]["depends_on"], ["T298"])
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

    def test_10_documentation_navigation_and_quick_entries(self) -> None:
        document = (ROOT / "文档/定理/面积递降集完备性边界.md").read_text(encoding="utf-8")
        for text in (
            "第197节", "定理197.2", "定理197.3", "定理197.5", "面积3",
            "不是 partner 排除定理", "不自动开始第192轮",
        ):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读面积递降集完备性验证.py")', quick)
        self.assertIn('run("src/typeb/transport/area_descent_set_completeness.py", "--verify")', quick)
        for path, text in (
            (ROOT / "README.md", "当前正式成果到第195轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第191轮"),
            (ROOT / "文档/路线图02.md", "当前全局路线裁决（第195轮）"),
            (ROOT / "文档/定理/README02.md", "面积递降集完备性边界.md"),
            (ROOT / "文档/复现02.md", "第191轮聚焦验收记录"),
            (ROOT / "思维过程/第191轮-2026-12-07.md", "第191轮"),
        ):
            self.assertIn(text, path.read_text(encoding="utf-8"), str(path))

    def test_11_independent_read_only_and_target_evidence_separation(self) -> None:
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
                       "src/typeb/transport/area_descent_set_completeness.py").read_text(
                           encoding="utf-8")
        for text in (main_source, source):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("area_shape_low_order_target_audit", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        for key in ("saved_target_coefficients_used", "solver_used",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])

    def test_12_scope_counts_and_direct_old_witness_hashes(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["first_global_failure_order"], 5)
        self.assertEqual(theorem["order_five_exact_collision_class_count"], 3)
        self.assertEqual(theorem["areas_proved_complete_at_every_order"], [0, 1, 2])
        self.assertFalse(theorem["area_three_arbitrary_order_completeness_claimed"])
        self.assertFalse(theorem["partner_excluded"])
        self.assertFalse(theorem["partner_constructed"])
        summary = self.result["summary"]
        self.assertEqual(summary["paths_checked_per_order_sum"], 1274)
        self.assertEqual(summary["suspension_records"], 1274)
        self.assertEqual((summary["closed_form_area_zero_records"],
                          summary["closed_form_area_one_records"],
                          summary["closed_form_area_two_records"]), (14, 148, 1701))
        self.assertEqual(summary["collision_propagation_records"], 33)
        self.assertFalse(summary["higher_order_exact_collision_count_claimed"])
        expected = {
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
