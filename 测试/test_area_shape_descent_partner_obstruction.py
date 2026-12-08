#!/usr/bin/env python3
"""Focused Round 190 tests; the arbitrary-order proof reads no saved target."""
from __future__ import annotations

import ast
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import area_shape_descent_partner_obstruction as obstruction

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/area-shape-descent-partner-obstruction.json"
INDEPENDENT = ROOT / "测试/只读面积形状递降partner障碍验证.py"
EXPECTED_SIZE = 49720
EXPECTED_SHA256 = "d771678e8a8599b1676bfbfbcf0a3f74c0f3edc125898dff0a3396665a7aa6fa"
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
    return subprocess.run(command, cwd=ROOT, env=env, capture_output=True, timeout=180)


class Round190AreaShapeDescentPartnerObstructionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_and_complete_rebuild(self) -> None:
        self.assertEqual(len(self.raw), EXPECTED_SIZE)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(self.raw, obstruction.canonical_bytes(self.result))
        rebuilt = obstruction.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(obstruction.canonical_bytes(rebuilt), self.raw)
        self.assertEqual(obstruction.verify_witness()["metadata"]["round"], 190)
        self.assertFalse(self.result["metadata"]["target_file_read"])
        self.assertFalse(self.result["metadata"]["saved_target_compared"])
        self.assertFalse(self.result["metadata"]["solver_used"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积形状递降partner障碍验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_area_one_classification_and_shape_descent_fibers(self) -> None:
        for n in range(1, 7):
            with self.subTest(order=n):
                row = obstruction.verify_order(n)
                self.assertEqual(row["paths_checked"], __import__("math").comb(2 * n, n))
                self.assertEqual(row["area_one_count"], n)
                self.assertEqual(row["area_one_shape_descent_histogram"], [
                    {"east_count": n - 1, "descent_number": n - 1, "size": 1},
                    {"east_count": n, "descent_number": n - 1, "size": n - 1},
                ] if n >= 2 else [
                    {"east_count": 0, "descent_number": 0, "size": 1},
                ])
                self.assertTrue(row["all_area_one_descent_numbers_equal_n_minus_1"])
                self.assertFalse(row["saved_target_compared"])
                family = obstruction.area_one_family_records(n)
                self.assertEqual(len(family), n)
                self.assertEqual(Counter((record["east_count"], record["descent_number"])
                                         for record in family),
                                 Counter({(n, n - 1): n - 1, (n - 1, n - 1): 1}))
                self.assertTrue(all(record["area"] == 1 for record in family))
        # The last N--E adjacency is a genuine descent; this was an explored-key pitfall.
        self.assertEqual(obstruction.path_record("NNNE")["descent_positions"], [3])
        self.assertEqual(obstruction.path_record("NNNE")["descent_number"], 1)

    def test_04_two_forced_strings_and_exact_area_one_unit_cells(self) -> None:
        for n in (2, 3, 4, 12, 50, 1000):
            with self.subTest(order=n):
                N = n * n
                certificate = obstruction.forced_area_one_certificate(n)
                self.assertEqual(certificate["high_area_N_minus_1_path_count_from_strict_partitions"], 1)
                self.assertEqual(certificate["high_area_N_minus_3_path_count_from_strict_partitions"], 2)
                self.assertEqual(certificate["high_area_N_minus_1_forced_terms"],
                                 [[N - 1, 1, 1]])
                self.assertEqual(certificate["high_area_N_minus_3_forced_terms"],
                                 [[N - 3, 1, 1], [N - 3, 3, 1]])
                self.assertEqual(certificate["symmetry_reflected_area_one_unit_cells"],
                                 [[1, N - 1, 1], [1, N - 3, 1]])
                self.assertFalse(certificate["saved_target_read"])

    def test_05_pure_arbitrary_order_obstruction_and_weaker_corollary(self) -> None:
        for n in (1, 2, 3, 4, 5, 12, 20, 50, 1000, 10000):
            with self.subTest(order=n):
                row = obstruction.obstruction_arithmetic(n)
                self.assertEqual(row["area_one_shape_descent_group_sizes"], [n - 1, 1])
                self.assertEqual(row["common_descent_number_on_area_one"], n - 1)
                self.assertEqual(row["joint_class_excluded"], n >= 3)
                self.assertEqual(row["area_and_descent_number_only_excluded"], n >= 2)
                self.assertEqual(row["singleton_would_be_forced_to_both_labels"], n >= 3)
                if n >= 2:
                    self.assertEqual(row["required_area_one_labels"], [n * n - 1, n * n - 3])
                    self.assertEqual(
                        row["area_and_descent_number_only_possible_coefficient_at_a_required_cell"],
                        [0, n],
                    )
                self.assertFalse(row["paths_or_saved_target_read"])

    def test_06_exact_low_order_exceptions_without_saved_target(self) -> None:
        first = obstruction.exact_low_order_record(1)
        second = obstruction.exact_low_order_record(2)
        self.assertEqual(first["generated_terms"], [[0, 1, 1], [1, 0, 1]])
        self.assertEqual(second["generated_terms"], [
            [0, 4, 1], [1, 1, 1], [1, 3, 1],
            [2, 2, 1], [3, 1, 1], [4, 0, 1],
        ])
        self.assertEqual([row["assigned_second_exponent"]
                          for row in second["path_assignments"]], [4, 1, 3, 2, 1, 0])
        for row in (first, second):
            self.assertTrue(row["exact_forced_polynomial_match"])
            self.assertTrue(row["forced_strings_cover_every_path_at_this_order"])
            self.assertFalse(row["saved_target_compared"])
            self.assertTrue(row["finite_exception_not_cross_order_formula"])

    def test_07_write_protection_witness_tampering_and_optimized_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            obstruction.write_new(self.result, path)
            with self.assertRaises(obstruction.VerificationError):
                obstruction.write_new(self.result, path)
            changed = json.loads(path.read_text(encoding="utf-8"))
            changed["summary"]["original_problem_solved"] = True
            path.write_bytes(obstruction.canonical_bytes(changed))
            with self.assertRaises(obstruction.VerificationError):
                obstruction.verify_witness(path)
        optimized = run_python(
            "src/typeb/transport/area_shape_descent_partner_obstruction.py", "--verify",
            optimized=True,
        )
        self.assertEqual(optimized.returncode, 2)

    def test_08_registry_combined_counts_and_witness_attribution(self) -> None:
        base_path = ROOT / "主张登记.yaml"
        overview_path = ROOT / "成果.md"
        self.assertEqual(hashlib.sha256(base_path.read_bytes()).hexdigest(), BASE_REGISTRY_SHA256)
        self.assertEqual(hashlib.sha256(overview_path.read_bytes()).hexdigest(), BASE_OVERVIEW_SHA256)
        base = yaml.safe_load(base_path.read_text(encoding="utf-8"))
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(base["snapshot"]["through_round"], 186)
        self.assertEqual(len(base["claims"]), 300)
        current_round = registry["snapshot"]["through_round"]
        self.assertGreaterEqual(current_round, 193)
        self.assertEqual(registry["snapshot"]["base_through_round"], 186)
        self.assertEqual([claim["id"] for claim in registry["claims"][:20]],
                         [f"T{number}" for number in range(287, 307)])
        self.assertTrue(all(not claim["conditional_target"] for claim in registry["claims"]))
        for index, claim in enumerate(registry["claims"]):
            self.assertEqual(claim["reads_target_coefficients"], index == 7)
        for claim in registry["claims"][:3]:
            self.assertEqual(claim["witnesses"][0]["sha256"], DURFEE_SHA256)
        for claim in registry["claims"][3:5]:
            self.assertEqual(claim["witnesses"][0]["sha256"], ROUND188_SHA256)
        for claim in registry["claims"][5:7]:
            self.assertEqual(claim["witnesses"][0]["sha256"], ROUND189_MAIN_SHA256)
        self.assertEqual(registry["claims"][7]["witnesses"][0]["sha256"],
                         ROUND189_AUDIT_SHA256)
        for claim in registry["claims"][8:11]:
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
        self.assertEqual(registry["claims"][8]["depends_on"], ["T021", "T288"])
        self.assertEqual(registry["claims"][9]["depends_on"], ["T059", "T061", "T078"])
        self.assertEqual(registry["claims"][10]["depends_on"], ["T295", "T296"])
        checked = run_python("测试/检查登记02.py")
        self.assertEqual(checked.returncode, 0, checked.stderr.decode())
        report = json.loads(checked.stdout)
        expected_segment_witnesses = sum(
            len(claim["witnesses"]) for claim in registry["claims"])
        self.assertEqual(report["through_round"], current_round)
        self.assertEqual(
            (report["combined_claims"],
             report["segment_witness_hash_records_checked"]),
            (len(base["claims"]) + len(registry["claims"]), expected_segment_witnesses))
        base_checked = run_python("测试/检查登记.py")
        self.assertEqual(base_checked.returncode, 0, base_checked.stderr.decode())
        base_report = json.loads(base_checked.stdout)
        self.assertEqual((base_report["claims_checked"],
                          base_report["witness_hash_records_checked"]), (300, 294))

    def test_09_documentation_navigation_and_quick_entries(self) -> None:
        document = (ROOT / "文档/定理/面积形状递降联合统计量障碍.md").read_text(encoding="utf-8")
        for text in (
            "第196节", "定理196.1", "定理196.2", "定理196.3", "推论196.4",
            "推论196.5", "两个不同的第二指数", "一、二阶存在，每个 \\(n\\ge3\\) 不存在",
            "完整递降集", "不自动开始第191轮",
        ):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读面积形状递降partner障碍验证.py")', quick)
        self.assertIn('run("src/typeb/transport/area_shape_descent_partner_obstruction.py", "--verify")', quick)
        current_round = yaml.safe_load(
            (ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))["snapshot"]["through_round"]
        for path, text in (
            (ROOT / "README.md", f"当前正式成果到第{current_round}轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第190轮"),
            (ROOT / "文档/路线图02.md", f"当前全局路线裁决（第{current_round}轮）"),
            (ROOT / "文档/定理/README02.md", "面积形状递降联合统计量障碍.md"),
            (ROOT / "文档/复现02.md", "第190轮聚焦验收记录"),
            (ROOT / "思维过程/第190轮-2026-12-07.md", "第190轮"),
        ):
            self.assertIn(text, path.read_text(encoding="utf-8"), str(path))

    def test_10_independent_read_only_and_target_evidence_separation(self) -> None:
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
                       "src/typeb/transport/area_shape_descent_partner_obstruction.py").read_text(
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

    def test_11_theorem_scope_counts_and_low_order_boundary(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["direct_exclusion_for_all_n_at_least"], 3)
        self.assertEqual(theorem["exact_exception_orders"], [1, 2])
        self.assertFalse(theorem["finite_enumeration_used_in_proof"])
        self.assertFalse(theorem["saved_target_used"])
        self.assertFalse(theorem["solver_used"])
        summary = self.result["summary"]
        self.assertTrue(summary["arbitrary_nonuniform_joint_labels_allowed"])
        self.assertTrue(summary["order_three_now_excluded_without_saved_target"])
        self.assertEqual(summary["area_descent_statistics_excluded_for_all_n_at_least"], 2)
        self.assertEqual(summary["paths_checked_per_order_sum"], 1274)
        self.assertEqual(summary["area_one_paths_checked_per_order_sum"], 21)
        self.assertEqual(summary["closed_form_area_one_records"], 148)
        self.assertEqual(summary["pure_arithmetic_replay_orders"],
                         [1, 2, 3, 4, 5, 12, 20, 50, 1000])
        scope = self.result["evidence_boundary"]["scope"]
        self.assertIn("NUMBER of tableau descents", scope)
        self.assertIn("full descent set", scope)
        self.assertIn("major index", scope)

    def test_12_all_direct_old_witness_hashes_remain_frozen(self) -> None:
        expected = {
            "durfee-square-fiber-obstruction.json": (30304, DURFEE_SHA256),
            "hawkes-self-conjugate-obstruction.json": (
                19376, "d52d0133943aeccbe2cd6bfedd9a66acedd4793fdf3ac8d192167f9282308f41"),
            "central-dyck-cell-fold.json": (
                413659, "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c"),
            "two-row-shape-partner-obstruction.json": (50341, ROUND188_SHA256),
            "area-shape-partner-obstruction.json": (58058, ROUND189_MAIN_SHA256),
            "area-shape-low-order-target-audit.json": (7128, ROUND189_AUDIT_SHA256),
        }
        for name, fixed in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual((len(raw), hashlib.sha256(raw).hexdigest()), fixed, name)


if __name__ == "__main__":
    unittest.main()
