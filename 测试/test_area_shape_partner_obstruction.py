#!/usr/bin/env python3
"""Focused Round 189 tests for the target-free proof and isolated target audit."""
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

from typeb.transport import area_shape_partner_obstruction as obstruction
from typeb.transport import area_shape_low_order_target_audit as audit

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/area-shape-partner-obstruction.json"
AUDIT_WITNESS = ROOT / "见证/运输/area-shape-low-order-target-audit.json"
INDEPENDENT = ROOT / "测试/只读面积形状partner障碍验证.py"
EXPECTED_SIZE = 58058
EXPECTED_SHA256 = "de8aedae77304f2bee85a94e275d2b91c13d7ca554511650afd28254b3df388d"
EXPECTED_AUDIT_SIZE = 7128
EXPECTED_AUDIT_SHA256 = "009e9ccfecc6d971103b945dec970d1c5fcc72447d08d8251e2498d33fe6e454"
BASE_REGISTRY_SHA256 = "7749a207ea2932e451196b3f84129224e599d7379cb0f77efa16a290489f641b"
BASE_OVERVIEW_SHA256 = "4c0fa68f7cb61d203c89eb2431b55d6e035c6f22351033cd1d655919a02dd503"
DURFEE_SHA256 = "773f08f52e3ce4d541ac3c9e2843f9dbfe075f7c83be32c88bd7caeb4a0c6c77"
ROUND188_SHA256 = "6106ee51ea0b294bb4f774af12b1f234c87fcbf7c0a48192c34572027e0c210a"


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


class Round189AreaShapePartnerObstructionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.audit_raw = AUDIT_WITNESS.read_bytes()
        cls.audit_result = json.loads(cls.audit_raw)

    def test_01_fixed_main_witness_and_complete_rebuild(self) -> None:
        self.assertEqual(len(self.raw), EXPECTED_SIZE)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(self.raw, obstruction.canonical_bytes(self.result))
        rebuilt = obstruction.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(obstruction.canonical_bytes(rebuilt), self.raw)
        self.assertEqual(obstruction.verify_witness()["metadata"]["round"], 189)
        self.assertFalse(self.result["metadata"]["target_file_read"])
        self.assertFalse(self.result["metadata"]["saved_target_compared"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积形状partner障碍验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_double_corner_classification_and_actual_area_two_fibers(self) -> None:
        expected_possible = {
            2: [0, 1], 3: [0, 1, 2, 3], 4: [0, 3, 6],
            5: [0, 4, 6, 10], 6: [0, 5, 10, 15],
        }
        for n in range(1, 7):
            with self.subTest(order=n):
                row = obstruction.verify_order(n)
                self.assertEqual(row["area_two_count"], n * (n - 1) // 2)
                self.assertEqual(row["target_free_obstruction"], n >= 4)
                self.assertFalse(row["saved_target_compared"])
                if n >= 2:
                    self.assertEqual(row["possible_coefficients_at_forced_cell"],
                                     expected_possible[n])
                    self.assertEqual(row["forced_cell"], [2, n * n - 2])
                    self.assertEqual(row["required_coefficient_from_unique_longest_string"], 1)
                    records = obstruction.closed_form_family_replays(n)
                    self.assertEqual(len(records), n * (n - 1) // 2)
                    histogram = Counter(record["east_count"] for record in records)
                    self.assertEqual(histogram, Counter({
                        n: (n - 1) * (n - 2) // 2, n - 1: n - 1,
                    }))
                    self.assertTrue(all(record["area"] == 2 for record in records))
                    self.assertTrue(all(record["closed_form_matches"] for record in records))

    def test_04_subset_sums_and_high_order_pure_arithmetic(self) -> None:
        self.assertEqual(obstruction.possible_forced_coefficients_from_sizes((0, 1)), [0, 1])
        self.assertEqual(obstruction.possible_forced_coefficients_from_sizes((3, 3)), [0, 3, 6])
        self.assertEqual(obstruction.possible_forced_coefficients_from_sizes((6, 4)),
                         [0, 4, 6, 10])
        for n in (4, 5, 12, 20, 50, 1000, 10000):
            with self.subTest(order=n):
                row = obstruction.arithmetic_replay(n)
                sizes = row["group_sizes_at_e_n_and_e_n_minus_1"]
                self.assertEqual(sizes, [(n - 1) * (n - 2) // 2, n - 1])
                self.assertTrue(all(size > 1 for size in sizes))
                self.assertNotIn(1, row["possible_coefficients_at_forced_cell"])
                self.assertTrue(row["target_free_obstruction"])
                self.assertFalse(row["paths_or_saved_target_read"])

    def test_05_fixed_low_order_audit_and_exact_assignments(self) -> None:
        self.assertEqual(len(self.audit_raw), EXPECTED_AUDIT_SIZE)
        self.assertEqual(hashlib.sha256(self.audit_raw).hexdigest(), EXPECTED_AUDIT_SHA256)
        self.assertEqual(self.audit_raw, audit.canonical_bytes(self.audit_result))
        rebuilt = audit.build_analysis()
        self.assertEqual(rebuilt, self.audit_result)
        self.assertEqual(audit.canonical_bytes(rebuilt), self.audit_raw)
        self.assertEqual(audit.verify_witness()["metadata"]["round"], 189)
        rows = self.audit_result["exact_low_order_assignments"]
        self.assertEqual([row["joint_polynomial"] for row in rows], [
            "q+t", "t^4+qt+qt^3+q^2t^2+q^3t+q^4",
        ])
        self.assertEqual(rows[1]["generated_terms"], [
            [0, 4, 1], [1, 1, 1], [1, 3, 1],
            [2, 2, 1], [3, 1, 1], [4, 0, 1],
        ])
        self.assertTrue(all(row["exact_target_match"] for row in rows))
        self.assertTrue(all(row["assignment_is_target_guided_finite_witness"] for row in rows))

    def test_06_third_order_obstruction_and_saved_target_tampering(self) -> None:
        third = self.audit_result["third_order_area_one_obstruction"]
        self.assertEqual(third["balanced_area_one_words"], ["NENNEE", "NNEENE"])
        self.assertEqual(third["balanced_area_one_fiber_size"], 2)
        self.assertEqual(third["saved_target_area_one_terms"],
                         [[1, 4, 1], [1, 6, 1], [1, 8, 1]])
        self.assertEqual([case["generated_coefficient_from_balanced_fiber_alone"]
                          for case in third["common_label_cases"]], [2, 2, 2, 2])
        self.assertEqual([case["saved_target_coefficient"]
                          for case in third["common_label_cases"]], [1, 1, 1, 0])
        self.assertFalse(third["assignment_exists"])
        self.assertTrue(third["finite_saved_target_evidence"])
        self.assertFalse(third["target_free_arbitrary_order_claim"])
        with tempfile.TemporaryDirectory() as directory:
            changed_path = Path(directory) / "targets.json"
            changed = json.loads((ROOT / "data/polynomials.json").read_text(encoding="utf-8"))
            case = next(case for case in changed["cases"] if case["n"] == 3)
            term = next(term for term in case["terms"] if term[:2] == [1, 4])
            term[2] = 2
            changed_path.write_text(json.dumps(changed), encoding="utf-8")
            with self.assertRaises(audit.VerificationError):
                audit.build_analysis(changed_path)

    def test_07_write_protection_witness_tampering_and_optimized_refusal(self) -> None:
        for module, result in ((obstruction, self.result), (audit, self.audit_result)):
            with self.subTest(module=module.__name__):
                with tempfile.TemporaryDirectory() as directory:
                    path = Path(directory) / "witness.json"
                    module.write_new(result, path)
                    with self.assertRaises(module.VerificationError):
                        module.write_new(result, path)
                    changed = json.loads(path.read_text(encoding="utf-8"))
                    changed["summary"]["original_problem_solved"] = True
                    path.write_bytes(module.canonical_bytes(changed))
                    with self.assertRaises(module.VerificationError):
                        module.verify_witness(path)
        for relative in (
            "src/typeb/transport/area_shape_partner_obstruction.py",
            "src/typeb/transport/area_shape_low_order_target_audit.py",
        ):
            optimized = run_python(relative, "--verify", optimized=True)
            self.assertEqual(optimized.returncode, 2, relative)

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
        for claim in registry["claims"][:5]:
            self.assertFalse(claim["reads_target_coefficients"])
        self.assertFalse(registry["claims"][5]["reads_target_coefficients"])
        self.assertFalse(registry["claims"][6]["reads_target_coefficients"])
        self.assertTrue(registry["claims"][7]["reads_target_coefficients"])
        self.assertTrue(all(not claim["conditional_target"] for claim in registry["claims"]))
        for claim in registry["claims"][:3]:
            self.assertEqual(claim["witnesses"][0]["sha256"], DURFEE_SHA256)
        for claim in registry["claims"][3:5]:
            self.assertEqual(claim["witnesses"][0]["sha256"], ROUND188_SHA256)
        for claim in registry["claims"][5:7]:
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
        self.assertEqual(registry["claims"][7]["witnesses"][0]["sha256"],
                         EXPECTED_AUDIT_SHA256)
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
        document = (ROOT / "文档/定理/面积形状联合统计量障碍.md").read_text(encoding="utf-8")
        for text in (
            "第195节", "定理195.1", "推论195.2", "非负子集和", "n\\ge4",
            "一、二阶存在，每个 \\(n\\ge3\\) 不存在", "不是**全程无目标证明",
            "不自动开始第190轮",
        ):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读面积形状partner障碍验证.py")', quick)
        self.assertIn('run("src/typeb/transport/area_shape_partner_obstruction.py", "--verify")', quick)
        self.assertIn('run("src/typeb/transport/area_shape_low_order_target_audit.py", "--verify")', quick)
        current_round = yaml.safe_load(
            (ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))["snapshot"]["through_round"]
        for path, text in (
            (ROOT / "README.md", f"当前正式成果到第{current_round}轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第189轮"),
            (ROOT / "文档/路线图02.md", f"当前全局路线裁决（第{current_round}轮）"),
            (ROOT / "文档/定理/README02.md", "面积形状联合统计量障碍.md"),
            (ROOT / "文档/复现02.md", "第189轮聚焦验收记录"),
            (ROOT / "思维过程/第189轮-2026-12-07.md", "第189轮"),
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
        main_source = (ROOT / "src/typeb/transport/area_shape_partner_obstruction.py").read_text(
            encoding="utf-8")
        for text in (main_source, source):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("area_shape_low_order_target_audit", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        audit_source = (ROOT / "src/typeb/transport/area_shape_low_order_target_audit.py").read_text(
            encoding="utf-8")
        self.assertIn('ROOT / "data" / "polynomials.json"', audit_source)
        self.assertNotIn("joint.build_analysis", audit_source)
        for key in ("saved_target_coefficients_used", "solver_used",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])
        self.assertTrue(self.audit_result["summary"]["saved_target_coefficients_used"])
        self.assertFalse(self.audit_result["summary"]["solver_used"])
        self.assertFalse(self.audit_result["summary"]["original_problem_solved"])

    def test_11_theorem_scope_counts_and_low_order_boundary(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["direct_exclusion_for_all_n_at_least"], 4)
        self.assertFalse(theorem["finite_enumeration_used_in_proof"])
        self.assertFalse(theorem["saved_target_used"])
        self.assertFalse(theorem["solver_used"])
        summary = self.result["summary"]
        self.assertTrue(summary["arbitrary_nonuniform_area_shape_labels_allowed"])
        self.assertFalse(summary["orders_one_to_three_decided_by_this_target_free_theorem"])
        self.assertFalse(summary["separate_saved_target_low_order_audit_included"])
        self.assertEqual(summary["paths_checked_per_order_sum"], 1274)
        self.assertEqual(summary["closed_form_family_records"], 286)
        self.assertEqual(summary["pure_arithmetic_replay_orders"], [2, 3, 4, 5, 12, 20, 50])
        audit_summary = self.audit_result["summary"]
        self.assertEqual(audit_summary["exact_area_shape_partner_assignment_exists_at_orders"], [1, 2])
        self.assertFalse(audit_summary["area_shape_partner_assignment_exists_at_order_3"])
        self.assertFalse(audit_summary["orders_at_least_4_claimed_by_this_audit"])
        self.assertTrue(audit_summary["order_3_obstruction_is_finite_saved_target_audit"])

    def test_12_all_direct_old_witness_hashes_remain_frozen(self) -> None:
        expected = {
            "durfee-square-fiber-obstruction.json": (30304, DURFEE_SHA256),
            "hawkes-self-conjugate-obstruction.json": (
                19376, "d52d0133943aeccbe2cd6bfedd9a66acedd4793fdf3ac8d192167f9282308f41"),
            "central-dyck-cell-fold.json": (
                413659, "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c"),
            "two-row-shape-partner-obstruction.json": (50341, ROUND188_SHA256),
        }
        for name, fixed in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual((len(raw), hashlib.sha256(raw).hexdigest()), fixed, name)


if __name__ == "__main__":
    unittest.main()
