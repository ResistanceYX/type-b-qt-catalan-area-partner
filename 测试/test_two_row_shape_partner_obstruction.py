#!/usr/bin/env python3
"""Focused Round 188 regression tests; no saved-target comparison."""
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

from typeb.transport import two_row_shape_partner_obstruction as obstruction

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/two-row-shape-partner-obstruction.json"
INDEPENDENT = ROOT / "测试/只读二行形状partner障碍验证.py"
EXPECTED_SIZE = 50341
EXPECTED_SHA256 = "6106ee51ea0b294bb4f774af12b1f234c87fcbf7c0a48192c34572027e0c210a"
ROUND189_MAIN_SHA256 = "de8aedae77304f2bee85a94e275d2b91c13d7ca554511650afd28254b3df388d"
ROUND189_AUDIT_SHA256 = "009e9ccfecc6d971103b945dec970d1c5fcc72447d08d8251e2498d33fe6e454"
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


class Round188Tests(unittest.TestCase):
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
        verified = obstruction.verify_witness()
        self.assertEqual(verified["metadata"]["round"], 188)

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读二行形状partner障碍验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_shape_tableau_strict_coordinates_and_census(self) -> None:
        for n in range(1, 7):
            with self.subTest(order=n):
                row = obstruction.verify_order(n)
                self.assertTrue(row["shape_only_obstruction"] == (n >= 2))
                self.assertEqual(row["balanced_shape"], [n, n])
                self.assertTrue(row["balanced_shape_count_is_catalan"])
                self.assertEqual(row["source_coefficient_if_partner"], n - 1)
                self.assertEqual(row["transpose_coefficient"], 0)
        for word in ("NENE", "NENN", "NNEE", "NNEN", "NNNE", "NNNN"):
            row = obstruction.path_record(word)
            self.assertEqual(row["two_row_shape"], [4-row["east_count"], row["east_count"]])
            self.assertEqual(len(row["mu"]), row["east_count"])
            self.assertEqual(row["area"], 4-sum(row["mu"]))

    def test_04_arbitrary_order_collision_families(self) -> None:
        for n in (2, 3, 4, 10, 50):
            with self.subTest(order=n):
                rows = obstruction.closed_form_family_replays(n)
                self.assertEqual(len(rows), n + 2)
                collision = [row for row in rows
                             if row["family"] == "A" and row["area"] == 1
                             and row["two_row_shape"] == [n, n]]
                self.assertEqual(len(collision), n - 1)
                self.assertTrue(all(row["closed_form_matches"] for row in rows))
        # High-order arithmetic does not need a needless full path/diagram replay.
        for n in (1000, 10000):
            expected = obstruction.expected_family(n, "A", 0)
            self.assertEqual((expected["area"], expected["east_count"],
                              expected["two_row_shape"]), (1, n, [n, n]))
            self.assertGreater(n - 1, 0)
            self.assertNotEqual(obstruction.forced_shape_value_if_partner(n, 0), 1)

    def test_05_first_order_sharpness_and_second_order_display(self) -> None:
        first = self.result["first_order_shape_partner"]
        self.assertTrue(first["q_t_symmetric"])
        self.assertEqual(first["joint_polynomial"], "q+t")
        self.assertEqual([(row["word"], row["shape_value"]) for row in first["records"]],
                         [("NE", 1), ("NN", 0)])
        second = self.result["second_order_table"]
        self.assertEqual([(row["word"], row["area"], row["shape_value_if_partner"])
                          for row in second], [
            ("NENE", 0, 4), ("NENN", 1, None), ("NNEE", 1, 4),
            ("NNEN", 2, None), ("NNNE", 3, None), ("NNNN", 4, 0),
        ])
        self.assertEqual(self.result["finite_verification"][0]["source_coefficient_if_partner"], 0)
        self.assertFalse(self.result["finite_verification"][0]["shape_only_obstruction"])

    def test_06_write_protection_tampering_and_optimized_main_refusal(self) -> None:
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
            "src/typeb/transport/two_row_shape_partner_obstruction.py", "--verify",
            optimized=True,
        )
        self.assertEqual(optimized.returncode, 2)

    def test_07_registry_and_all_direct_old_hashes(self) -> None:
        base_path = ROOT / "主张登记.yaml"
        overview_path = ROOT / "成果.md"
        self.assertEqual(hashlib.sha256(base_path.read_bytes()).hexdigest(), BASE_REGISTRY_SHA256)
        self.assertEqual(hashlib.sha256(overview_path.read_bytes()).hexdigest(), BASE_OVERVIEW_SHA256)
        base = yaml.safe_load(base_path.read_text(encoding="utf-8"))
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(base["snapshot"]["through_round"], 186)
        self.assertIsNone(base["snapshot"]["segment"])
        self.assertEqual(len(base["claims"]), 300)
        current_round = registry["snapshot"]["through_round"]
        self.assertGreaterEqual(current_round, 193)
        self.assertEqual(registry["snapshot"]["base_through_round"], 186)
        self.assertEqual([claim["id"] for claim in registry["claims"][:20]],
                         [f"T{number}" for number in range(287, 307)])
        for claim in registry["claims"][:7]:
            self.assertFalse(claim["reads_target_coefficients"])
        self.assertTrue(registry["claims"][7]["reads_target_coefficients"])
        for claim in registry["claims"]:
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(len(claim["witnesses"]), 1)
        for claim in registry["claims"][:3]:
            self.assertEqual(claim["witnesses"][0]["sha256"],
                             "773f08f52e3ce4d541ac3c9e2843f9dbfe075f7c83be32c88bd7caeb4a0c6c77")
        for claim in registry["claims"][3:5]:
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
        for claim in registry["claims"][5:7]:
            self.assertEqual(claim["witnesses"][0]["sha256"], ROUND189_MAIN_SHA256)
        self.assertEqual(registry["claims"][7]["witnesses"][0]["sha256"],
                         ROUND189_AUDIT_SHA256)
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
        expected = {
            "durfee-square-fiber-obstruction.json": (
                30304, "773f08f52e3ce4d541ac3c9e2843f9dbfe075f7c83be32c88bd7caeb4a0c6c77"),
            "hawkes-self-conjugate-obstruction.json": (
                19376, "d52d0133943aeccbe2cd6bfedd9a66acedd4793fdf3ac8d192167f9282308f41"),
            "central-dyck-cell-fold.json": (
                413659, "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c"),
        }
        for name, (size, digest) in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual((len(raw), hashlib.sha256(raw).hexdigest()), (size, digest), name)

    def test_08_documentation_navigation_and_quick_entries(self) -> None:
        document = (ROOT / "文档/定理/二行形状统计量障碍.md").read_text(encoding="utf-8")
        for text in ("第194节", "定理194.1", "f(n,n)=n^2", "f(n,0)=0",
                     "唯一最长弦", "一阶是真实退化例外", "不自动开始第189轮"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读二行形状partner障碍验证.py")', quick)
        self.assertIn('run("src/typeb/transport/two_row_shape_partner_obstruction.py", "--verify")', quick)
        current_round = yaml.safe_load(
            (ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))["snapshot"]["through_round"]
        for path, text in (
            (ROOT / "README.md", f"当前正式成果到第{current_round}轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第188轮"),
            (ROOT / "文档/路线图02.md", f"当前全局路线裁决（第{current_round}轮）"),
            (ROOT / "文档/定理/README02.md", "二行形状统计量障碍.md"),
            (ROOT / "文档/复现02.md", "第188轮聚焦验收记录"),
            (ROOT / "思维过程/第188轮-2026-12-07.md", "第188轮"),
        ):
            self.assertIn(text, path.read_text(encoding="utf-8"), str(path))

    def test_09_independent_source_is_read_only_and_target_free(self) -> None:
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
        for path in (ROOT / "src/typeb/transport/two_row_shape_partner_obstruction.py", INDEPENDENT):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("data/polynomials", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        for key in ("saved_target_coefficients_used", "solver_used",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])

    def test_10_theorem_scope_and_witness_counts(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["direct_exclusion_for_all_n_at_least"], 2)
        self.assertFalse(theorem["finite_enumeration_used_in_proof"])
        self.assertFalse(theorem["saved_target_used"])
        self.assertFalse(theorem["solver_used"])
        summary = self.result["summary"]
        self.assertTrue(summary["arbitrary_nonuniform_shape_labels_allowed"])
        self.assertTrue(summary["first_order_shape_partner_exists"])
        self.assertEqual(summary["paths_checked_per_order_sum"], 1274)
        self.assertEqual(summary["closed_form_family_records"], 176)
        self.assertIn("Only shape-only statistics are excluded",
                      self.result["evidence_boundary"]["scope"])
        self.assertIn("does not exclude statistics using tableau entries",
                      theorem["conclusion"])


if __name__ == "__main__":
    unittest.main()
