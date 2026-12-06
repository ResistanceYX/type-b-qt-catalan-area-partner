#!/usr/bin/env python3
"""第161轮聚焦专项；只验证首返峰谷闭包、独立重放和冻结边界。"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from typeb.transport import astb_first_return_peak_recursion as main

WITNESS = ROOT / "见证" / "运输" / "astb-first-return-peak-recursion.json"
EXPECTED_HASH = "8f6b72a57c4ed358199ac16e07c21ab0b56811c19c85cfe0076855212f5b9de0"
EXPECTED_SIZE = 75317
INDEPENDENT_PATH = ROOT / "测试" / "只读首返峰谷递推验证.py"
SPEC = importlib.util.spec_from_file_location("round161_independent", INDEPENDENT_PATH)
assert SPEC is not None and SPEC.loader is not None
independent = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(independent)


class Round161Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.saved = json.loads(cls.raw)
        cls.rebuilt = main.build_analysis()
        cls.independent_analysis = independent.build_analysis()

    def run_script(self, script: Path, *arguments: str,
                   optimized: bool = False) -> subprocess.CompletedProcess[str]:
        command = [sys.executable]
        if optimized:
            command.append("-O")
        command.extend([str(script), *arguments])
        return subprocess.run(command, cwd=ROOT, text=True,
                              capture_output=True, timeout=180, check=False)

    def test_01_frozen_witness_and_metadata(self) -> None:
        self.assertEqual(len(self.raw), EXPECTED_SIZE)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(self.raw, main.canonical_bytes(self.saved))
        self.assertEqual(self.saved["metadata"]["round"], 161)
        self.assertEqual(self.saved["metadata"]["section"], 167)
        self.assertFalse(self.saved["metadata"]["target_file_read"])
        self.assertFalse(self.saved["metadata"]["solver_used"])
        self.assertFalse(self.saved["metadata"]["natural_area_partner_constructed"])
        self.assertFalse(self.saved["evidence_boundary"]["original_problem_solved"])

    def test_02_main_and_independent_complete_replays_match(self) -> None:
        self.assertEqual(self.rebuilt, self.saved)
        self.assertEqual(self.independent_analysis, self.saved)
        self.assertEqual(main.canonical_bytes(self.rebuilt), self.raw)
        self.assertEqual(independent.canonical_bytes(self.independent_analysis),
                         self.raw)
        self.assertNotEqual(main.dyck_words.__code__.co_code,
                            independent.dyck_words.__code__.co_code)
        self.assertNotEqual(main.direct_statistics.__code__.co_code,
                            independent.direct_statistics.__code__.co_code)

    def test_03_exhaustive_statistics_and_polynomials(self) -> None:
        expected_terms = [1, 1, 2, 5, 14, 40, 108, 291, 718]
        self.assertEqual([row["joint_polynomial_term_count"]
                          for row in self.saved["exhaustive_orders"]],
                         expected_terms)
        for n in range(9):
            words = main.dyck_words(n)
            independent_words = independent.dyck_words(n)
            self.assertEqual(words, independent_words)
            self.assertEqual(main.direct_polynomial(n), main.joint_polynomial(n))
            self.assertEqual(independent.direct_polynomial(n),
                             independent.joint_polynomial(n))
            self.assertEqual(main.direct_polynomial(n),
                             independent.direct_polynomial(n))
            for word in words:
                direct = main.direct_statistics(word)
                self.assertEqual(direct, main.recursive_statistics(word))
                self.assertEqual(direct, independent.direct_statistics(word))
                self.assertEqual(direct, independent.recursive_statistics(word))
        summary = self.saved["summary"]
        self.assertEqual(summary["direct_recursive_statistic_checks"], 2056)
        self.assertEqual(summary["nonempty_dyck_words_checked"], 2055)
        self.assertEqual(summary["peak_valley_identity_checks"], 2055)
        self.assertEqual(summary["joint_polynomial_terms_checked"], 1180)

    def test_04_run_identities_and_empty_word_exception(self) -> None:
        self.assertEqual(main.direct_statistics(""), (0, 0, 0, 0, 0, 0))
        for n in range(1, 9):
            for word in main.dyck_words(n):
                alpha, p, major, height, valleys, valley_major = \
                    independent.direct_statistics(word)
                self.assertEqual(p, valleys + 1)
                self.assertEqual(major - valley_major, n)
                runs = independent.run_lengths(word)
                self.assertEqual(p, len(runs))
                self.assertEqual(sum(a for a, _ in runs), n)
                self.assertGreaterEqual(alpha, 0)
                self.assertGreaterEqual(height, 0)

    def test_05_first_return_shift_sources(self) -> None:
        # u=10,v=10,k=2 isolates the left shift, height lift and right shift.
        word = "110010"
        u, v, k = main.first_return_split(word)
        self.assertEqual((u, v, k), ("10", "10", 2))
        self.assertEqual(main.direct_statistics(u), (0, 1, 1, 0, 0, 0))
        self.assertEqual(main.direct_statistics(v), (0, 1, 1, 0, 0, 0))
        self.assertEqual(main.direct_statistics(word), (1, 2, 7, 1, 1, 4))
        self.assertEqual(main.recursive_statistics(word),
                         main.direct_statistics(word))

    def test_06_arbitrary_order_four_family_formulas(self) -> None:
        for n in (4, 5, 6, 17, 50):
            words = main.family_words(n)
            expected = (
                (3, n - 2, n * n - 4 * n + 10, 2),
                (3, n - 1, n * n - 2 * n + 4, 3),
                (1, n - 1, n * n - 2 * n + 4, 1),
                (1, n - 1, n * n - 2 * n + 2, 1),
            )
            self.assertEqual(tuple(main.direct_statistics(w)[:4] for w in words),
                             expected)
            self.assertEqual(tuple(independent.direct_statistics(w)[:4]
                                   for w in words), expected)
            self.assertEqual(main.verify_family_order(n),
                             independent.verify_family_order(n))
        fourth = self.saved["examples"]["fourth_order_area_major_height"]
        self.assertEqual(fourth["words"],
                         ["11100010", "11010100", "10110010", "10101100"])

    def test_07_area_is_not_determined_by_peak_major_height(self) -> None:
        for n in (5, 6, 17, 50):
            words = main.area_family_words(n)
            stats = tuple(independent.direct_statistics(w) for w in words)
            self.assertEqual(tuple(s[0] for s in stats), (4, 3))
            shared = (n - 2, n * n - 4 * n + 11, 3)
            self.assertEqual(tuple(s[1:4] for s in stats), (shared, shared))
            self.assertEqual(main.verify_area_family_order(n),
                             independent.verify_area_family_order(n))
        fifth = self.saved["examples"][
            "fifth_order_area_separation_with_p_M_H_fixed"]
        self.assertEqual(fifth["shared_p_M_H"], [3, 16, 3])

    def test_08_peak_height_is_not_determined_by_area_peak_major(self) -> None:
        for n in (6, 7, 17, 50):
            words = main.height_family_words(n)
            stats = tuple(independent.direct_statistics(w) for w in words)
            expected = (6, n - 3, n * n - 6 * n + 18)
            self.assertEqual(tuple(s[:3] for s in stats), (expected, expected))
            self.assertEqual(tuple(s[3] for s in stats), (5, 3))
            self.assertEqual(main.verify_height_family_order(n),
                             independent.verify_height_family_order(n))
        sixth = self.saved["examples"]["sixth_order_peak_height_separation"]
        self.assertEqual(sixth["shared_alpha_p_M"], [6, 3, 18])

    def test_09_phase_obstruction_scope_and_endpoints(self) -> None:
        phase = self.saved["phase_obstruction"]
        self.assertEqual(phase["formula_range"], [2, 50])
        self.assertEqual(phase["orders_checked"], 49)
        self.assertIn("does not exclude statistics defined directly", phase["scope"])
        for n in (2, 3, 17, 50):
            row = phase["rows"][n - 2]
            self.assertEqual(row["shared_dyck_representative"], "1" * n + "0" * n)
            self.assertEqual(row["shared_alpha_p_M_H_l_N"],
                             [n * (n - 1) // 2, 1, n, n - 1, 0, 0])
            self.assertEqual(row["required_zero_second_exponent"], n * n)
            self.assertEqual(row["required_full_second_exponent"], 0)
            self.assertFalse(row["representative_only_statistic_can_distinguish_endpoints"])
        self.assertEqual(main.phase_obstruction_certificate(),
                         independent.phase_obstruction_certificate())

    def test_10_frozen_verification_and_tamper_rejection(self) -> None:
        self.assertEqual(main.verify_witness(WITNESS), self.saved)
        old_hash = independent.EXPECTED_HASH
        try:
            independent.EXPECTED_HASH = EXPECTED_HASH
            self.assertEqual(independent.verify_witness(WITNESS), self.saved)
            independent.EXPECTED_HASH = "0" * 64
            with self.assertRaisesRegex(independent.VerificationError, "sha256"):
                independent.verify_witness(WITNESS)
            with tempfile.TemporaryDirectory() as directory:
                changed = Path(directory) / "changed.json"
                tampered = json.loads(self.raw)
                tampered["metadata"]["round"] = 162
                changed.write_bytes(independent.canonical_bytes(tampered))
                independent.EXPECTED_HASH = hashlib.sha256(changed.read_bytes()).hexdigest()
                with self.assertRaisesRegex(independent.VerificationError,
                                            "field mismatch"):
                    independent.verify_witness(changed)
                noncanonical = Path(directory) / "noncanonical.json"
                noncanonical.write_bytes(self.raw + b" ")
                independent.EXPECTED_HASH = hashlib.sha256(
                    noncanonical.read_bytes()).hexdigest()
                with self.assertRaisesRegex(independent.VerificationError,
                                            "byte mismatch"):
                    independent.verify_witness(noncanonical)
        finally:
            independent.EXPECTED_HASH = old_hash

    def test_11_no_overwrite_and_input_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "keep.json"
            path.write_bytes(b"keep")
            with self.assertRaisesRegex(main.VerificationError, "refuse to overwrite"):
                main.write_new(self.rebuilt, path)
            self.assertEqual(path.read_bytes(), b"keep")
        for bad in ("0", "01", "110", "1001"):
            with self.assertRaises(main.VerificationError):
                main.direct_statistics(bad)
        with self.assertRaisesRegex(main.VerificationError, "empty"):
            main.first_return_split("")
        for bad_order in (-1, True, 1.0):
            with self.assertRaises(main.VerificationError):
                main.joint_polynomial(bad_order)

    def test_12_ordinary_and_optimized_command_line_replays(self) -> None:
        ordinary = self.run_script(INDEPENDENT_PATH)
        self.assertEqual(ordinary.returncode, 0, ordinary.stderr)
        optimized = self.run_script(INDEPENDENT_PATH, optimized=True)
        self.assertEqual(optimized.returncode, 0, optimized.stderr)
        self.assertEqual(ordinary.stdout, optimized.stdout)
        report = json.loads(ordinary.stdout)
        self.assertEqual(report["status"], "ok")
        self.assertTrue(report["independent"])
        self.assertEqual(report["bytes"], EXPECTED_SIZE)
        self.assertEqual(report["sha256"], EXPECTED_HASH)
        main_verify = self.run_script(
            ROOT / "src/typeb/transport/astb_first_return_peak_recursion.py",
            "--verify")
        self.assertEqual(main_verify.returncode, 0, main_verify.stderr)
        main_optimized = self.run_script(
            ROOT / "src/typeb/transport/astb_first_return_peak_recursion.py",
            "--verify", optimized=True)
        self.assertNotEqual(main_optimized.returncode, 0)
        self.assertIn("optimized mode is refused",
                      main_optimized.stdout + main_optimized.stderr)

    def test_13_navigation_registry_and_evidence_boundaries(self) -> None:
        relative_paths = [
            "文档/定理/首返峰谷联合递推与相位障碍.md",
            "思维过程/第161轮-2026-12-06.md",
            "测试/只读首返峰谷递推验证.py",
        ]
        for relative in relative_paths:
            self.assertTrue((ROOT / relative).is_file(), relative)
        theorem = (ROOT / relative_paths[0]).read_text(encoding="utf-8")
        for text in ("定理167.1", "定理167.2", "arXiv:1112.6014",
                     "没有解决任意阶保存目标"):
            self.assertIn(text, theorem)
        for relative in ("README.md", "成果.md", "文档/定理/README.md",
                         "文档/路线图.md", "文档/文献.md", "文档/复现.md",
                         "测试/README.md", "主张登记.yaml"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("首返峰谷联合递推与相位障碍", text, relative)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("id: T216", registry)
        self.assertIn("id: T217", registry)
        self.assertIn("through_round: 162", registry)
        route = (ROOT / "文档/路线图.md").read_text(encoding="utf-8")
        self.assertIn("当前全局路线裁决（第159轮）", route)
        self.assertIn("当前全局路线裁决（第160轮）", route)
        self.assertIn("当前全局路线裁决（第161轮）", route)
        self.assertEqual(route.count("当前全局路线裁决（第161轮）"), 1)


if __name__ == "__main__":
    unittest.main()
