#!/usr/bin/env python3
"""第163轮聚焦专项；只验证主指数边界、仿射位置障碍和冻结边界。"""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import math
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from typeb.transport import astb_zero_return_major_boundary as main

WITNESS = ROOT / "见证" / "运输" / "astb-zero-return-major-boundary.json"
EXPECTED_HASH = "70867b673df85e4724eccccc9f8f9f0f8b99781635cfb0409df5442b6120c39f"
EXPECTED_SIZE = 64525
INDEPENDENT_PATH = ROOT / "测试" / "只读零返回主指数边界验证.py"
SPEC = importlib.util.spec_from_file_location("round163_independent", INDEPENDENT_PATH)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError("cannot load the independent round-163 replay")
independent = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(independent)


def bytecode(function: object) -> bytes:
    """Unwrap lru_cache before comparing genuinely different implementations."""
    wrapped = getattr(function, "__wrapped__", function)
    return wrapped.__code__.co_code


class Round163Tests(unittest.TestCase):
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
        metadata = self.saved["metadata"]
        self.assertEqual(metadata["round"], 163)
        self.assertEqual(metadata["section"], 169)
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["natural_area_partner_constructed"])
        self.assertFalse(metadata["individual_second_exponent_identified"])
        self.assertFalse(metadata["original_problem_solved"])
        self.assertIn("arXiv:2010.11157", metadata["literature_boundary"])
        self.assertIn("No external first-discovery claim",
                      metadata["literature_boundary"])
        self.assertFalse(self.saved["evidence_boundary"]["original_problem_solved"])

    def test_02_main_and_independent_complete_replays_match(self) -> None:
        self.assertEqual(self.rebuilt, self.saved)
        self.assertEqual(self.independent_analysis, self.saved)
        self.assertEqual(main.canonical_bytes(self.rebuilt), self.raw)
        self.assertEqual(independent.canonical_bytes(self.independent_analysis),
                         self.raw)
        for name in ("balanced_words", "signed_zero_return_decomposition",
                     "sign_adjacency_polynomial", "catalan_composition"):
            self.assertNotEqual(bytecode(getattr(main, name)),
                                bytecode(getattr(independent, name)), name)

    def test_03_exhaustive_major_decompositions_and_explicit_examples(self) -> None:
        for n in range(9):
            words = main.balanced_words(n)
            self.assertEqual(words, independent.balanced_words(n))
            for word in words:
                row = main.major_decomposition(word)
                self.assertEqual(row, independent.major_decomposition(word))
                self.assertEqual(row["des"], main.des(word))
                self.assertEqual(row["maj"], main.maj(word))
                self.assertEqual(row["cdes"],
                                 len(main.cyclic_descent_positions(word)))
                self.assertEqual(row["des"],
                                 row["internal_des"] + row["boundary_des"])
                self.assertEqual(
                    row["maj"],
                    row["internal_major"] + row["affine_start_major"] +
                    row["boundary_major"])
        examples = self.saved["examples"]
        self.assertEqual([row["word"] for row in examples],
                         ["101001", "0101", "0110"])
        self.assertEqual([row["block_signs"] for row in examples],
                         ["++-", "--", "-+"])
        self.assertEqual([(row["des"], row["maj"], row["cdes"])
                          for row in examples], [(2, 4, 2), (1, 2, 2), (1, 3, 1)])
        self.assertEqual(examples[1]["negative_negative_boundary_positions"], [2])
        self.assertEqual(examples[0]["affine_start_major"], 2)
        summary = self.saved["summary"]
        self.assertEqual(summary["balanced_words_checked"], 17577)
        self.assertEqual(summary["major_decompositions_checked"], 17577)
        self.assertEqual(summary["des_maj_cdes_reconstructions_checked"], 17577)
        self.assertEqual(summary["negative_negative_boundaries_checked"], 13057)
        self.assertEqual(summary["joint_distribution_cells_checked"], 121)

    def test_04_sign_series_recurrence_and_catalan_factorization(self) -> None:
        expected = [(2,), (3, 1), (5, 2, 1), (8, 5, 2, 1)]
        for r in range(1, 51):
            polynomial = main.sign_adjacency_polynomial(r)
            self.assertEqual(polynomial, independent.sign_adjacency_polynomial(r))
            self.assertEqual(len(polynomial), r)
            self.assertEqual(sum(polynomial), 2 ** r)
            self.assertEqual(polynomial[0], main.fibonacci(r + 2))
            if r <= len(expected):
                self.assertEqual(polynomial, expected[r - 1])
            if r == 1:
                self.assertEqual(polynomial, (2,))
            else:
                self.assertEqual(polynomial[-1], 1)
            if r >= 3:
                self.assertEqual(polynomial[-2], 2)
                previous = main.sign_adjacency_polynomial(r - 1)
                earlier = main.sign_adjacency_polynomial(r - 2)
                for degree in range(r):
                    value = ((previous[degree] if degree < len(previous) else 0) +
                             (previous[degree - 1] if 0 < degree <= len(previous) else 0) +
                             (earlier[degree] if degree < len(earlier) else 0) -
                             (earlier[degree - 1] if 0 < degree <= len(earlier) else 0))
                    self.assertEqual(value, polynomial[degree], (r, degree))
            self.assertEqual(self.saved["sign_adjacency_formula"]["rows"][r - 1],
                             main.sign_formula_certificate(r))
            self.assertEqual(main.sign_formula_certificate(r),
                             independent.sign_formula_certificate(r))
        definitions = self.saved["definitions"]
        self.assertEqual(definitions["joint_generating_function"],
                         "F(x,z,y)=1+S(z*x*C(x),y)")
        self.assertEqual(definitions["at_y_1"],
                         "F(x,z,1)=1/(1-2*z*x*C(x))")
        for n in range(9):
            distribution = Counter()
            if n == 0:
                distribution[(0, 0)] = 1
            else:
                for r in range(1, n + 1):
                    composition = main.catalan_composition(n, r)
                    self.assertEqual(composition,
                                     independent.catalan_composition(n, r))
                    for a, signs in enumerate(main.sign_adjacency_polynomial(r)):
                        if signs:
                            distribution[(r, a)] = signs * composition
            expected_cells = {
                (row["blocks"], row["negative_negative_adjacencies"]): row["count"]
                for row in self.saved["exhaustive_orders"][n]["joint_distribution"]
            }
            self.assertEqual(distribution, Counter(expected_cells), n)
            self.assertEqual(sum(distribution.values()), math.comb(2 * n, n))

    def test_05_main_band_closed_forms(self) -> None:
        band = self.saved["main_band_major"]
        self.assertEqual(band["formula_range"], [1, 50])
        self.assertEqual(band["orders_checked"], 50)
        for n in (1, 2, 3, 17, 50):
            zero, full = main.main_band_words(n)
            self.assertEqual((zero, full), independent.main_band_words(n))
            previous = "" if n == 1 else main.main_band_words(n - 1)[0]
            self.assertEqual(full, previous + "10")
            row = main.verify_main_band_major(n)
            self.assertEqual(row, independent.verify_main_band_major(n))
            self.assertEqual(row, band["rows"][n - 1])
            self.assertEqual(row["zero_des_maj_cdes"], [0, 0, 1])
            self.assertEqual(row["full_des_maj_cdes"], [1, 2 * n - 1, 1])
            self.assertEqual(row["full_affine_start_major"], 2 * (n - 1))
            self.assertEqual(row["full_boundary_major"], 0)

    def test_06_isolated_affine_obstruction_and_exact_scope(self) -> None:
        audit = self.saved["isolated_affine_sign_boundary_obstruction"]
        self.assertEqual(audit, main.isolated_affine_sign_boundary_obstruction())
        self.assertEqual(audit, independent.isolated_affine_sign_boundary_obstruction())
        self.assertFalse(audit["saved_target_file_read"])
        self.assertFalse(audit["candidate_constructed"])
        self.assertEqual(audit["audit_phase"],
                         "post-construction isolated necessary-endpoint audit")
        conflict = audit["minimal_conflict"]
        self.assertEqual((conflict["zero_1"], conflict["full_1"],
                          conflict["full_2"], conflict["full_3"]),
                         ("01", "10", "0110", "001110"))
        self.assertEqual(conflict["twice_B_required_by_first_two_equations"], -3)
        self.assertEqual(conflict["A_required_by_first_two_equations_over_reals"], 2)
        self.assertEqual(conflict["real_relaxation_residual_at_m_3"], 2)
        for m in (1, 2, 3, 16, 49):
            row = audit["rows"][m]
            self.assertEqual(row["m_equals_n_minus_1"], m)
            self.assertEqual(row["required_zero_value"], (m + 1) ** 2)
            self.assertEqual(row["required_full_value"], 0)
        self.assertEqual(9 + 2 + 3 * (-3), 2)
        self.assertEqual(len(audit["does_not_exclude"]), 4)
        self.assertTrue(any("nonlinear block-position" in text
                            for text in audit["does_not_exclude"]))
        self.assertTrue(any("full block interiors" in text
                            for text in audit["does_not_exclude"]))
        self.assertTrue(any("directly on Type B paths" in text
                            for text in audit["does_not_exclude"]))

    def test_07_frozen_verification_and_tamper_rejection(self) -> None:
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
                tampered["metadata"]["round"] = 164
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
                                            "noncanonical"):
                    independent.verify_witness(noncanonical)
        finally:
            independent.EXPECTED_HASH = old_hash

    def test_08_no_overwrite_and_input_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "keep.json"
            path.write_bytes(b"keep")
            with self.assertRaisesRegex(main.VerificationError, "refuse to overwrite"):
                main.write_new(self.rebuilt, path)
            self.assertEqual(path.read_bytes(), b"keep")
        for bad in ("0", "1", "110", "1000", "001"):
            with self.assertRaises(main.VerificationError):
                main.validate_balanced(bad)
        for bad in ("", "0110", "00", "11", "010"):
            with self.assertRaises(main.VerificationError):
                main.decode_primitive_block(bad)
        for bad_order in (-1, True, 1.0):
            with self.assertRaises(main.VerificationError):
                main.sign_adjacency_polynomial(bad_order)
            with self.assertRaises(independent.VerificationError):
                independent.sign_adjacency_polynomial(bad_order)
            with self.assertRaises(main.VerificationError):
                main.catalan_composition(bad_order, 1)
        with self.assertRaises(main.VerificationError):
            main.main_band_words(0)
        with self.assertRaises(main.VerificationError):
            main.make_block("?", "")
        self.assertEqual(main.major_decomposition("")["cdes"], 0)

    def test_09_ordinary_and_optimized_command_line_replays(self) -> None:
        ordinary = self.run_script(INDEPENDENT_PATH)
        self.assertEqual(ordinary.returncode, 0, ordinary.stderr)
        optimized = self.run_script(INDEPENDENT_PATH, optimized=True)
        self.assertEqual(optimized.returncode, 0, optimized.stderr)
        self.assertEqual(ordinary.stdout, optimized.stdout)
        report = json.loads(ordinary.stdout)
        self.assertEqual(report["status"], "ok")
        self.assertTrue(report["independent"])
        self.assertEqual(report["round"], 163)
        self.assertEqual(report["bytes"], EXPECTED_SIZE)
        self.assertEqual(report["sha256"], EXPECTED_HASH)
        main_path = ROOT / "src/typeb/transport/astb_zero_return_major_boundary.py"
        main_verify = self.run_script(main_path, "--verify")
        self.assertEqual(main_verify.returncode, 0, main_verify.stderr)
        self.assertEqual(json.loads(main_verify.stdout)["sha256"], EXPECTED_HASH)
        main_optimized = self.run_script(main_path, "--verify", optimized=True)
        self.assertNotEqual(main_optimized.returncode, 0)
        self.assertIn("optimized mode is refused",
                      main_optimized.stdout + main_optimized.stderr)

    def test_10_ast_target_isolation_and_no_independent_writes(self) -> None:
        main_path = ROOT / "src/typeb/transport/astb_zero_return_major_boundary.py"
        for path in (main_path, INDEPENDENT_PATH, Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            imported = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    imported.update(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    imported.add(node.module)
                self.assertFalse(isinstance(node, ast.Assert), f"assert in {path}")
            self.assertFalse(any(name.startswith(("scipy", "z3", "ortools", "pulp"))
                                 for name in imported))
        for path in (main_path, INDEPENDENT_PATH):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("polynomials.json", text)
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("saved_residuals(", text)
            self.assertNotIn("--force", text)
        verifier = INDEPENDENT_PATH.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", verifier)
        self.assertNotIn("import typeb", verifier)
        self.assertNotIn("write_bytes(", verifier)
        self.assertNotIn("write_text(", verifier)

    def test_11_navigation_registry_and_evidence_boundaries(self) -> None:
        relative_paths = [
            "文档/定理/零返回主指数边界与仿射位置障碍.md",
            "思维过程/第163轮-2026-12-06.md",
            "测试/只读零返回主指数边界验证.py",
        ]
        for relative in relative_paths:
            self.assertTrue((ROOT / relative).is_file(), relative)
        theorem = (ROOT / relative_paths[0]).read_text(encoding="utf-8")
        for text in ("定理169.1", "定理169.2", "定理169.3", "定理169.4",
                     "arXiv:2010.11157", "不是自然 partner 的不存在定理"):
            self.assertIn(text, theorem)
        for relative in ("README.md", "成果.md", "文档/定理/README.md",
                         "文档/路线图.md", "文档/文献.md", "文档/复现.md",
                         "测试/README.md", "主张登记.yaml"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("零返回主指数边界与仿射位置障碍", text, relative)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("id: T220", registry)
        self.assertIn("id: T221", registry)
        self.assertIn("through_round: 165", registry)
        route = (ROOT / "文档/路线图.md").read_text(encoding="utf-8")
        for round_number in (160, 161, 162, 163):
            self.assertIn(f"当前全局路线裁决（第{round_number}轮）", route)
        self.assertEqual(route.count("当前全局路线裁决（第163轮）"), 1)
        boundary = self.saved["evidence_boundary"]
        self.assertFalse(boundary["natural_area_partner_constructed"])
        self.assertFalse(boundary["actual_individual_second_exponent_identified"])
        self.assertFalse(boundary["arbitrary_order_saved_target_proved"])
        self.assertFalse(boundary["complete_target_decomposition_constructed"])
        self.assertFalse(boundary["original_problem_solved"])

    def test_12_adjacent_formal_witnesses_remain_unchanged(self) -> None:
        expected = {
            "astb-zero-return-block-obstruction.json": (
                43729,
                "e4394a4ed123c91bcf32411c83c6db0b3b8906c771a448857cff79495a288ed7"),
            "astb-origin-height-stabilizer.json": (
                16790,
                "af48b9630af9a167a17d36c6db4241767bbb8ac0f89c2a6c1dd148b0ccd0e139"),
            "astb-primitive-block-fiber.json": (
                10287,
                "f730b528e9b507cb05d1d5818cfce4e68c878bd791ec20c63a8b8b1eb25177d1"),
            "astb-first-return-peak-recursion.json": (
                75317,
                "8f6b72a57c4ed358199ac16e07c21ab0b56811c19c85cfe0076855212f5b9de0"),
        }
        for filename, (size, digest) in expected.items():
            raw = (ROOT / "见证" / "运输" / filename).read_bytes()
            self.assertEqual(len(raw), size, filename)
            self.assertEqual(hashlib.sha256(raw).hexdigest(), digest, filename)


if __name__ == "__main__":
    unittest.main()
