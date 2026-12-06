#!/usr/bin/env python3
"""第162轮聚焦专项；只验证带号零返回块、可加障碍和冻结边界。"""
from __future__ import annotations

import ast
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
from typeb.transport import astb_zero_return_block_obstruction as main

WITNESS = ROOT / "见证" / "运输" / "astb-zero-return-block-obstruction.json"
EXPECTED_HASH = "e4394a4ed123c91bcf32411c83c6db0b3b8906c771a448857cff79495a288ed7"
EXPECTED_SIZE = 43729
INDEPENDENT_PATH = ROOT / "测试" / "只读零返回块障碍验证.py"
SPEC = importlib.util.spec_from_file_location("round162_independent", INDEPENDENT_PATH)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError("cannot load the independent round-162 replay")
independent = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(independent)


class Round162Tests(unittest.TestCase):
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
        self.assertEqual(metadata["round"], 162)
        self.assertEqual(metadata["section"], 168)
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["natural_area_partner_constructed"])
        self.assertFalse(metadata["individual_second_exponent_identified"])
        self.assertIn("arXiv:2010.11157", metadata["literature_boundary"])
        self.assertFalse(self.saved["evidence_boundary"]["original_problem_solved"])

    def test_02_main_and_independent_complete_replays_match(self) -> None:
        self.assertEqual(self.rebuilt, self.saved)
        self.assertEqual(self.independent_analysis, self.saved)
        self.assertEqual(main.canonical_bytes(self.rebuilt), self.raw)
        self.assertEqual(independent.canonical_bytes(self.independent_analysis),
                         self.raw)
        self.assertNotEqual(main.balanced_words.__code__.co_code,
                            independent.balanced_words.__code__.co_code)
        self.assertNotEqual(main.signed_zero_return_decomposition.__code__.co_code,
                            independent.signed_zero_return_decomposition.__code__.co_code)

    def test_03_exhaustive_decompositions_and_three_counting_methods(self) -> None:
        expected_distributions = [
            [1], [0, 2], [0, 2, 4], [0, 4, 8, 8],
            [0, 10, 20, 24, 16],
        ]
        for n in range(9):
            words = main.balanced_words(n)
            self.assertEqual(words, independent.balanced_words(n))
            recursive = main.block_count_polynomial(n)
            independent_recursive = independent.block_count_polynomial(n)
            self.assertEqual(recursive, independent_recursive)
            if n < len(expected_distributions):
                self.assertEqual(list(recursive), expected_distributions[n])
            for word in words:
                blocks = main.signed_zero_return_decomposition(word)
                self.assertEqual(blocks,
                                 independent.signed_zero_return_decomposition(word))
                self.assertEqual(main.recompose(blocks), word)
                self.assertEqual(independent.recompose(blocks), word)
            for r in range(n + 1):
                coefficient = main.composition_coefficient(n, r)
                self.assertEqual(coefficient, recursive[r])
                self.assertEqual(coefficient,
                                 independent.composition_coefficient(n, r))
            self.assertEqual(sum(recursive), __import__("math").comb(2 * n, n))
        summary = self.saved["summary"]
        self.assertEqual(summary["balanced_words_checked"], 17577)
        self.assertEqual(summary["decomposition_roundtrips"], 17577)
        self.assertEqual(summary["signed_primitive_blocks_checked"], 69804)
        self.assertEqual(summary["positive_blocks_checked"], 34902)
        self.assertEqual(summary["negative_blocks_checked"], 34902)
        self.assertEqual(summary["block_count_polynomials_checked"], 9)
        self.assertEqual(summary["block_count_coefficients_checked"], 45)

    def test_04_signed_normal_forms_and_mixed_example(self) -> None:
        example = self.saved["examples"]
        self.assertEqual(example["mixed_sign_word"], "101001")
        self.assertEqual(example["signed_form_sequence"], ["+10", "+10", "-01"])
        blocks = main.signed_zero_return_decomposition("101001")
        self.assertEqual(blocks, (("+", ""), ("+", ""), ("-", "")))
        self.assertEqual(main.recompose(blocks), "101001")
        for sign, dyck, word in (("+", "", "10"), ("-", "", "01"),
                                 ("+", "10", "1100"),
                                 ("-", "10", "0011")):
            self.assertEqual(main.make_block(sign, dyck), word)
            self.assertEqual(main.decode_primitive_block(word), (sign, dyck))
            self.assertEqual(independent.decode_primitive_block(word), (sign, dyck))
        self.assertEqual(main.signed_zero_return_decomposition(""), ())

    def test_05_generating_function_and_coefficient_boundaries(self) -> None:
        definitions = self.saved["definitions"]
        self.assertEqual(definitions["block_count_generating_function"],
                         "B(x,z)=1/(1-2*z*x*C(x))")
        self.assertEqual(definitions["at_z_1"], "B(x,1)=1/sqrt(1-4*x)")
        for n in range(1, 13):
            polynomial = main.block_count_polynomial(n)
            self.assertEqual(polynomial[0], 0)
            self.assertEqual(polynomial[1], 2 * main.catalan(n - 1))
            self.assertEqual(polynomial[n], 2 ** n)
            for r in (0, n + 1):
                self.assertEqual(main.composition_coefficient(n, r), 0)
                self.assertEqual(independent.composition_coefficient(n, r), 0)
            with self.assertRaises(main.VerificationError):
                main.composition_coefficient(n, -1)
            with self.assertRaises(independent.VerificationError):
                independent.composition_coefficient(n, -1)
        self.assertEqual(main.composition_coefficient(0, 0), 1)

    def test_06_main_band_concatenation_and_block_sequences(self) -> None:
        band = self.saved["main_band"]
        self.assertEqual(band["formula_range"], [1, 50])
        self.assertEqual(band["orders_checked"], 50)
        for n in (1, 2, 3, 17, 50):
            zero, full = main.main_band_words(n)
            self.assertEqual((zero, full), independent.main_band_words(n))
            previous = "" if n == 1 else main.main_band_words(n - 1)[0]
            self.assertEqual(full, previous + "10")
            expected_zero = (("-", "1" * (n - 1) + "0" * (n - 1)),)
            self.assertEqual(main.signed_zero_return_decomposition(zero),
                             expected_zero)
            self.assertEqual(main.verify_main_band_order(n),
                             independent.verify_main_band_order(n))
            self.assertEqual(band["rows"][n - 1],
                             main.verify_main_band_order(n))

    def test_07_isolated_additive_obstruction_and_exact_scope(self) -> None:
        audit = self.saved["isolated_endpoint_obstruction"]
        self.assertEqual(audit, main.isolated_endpoint_obstruction())
        self.assertEqual(audit, independent.isolated_endpoint_obstruction())
        self.assertFalse(audit["saved_target_file_read"])
        self.assertFalse(audit["candidate_constructed"])
        self.assertEqual(audit["audit_phase"],
                         "post-construction isolated necessary-endpoint audit")
        conflict = audit["minimal_conflict"]
        self.assertEqual((conflict["zero_1"], conflict["full_1"],
                          conflict["full_2"]), ("01", "10", "0110"))
        self.assertEqual(conflict["phi_10_values_required_by_orders_1_and_2"],
                         [0, -1])
        self.assertEqual(conflict["additivity_forces_at_order_2"],
                         "S(0110)=S(01)+S(10)=1")
        self.assertEqual(conflict["required_at_order_2"], 0)
        for n in (1, 2, 3, 17, 50):
            row = audit["rows"][n - 1]
            self.assertEqual(row["required_zero_value"], n * n)
            self.assertEqual(row["required_full_value"], 0)
            self.assertEqual(row["implied_phi_10_from_full_endpoint"],
                             0 if n == 1 else -(n - 1) ** 2)
        self.assertEqual(len(audit["does_not_exclude"]), 4)
        self.assertTrue(any("interblock coupling" in text
                            for text in audit["does_not_exclude"]))
        self.assertTrue(any("directly on Type B paths" in text
                            for text in audit["does_not_exclude"]))

    def test_08_frozen_verification_and_tamper_rejection(self) -> None:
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
                tampered["metadata"]["round"] = 163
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
                                            "byte mismatch|noncanonical"):
                    independent.verify_witness(noncanonical)
        finally:
            independent.EXPECTED_HASH = old_hash

    def test_09_no_overwrite_and_input_rejection(self) -> None:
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
                main.block_count_polynomial(bad_order)
            with self.assertRaises(independent.VerificationError):
                independent.block_count_polynomial(bad_order)
        with self.assertRaises(main.VerificationError):
            main.main_band_words(0)
        with self.assertRaises(main.VerificationError):
            main.make_block("?", "")

    def test_10_ordinary_and_optimized_command_line_replays(self) -> None:
        ordinary = self.run_script(INDEPENDENT_PATH)
        self.assertEqual(ordinary.returncode, 0, ordinary.stderr)
        optimized = self.run_script(INDEPENDENT_PATH, optimized=True)
        self.assertEqual(optimized.returncode, 0, optimized.stderr)
        self.assertEqual(ordinary.stdout, optimized.stdout)
        report = json.loads(ordinary.stdout)
        self.assertEqual(report["status"], "ok")
        self.assertTrue(report["independent"])
        self.assertEqual(report["round"], 162)
        self.assertEqual(report["bytes"], EXPECTED_SIZE)
        self.assertEqual(report["sha256"], EXPECTED_HASH)
        main_verify = self.run_script(
            ROOT / "src/typeb/transport/astb_zero_return_block_obstruction.py",
            "--verify")
        self.assertEqual(main_verify.returncode, 0, main_verify.stderr)
        self.assertEqual(json.loads(main_verify.stdout)["sha256"], EXPECTED_HASH)
        main_optimized = self.run_script(
            ROOT / "src/typeb/transport/astb_zero_return_block_obstruction.py",
            "--verify", optimized=True)
        self.assertNotEqual(main_optimized.returncode, 0)
        self.assertIn("optimized mode is refused",
                      main_optimized.stdout + main_optimized.stderr)

    def test_11_ast_target_isolation_and_no_independent_writes(self) -> None:
        for path in (ROOT / "src/typeb/transport/astb_zero_return_block_obstruction.py",
                     INDEPENDENT_PATH, Path(__file__)):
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
        for path in (ROOT / "src/typeb/transport/astb_zero_return_block_obstruction.py",
                     INDEPENDENT_PATH):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("polynomials.json", text)
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("saved_residuals(", text)
        verifier = INDEPENDENT_PATH.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", verifier)
        self.assertNotIn("import typeb", verifier)
        self.assertNotIn("write_bytes(", verifier)
        self.assertNotIn("write_text(", verifier)

    def test_12_navigation_registry_and_evidence_boundaries(self) -> None:
        relative_paths = [
            "文档/定理/零返回带号本原块与可加障碍.md",
            "思维过程/第162轮-2026-12-06.md",
            "测试/只读零返回块障碍验证.py",
        ]
        for relative in relative_paths:
            self.assertTrue((ROOT / relative).is_file(), relative)
        theorem = (ROOT / relative_paths[0]).read_text(encoding="utf-8")
        for text in ("定理168.1", "定理168.2", "定理168.3", "定理168.4",
                     "arXiv:2010.11157", "没有解决任意阶保存目标"):
            self.assertIn(text, theorem)
        for relative in ("README.md", "成果.md", "文档/定理/README.md",
                         "文档/路线图.md", "文档/文献.md", "文档/复现.md",
                         "测试/README.md", "主张登记.yaml"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("零返回带号本原块与可加障碍", text, relative)
        registry = (ROOT / "主张登记.yaml").read_text(encoding="utf-8")
        self.assertIn("id: T218", registry)
        self.assertIn("id: T219", registry)
        self.assertIn("through_round: 165", registry)
        route = (ROOT / "文档/路线图.md").read_text(encoding="utf-8")
        for round_number in (159, 160, 161, 162):
            self.assertIn(f"当前全局路线裁决（第{round_number}轮）", route)
        self.assertEqual(route.count("当前全局路线裁决（第162轮）"), 1)
        boundary = self.saved["evidence_boundary"]
        self.assertFalse(boundary["natural_area_partner_constructed"])
        self.assertFalse(boundary["actual_individual_second_exponent_identified"])
        self.assertFalse(boundary["arbitrary_order_saved_target_proved"])
        self.assertFalse(boundary["complete_target_decomposition_constructed"])
        self.assertFalse(boundary["original_problem_solved"])

    def test_13_adjacent_formal_witnesses_remain_unchanged(self) -> None:
        expected = {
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
