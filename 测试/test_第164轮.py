#!/usr/bin/env python3
"""第164轮聚焦验收；只复验本轮及明确列出的旧边界，不执行全仓测试。"""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import astb_zero_return_inversion_pairing as pairing

WITNESS = ROOT / "见证/运输/astb-zero-return-inversion-pairing.json"
INDEPENDENT = ROOT / "测试/只读零返回逆序成对验证.py"
EXPECTED_HASH = "7101bac21896002a816eeb9798596e6fa9d9e01cd2dfec3745d5e9cb3efc2b84"
OLD_HASHES = {
    "见证/运输/astb-zero-return-block-obstruction.json":
        "e4394a4ed123c91bcf32411c83c6db0b3b8906c771a448857cff79495a288ed7",
    "见证/运输/astb-zero-return-major-boundary.json":
        "70867b673df85e4724eccccc9f8f9f0f8b99781635cfb0409df5442b6120c39f",
}


def run_python(*args: object, optimized: bool = False) -> subprocess.CompletedProcess[str]:
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(str(arg) for arg in args)
    return subprocess.run(command, cwd=ROOT, env=environment, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)


class Round164Tests(unittest.TestCase):
    maxDiff = None

    def test_01_definitions_examples_and_primitive_blocks(self) -> None:
        expected = {
            "101001": (("10", "10", "01"), (5, 4), 3),
            "0101": (("01", "01"), (1, 3), 1),
            "0110": (("01", "10"), (2, 2), 1),
            "00011110": (("000111", "10"), (4, 12), 3),
        }
        for word, (blocks, values, cross) in expected.items():
            self.assertEqual(pairing.zero_return_blocks(word), blocks)
            self.assertEqual(pairing.inversion_pair(word), values)
            row = pairing.inversion_decomposition(word)
            self.assertEqual(row["cross_length_product_X"], cross)
            n = len(word) // 2
            self.assertEqual(sum(row["half_lengths"]), n)
            self.assertEqual(2 * cross, n * n - row["squared_half_lengths_Q"])
            self.assertEqual(row["I"] + row["J"], n * n)
            self.assertEqual(row["I"] - row["J"],
                             row["internal_I_minus_internal_J"])

    def test_02_zero_to_eight_order_decomposition_replay(self) -> None:
        rows = [pairing.verify_order(n) for n in range(9)]
        self.assertEqual([row["balanced_words"] for row in rows],
                         [math.comb(2 * n, n) for n in range(9)])
        self.assertEqual(sum(row["balanced_words"] for row in rows), 17577)
        self.assertEqual(sum(row["primitive_blocks_checked"] for row in rows), 69804)
        self.assertEqual(sum(row["cross_block_pairs_checked"] for row in rows), 128676)
        self.assertEqual(sum(row["ordered_cross_letter_pairs_checked"] for row in rows),
                         1198128)
        self.assertEqual(sum(row["rotation_law_checks"] for row in rows), 17577)
        self.assertEqual(sum(row["bilinear_membership_words_checked"] for row in rows),
                         17577)
        self.assertTrue(all(row["central_gaussian_polynomial_checked"] for row in rows))

    def test_03_rotation_law_and_main_band_sawtooth(self) -> None:
        empty = pairing.verify_rotation_law("")
        self.assertTrue(empty["empty"])
        rows = [pairing.verify_main_band_order(n) for n in range(1, 51)]
        self.assertEqual(sum(row["orbit_terms_checked"] for row in rows), 2600)
        for n, row in enumerate(rows, 1):
            self.assertEqual(row["zero_I_J"], [0, n * n])
            self.assertEqual(row["full_I_J"], [n, n * (n - 1)])
            self.assertEqual(row["full_rotation_index"], 2 * n - 1)
            self.assertTrue(row["full_equals_previous_zero_then_positive_10"])

    def test_04_main_band_direct_formula_without_reusing_verifier(self) -> None:
        for n in range(1, 31):
            word = "0" * n + "1" * n
            for r in range(2 * n + 1):
                # Direct definition, not the module's inversion_pair implementation.
                inversions = sum(word[i] == "1" and word[j] == "0"
                                 for i in range(2 * n) for j in range(i + 1, 2 * n))
                coinversions = sum(word[i] == "0" and word[j] == "1"
                                   for i in range(2 * n) for j in range(i + 1, 2 * n))
                self.assertEqual((inversions, coinversions),
                                 (n * min(r, 2 * n - r),
                                  n * n - n * min(r, 2 * n - r)))
                if r < 2 * n:
                    word = word[-1:] + word[:-1]
            self.assertEqual(word, "0" * n + "1" * n)

    def test_05_gaussian_binomial_by_direct_enumeration(self) -> None:
        for n in range(9):
            # Compare q-Pascal with definition-level position-pair enumeration;
            # no Gaussian factorial formula is assumed in this test.
            counts = [0] * (n * n + 1)
            for word in pairing.balanced_words(n):
                value = sum(word[i] == "1" and word[j] == "0"
                            for i in range(2 * n) for j in range(i + 1, 2 * n))
                counts[value] += 1
            self.assertEqual(pairing.gaussian_binomial(2 * n, n), counts)
            self.assertEqual(sum(counts), math.comb(2 * n, n))
            self.assertEqual(pairing.gaussian_binomial(2 * n, n),
                             list(reversed(pairing.gaussian_binomial(2 * n, n))))

    def test_06_general_bilinear_evaluator_and_rejections(self) -> None:
        coefficients = {key: (0, 0, 0, 0) for key in pairing.PAIR_KEYS}
        coefficients[("-", "+")] = (2, 3, 5, 7)
        self.assertEqual(pairing.bilinear_statistic(
            "0110", pairing.local_inversion, coefficients), 18)
        for word, local in (("0101", pairing.local_inversion),
                            ("0101", pairing.local_coinversion)):
            expected = pairing.inversion_pair(word)[0 if local == pairing.local_inversion else 1]
            self.assertEqual(pairing.bilinear_statistic(
                word, local, pairing.product_coefficients()), expected)
        with self.assertRaises(pairing.VerificationError):
            pairing.validate_coefficients({})
        with self.assertRaises(pairing.VerificationError):
            pairing.bilinear_statistic("01", lambda block: True, coefficients)
        with self.assertRaises(pairing.VerificationError):
            pairing.balanced_words(True)
        with self.assertRaises(pairing.VerificationError):
            pairing.inversion_pair("00")

    def test_07_isolated_endpoint_obstruction_over_rationals(self) -> None:
        audit = pairing.isolated_bilinear_length_obstruction()
        self.assertFalse(audit["candidate_constructed"])
        self.assertFalse(audit["saved_target_file_read"])
        self.assertEqual(len(audit["rows"]), 50)
        # Solve only the two displayed linear equations over exact rationals.
        # U+V=-1 and U+2V=-4 imply V=-3 and U=2.
        V = Fraction(-4) - Fraction(-1)
        U = Fraction(-1) - V
        self.assertEqual((U, V), (Fraction(2), Fraction(-3)))
        residuals = [m * m + U + V * m for m in range(1, 8)]
        self.assertEqual(residuals, [0, 0, 2, 6, 12, 20, 30])
        self.assertEqual(residuals[2] - 2 * residuals[1] + residuals[0], 2)
        conflict = audit["minimal_conflict"]
        self.assertEqual(conflict["minimal_explicit_failure_order"], 4)
        self.assertEqual(conflict["full_4"], "00011110")
        self.assertTrue(conflict["real_relaxation_also_fails"])
        self.assertEqual(len(audit["does_not_exclude"]), 4)

    def test_08_frozen_witness_counts_and_old_hashes(self) -> None:
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), 47286)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        saved = json.loads(raw)
        self.assertEqual(raw, pairing.canonical_bytes(saved))
        self.assertEqual(saved["metadata"]["round"], 164)
        self.assertEqual(saved["metadata"]["section"], 170)
        self.assertFalse(saved["metadata"]["target_file_read"])
        self.assertFalse(saved["metadata"]["solver_used"])
        self.assertEqual(saved["summary"]["balanced_words_checked"], 17577)
        self.assertEqual(saved["summary"]["main_band_orbit_terms_checked"], 2600)
        self.assertFalse(saved["evidence_boundary"]["original_problem_solved"])
        for relative, digest in OLD_HASHES.items():
            self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(),
                             digest)

    def test_09_registry_and_navigation_boundaries(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 185)
        self.assertFalse(registry["snapshot"]["original_problem_solved"])
        self.assertFalse(registry["snapshot"]["natural_target_independent_partner_found"])
        claims = {claim["id"]: claim for claim in registry["claims"]}
        self.assertEqual(len(claims), 297)
        self.assertEqual(claims["T222"]["depends_on"], ["T218", "T207"])
        self.assertEqual(claims["T223"]["depends_on"], ["T222", "T219", "T221", "T207"])
        for identifier in ("T222", "T223"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/零返回逆序成对结构与双线性长度障碍.md").read_text(
            encoding="utf-8")
        self.assertIn("定理170.3", theorem)
        self.assertIn("不覆盖", theorem)
        for relative in ("README.md", "成果.md", "文档/路线图.md", "文档/定理/README.md"):
            self.assertIn("零返回逆序成对结构与双线性长度障碍",
                          (ROOT / relative).read_text(encoding="utf-8"))

    def test_10_project_witness_verify(self) -> None:
        result = run_python("-m", "typeb.transport.astb_zero_return_inversion_pairing",
                            "--verify")
        self.assertEqual(result.returncode, 0, result.stderr)
        payload = json.loads(result.stdout)
        self.assertEqual(payload["status"], "ok")
        self.assertEqual(payload["sha256"], EXPECTED_HASH)
        self.assertEqual(payload["bytes"], 47286)

    def test_11_independent_full_rebuild(self) -> None:
        result = run_python(INDEPENDENT)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(EXPECTED_HASH, result.stdout)
        self.assertIn("byte", result.stdout.lower())

    def test_12_independent_optimized_full_rebuild(self) -> None:
        result = run_python(INDEPENDENT, optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(EXPECTED_HASH, result.stdout)

    def test_13_overwrite_refusal_and_substantive_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "new.json"
            pairing.write_new({"round": 164}, output)
            original = output.read_bytes()
            with self.assertRaises(pairing.VerificationError):
                pairing.write_new({"round": 165}, output)
            self.assertEqual(output.read_bytes(), original)
            tampered = Path(directory) / "tampered.json"
            saved = json.loads(WITNESS.read_bytes())
            saved["summary"]["balanced_words_checked"] += 1
            tampered.write_bytes(pairing.canonical_bytes(saved))
            with self.assertRaises(pairing.VerificationError):
                pairing.verify_witness(tampered)

    def test_14_optimized_main_refusal_and_source_isolation(self) -> None:
        result = run_python("-m", "typeb.transport.astb_zero_return_inversion_pairing",
                            "--verify", optimized=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn("optimized mode is refused", result.stderr)
        source = (ROOT / "src/typeb/transport/astb_zero_return_inversion_pairing.py").read_text(
            encoding="utf-8")
        independent = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("data/polynomials", source)
        self.assertNotIn("data/polynomials", independent)
        self.assertNotIn("import typeb", independent)
        self.assertNotIn("from typeb", independent)
        self.assertIn("refuse to overwrite", source)


if __name__ == "__main__":
    unittest.main(verbosity=2)
