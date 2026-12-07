#!/usr/bin/env python3
"""第165轮聚焦验收；只复验本轮及明确列出的旧边界，不执行全仓测试。"""
from __future__ import annotations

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
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import astb_zero_return_three_pattern as three

WITNESS = ROOT / "见证/运输/astb-zero-return-three-pattern.json"
INDEPENDENT = ROOT / "测试/只读零返回三字母耦合验证.py"
EXPECTED_HASH = "fe747f18c8aff6c4ed5490162c6d7b4912a8aabcdb405635b68f0ea498b73b14"
OLD_HASHES = {
    "见证/运输/astb-zero-return-block-obstruction.json":
        "e4394a4ed123c91bcf32411c83c6db0b3b8906c771a448857cff79495a288ed7",
    "见证/运输/astb-zero-return-major-boundary.json":
        "70867b673df85e4724eccccc9f8f9f0f8b99781635cfb0409df5442b6120c39f",
    "见证/运输/astb-zero-return-inversion-pairing.json":
        "7101bac21896002a816eeb9798596e6fa9d9e01cd2dfec3745d5e9cb3efc2b84",
}


def run_python(*args: object, optimized: bool = False) -> subprocess.CompletedProcess[str]:
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(str(arg) for arg in args)
    return subprocess.run(command, cwd=ROOT, env=environment, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=240)


def coefficients_for_free(a000: int, a010: int, a100: int,
                          a101: int, a110: int, a111: int) -> dict[str, int]:
    result = {pattern: 0 for pattern in three.PATTERNS}
    result.update({"000": a000, "010": a010, "100": a100,
                   "101": a101, "110": a110, "111": a111})
    result["001"] = 2 * a010 + a110 - a000 - a111
    result["011"] = -1 - 2 * a010 - a110
    return result


class Round165Tests(unittest.TestCase):
    maxDiff = None

    def test_01_definitions_and_examples(self) -> None:
        self.assertEqual(three.PATTERNS,
                         ("000", "001", "010", "011", "100", "101", "110", "111"))
        direct = three.pattern_counts("00011110")
        self.assertEqual(three.as_row(direct), [4, 12, 12, 18, 0, 0, 6, 4])
        self.assertEqual(sum(direct.values()), 56)
        self.assertEqual(three.pair_counts("1100"),
                         {"00": 1, "01": 0, "10": 4, "11": 1})
        self.assertEqual(three.third_band_word(2), "1100")
        self.assertEqual(three.third_band_word(4), "00111100")

    def test_02_all_orders_zero_through_eight(self) -> None:
        rows = [three.verify_order(n) for n in range(9)]
        self.assertEqual(sum(row["balanced_words"] for row in rows), 17577)
        self.assertEqual(sum(row["eight_pattern_values_checked"] for row in rows), 140616)
        self.assertEqual(sum(row["primitive_blocks_checked"] for row in rows), 69804)
        self.assertEqual(sum(row["two_block_pairs_checked"] for row in rows), 128676)
        self.assertEqual(sum(row["three_block_triples_checked"] for row in rows), 144288)
        self.assertEqual(sum(row["cross_pattern_occurrences_checked"] for row in rows), 6715824)

    def test_03_main_band_closed_formulas(self) -> None:
        rows = [three.verify_main_band_order(n) for n in range(2, 51)]
        self.assertEqual(len(rows), 49)
        for n, row in zip(range(2, 51), rows):
            zero, full = three.main_band_words(n)
            third = three.third_band_word(n)
            self.assertEqual(three.as_row(three.pattern_counts(zero)), row["zero_counts"])
            self.assertEqual(three.as_row(three.pattern_counts(full)), row["full_counts"])
            self.assertEqual(three.as_row(three.pattern_counts(third)), row["third_counts"])
            self.assertEqual(row["minus_c011_full_residual"], 0)
            m = n - 2
            self.assertEqual(row["minus_c011_third_residual"], -m * (m + 1))

    def test_04_interior_sensitivity_is_minimal(self) -> None:
        certificate = three.interior_sensitivity_certificate()
        self.assertEqual(certificate["minimal_order"], 4)
        self.assertEqual((certificate["left_c011"], certificate["right_c011"]), (9, 8))
        for n in range(4):
            groups = {}
            for word in three.balanced_words(n):
                row = three.pattern_decomposition(word)
                key = (row["block_signs"], tuple(row["half_lengths"]))
                groups.setdefault(key, set()).add(row["cross_counts"][3])
            self.assertTrue(all(len(values) == 1 for values in groups.values()), n)

    def test_05_two_main_band_survivors_and_third_failure(self) -> None:
        survivor = {pattern: 0 for pattern in three.PATTERNS}
        survivor["011"] = -1
        for n in range(2, 51):
            full = three.main_band_words(n)[1]
            third = three.third_band_word(n)
            self.assertEqual((n - 1) ** 2 + three.cross_statistic(full, survivor), 0)
            m = n - 2
            self.assertEqual(m * m + three.cross_statistic(third, survivor), -m * (m + 1))
        audit = three.isolated_three_endpoint_obstruction()
        self.assertEqual(audit["two_main_band_parametrization"]["real_coefficient_dimension"], 6)
        self.assertEqual(audit["unique_one_pattern_survivor_of_two_main_band_endpoints"], "-C_011")
        self.assertEqual(audit["unique_one_pattern_survivor_third_failure"]["first_failure_order"], 3)

    def test_06_parametrization_and_forced_third_residual(self) -> None:
        samples = [
            (0, 0, 0, 0, 0, 0),
            (0, 0, 2, 0, 0, 0),
            (2, -1, 0, 3, 1, -2),
            (-3, 2, -4, 5, 1, 2),
        ]
        for sample in samples:
            coefficients = coefficients_for_free(*sample)
            K = coefficients["000"] + coefficients["111"] + coefficients["100"] + coefficients["110"]
            for n in range(2, 21):
                full = three.main_band_words(n)[1]
                third = three.third_band_word(n)
                self.assertEqual((n - 1) ** 2 + three.cross_statistic(full, coefficients), 0)
                m = n - 2
                self.assertEqual(m * m + three.cross_statistic(third, coefficients),
                                 -m * m + (K - 1) * m)

    def test_07_minimal_forced_failure_and_late_branch(self) -> None:
        late = {pattern: 0 for pattern in three.PATTERNS}
        late.update({"100": 2, "011": -1})
        for n in range(1, 5):
            zero, full = three.main_band_words(n)
            self.assertEqual(three.cross_statistic(zero, late), 0)
            self.assertEqual((n - 1) ** 2 + three.cross_statistic(full, late), 0)
        for n, expected in ((2, 1), (3, 1), (4, -1)):
            m = n - 2
            value = m * m + 1 + three.cross_statistic(three.third_band_word(n), late)
            self.assertEqual(value, expected)
        audit = three.isolated_three_endpoint_obstruction()
        self.assertEqual(audit["minimal_forced_failure"]["order"], 4)
        self.assertEqual(audit["minimal_forced_failure"]["residual"], -2)
        self.assertTrue(audit["minimal_forced_failure"]["real_relaxation_also_fails"])

    def test_08_witness_hash_canonical_form_and_old_hashes(self) -> None:
        raw = WITNESS.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(len(raw), 42546)
        saved = json.loads(raw)
        self.assertEqual(raw, three.canonical_bytes(saved))
        self.assertEqual(saved["summary"]["partner_candidates_constructed"], 0)
        self.assertEqual(saved["summary"]["three_endpoint_survivor_coefficient_space"],
                         "empty_even_over_reals")
        self.assertFalse(saved["metadata"]["target_file_read"])
        self.assertFalse(saved["metadata"]["solver_used"])
        for relative, expected in OLD_HASHES.items():
            self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), expected)

    def test_09_registration_theorem_and_navigation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 185)
        self.assertFalse(registry["snapshot"]["original_problem_solved"])
        self.assertFalse(registry["snapshot"]["natural_target_independent_partner_found"])
        claims = {claim["id"]: claim for claim in registry["claims"]}
        self.assertIn("T224", claims)
        self.assertIn("T225", claims)
        self.assertFalse(claims["T224"]["reads_target_coefficients"])
        self.assertFalse(claims["T225"]["reads_target_coefficients"])
        theorem = (ROOT / "文档/定理/零返回三字母内部耦合与三端点障碍.md").read_text(encoding="utf-8")
        for marker in ("定理171.1", "定理171.2", "定理171.3", "定理171.4",
                       "2C_{100}-C_{011}", "实系数放宽也无解"):
            self.assertIn(marker, theorem)
        log = (ROOT / "思维过程/第165轮-2026-12-06.md").read_text(encoding="utf-8")
        self.assertIn("第165轮研究日志", log)
        for relative in ("README.md", "成果.md", "文档/路线图.md", "文档/定理/README.md",
                         "文档/复现.md", "测试/README.md"):
            self.assertIn("165", (ROOT / relative).read_text(encoding="utf-8"), relative)

    def test_10_main_formal_verification(self) -> None:
        result = run_python("src/typeb/transport/astb_zero_return_three_pattern.py", "--verify")
        self.assertEqual(result.returncode, 0, result.stderr)
        payload = json.loads(result.stdout)
        self.assertEqual(payload["status"], "ok")
        self.assertEqual(payload["sha256"], EXPECTED_HASH)

    def test_11_independent_ordinary_rebuild(self) -> None:
        result = run_python(INDEPENDENT)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["sha256"], EXPECTED_HASH)

    def test_12_independent_optimized_rebuild(self) -> None:
        result = run_python(INDEPENDENT, optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["sha256"], EXPECTED_HASH)

    def test_13_overwrite_refusal_and_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "new.json"
            three.write_new({"round": 165}, output)
            original = output.read_bytes()
            with self.assertRaises(three.VerificationError):
                three.write_new({"round": 166}, output)
            self.assertEqual(output.read_bytes(), original)
            tampered = Path(directory) / "tampered.json"
            saved = json.loads(WITNESS.read_bytes())
            saved["summary"]["balanced_words_checked"] += 1
            tampered.write_bytes(three.canonical_bytes(saved))
            with self.assertRaises(three.VerificationError):
                three.verify_witness(tampered)

    def test_14_optimized_main_refusal_and_source_isolation(self) -> None:
        result = run_python("-m", "typeb.transport.astb_zero_return_three_pattern",
                            "--verify", optimized=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn("optimized mode is refused", result.stderr)
        source = (ROOT / "src/typeb/transport/astb_zero_return_three_pattern.py").read_text(
            encoding="utf-8")
        independent = INDEPENDENT.read_text(encoding="utf-8")
        for text in (source, independent):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("scipy", text)
            self.assertNotIn("sympy", text)
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertNotIn("write_text(", independent)
        self.assertNotIn("write_bytes(", independent)


if __name__ == "__main__":
    unittest.main(verbosity=2)
