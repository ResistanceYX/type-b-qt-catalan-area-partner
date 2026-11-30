#!/usr/bin/env python3
"""第 33 轮：二行表提升、面积运输、末步三分類与轨道闭包反例。"""

from __future__ import annotations

import copy
import hashlib
import json
import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.transport import promotion_transport as promotion
from typeb.core import research


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读提升运输验证.py"
COMMITTED_HASH = "bcfeb203f6e4077f52c38c4f4ad759be14a198b701984cabbfeafbcadc409306"


class RoundThirtyThreeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = promotion.build_analysis(3)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_word_formula_first_return_and_inversion_transport(self):
        checked = 0
        for n in range(1, 7):
            words = set(research.enumerate_paths(n))
            words.update(word[:-1] for word in list(words) if word.endswith("E"))
            for word in words:
                record = promotion.promotion_record(word)
                k = record["first_return_k"]
                p, q = record["shape"]
                self.assertEqual(record["jdt_down_column"], k)
                self.assertEqual(record["image"], promotion.formula_promotion(word))
                if k is None:
                    height = 0
                    for step in word:
                        height += 1 if step == "N" else -1
                        self.assertGreater(height, 0)
                    self.assertEqual(record["inversion_delta"], -q)
                else:
                    self.assertEqual(word[:2 * k].count("N"), k)
                    self.assertEqual(word[:2 * k].count("E"), k)
                    self.assertEqual(record["inversion_delta"], p + 1 - 2 * k)
                if len(word) % 2 == 0:
                    self.assertEqual(record["area_delta"], record["inversion_delta"])
                checked += 1
        self.assertEqual(checked, 1911)

    def test_terminal_trichotomy_area_and_comajor_deltas(self):
        checked = 0
        for n in range(1, 8):
            prefixes = sorted({w[:-1] for w in research.enumerate_paths(n) if w.endswith("E")})
            counts = {kind: 0 for kind in promotion.expected_kind_counts(n)}
            for prefix in prefixes:
                record = promotion.terminal_promotion_record(prefix)
                kind = record["kind"]
                counts[kind] += 1
                e_image, n_image = record["E_image"], record["N_image"]
                self.assertEqual(record["N_area"], record["E_area"] + 1)
                if kind == "positive_rectangular_exception":
                    self.assertEqual(record["image_area_gap"], 1)
                    self.assertEqual(record["image_comajor_delta"], -1)
                    self.assertEqual(n_image, e_image[:-1] + "N")
                    self.assertEqual(record["changed_position"], 2 * n)
                else:
                    self.assertEqual(record["image_area_gap"], 2)
                    self.assertEqual(record["changed_position"], 2 * n - 1)
                    self.assertNotIn(n_image, research.local_covers(e_image))
                    stem = e_image[:-2]
                    expected = int(e_image.endswith("E")) - 2 * int(stem.endswith("N"))
                    self.assertEqual(record["image_comajor_delta"], expected)
                checked += 1
            self.assertEqual(counts, promotion.expected_kind_counts(n))
        self.assertEqual(checked, 2353)

    def test_exact_category_counts_and_pascal_identities(self):
        for n in range(1, 80):
            counts = promotion.expected_kind_counts(n)
            catalan = math.comb(2 * n - 2, n - 1) // n
            nonrectangular = math.comb(2 * n - 2, n - 1) - catalan
            returning = math.comb(2 * n - 2, n)
            self.assertEqual(counts["positive_rectangular_exception"], catalan)
            self.assertEqual(counts["positive_nonrectangular"], nonrectangular)
            self.assertEqual(counts["first_return"], returning)
            self.assertEqual(sum(counts.values()), math.comb(2 * n - 1, n))
            self.assertEqual(math.comb(2 * n - 1, n),
                             math.comb(2 * n - 2, n - 1) + math.comb(2 * n - 2, n))
            if n >= 2:
                self.assertEqual(nonrectangular, math.comb(2 * n - 2, n - 2))
                self.assertEqual(returning, nonrectangular)

    def test_representative_examples_and_false_linear_invariant(self):
        examples = self.small["representative_examples"]
        fixed = examples["fixed_shape_promotion"]
        self.assertEqual([(r["word"], r["image"], r["inversion_delta"]) for r in fixed],
                         [("NNNE", "NNEN", -1), ("NENE", "NNEE", 1),
                          ("NNEE", "NENE", -1)])
        terminal = examples["terminal_trichotomy"]
        self.assertEqual([r["kind"] for r in terminal],
                         ["positive_rectangular_exception", "first_return",
                          "positive_nonrectangular"])
        self.assertEqual([r["image_area_gap"] for r in terminal], [1, 2, 2])
        false_invariant = examples["inversion_plus_comajor_not_promotion_invariant"]
        self.assertEqual((false_invariant["before"], false_invariant["after"]), (6, 7))

    def test_order_two_orbit_closure_counterexample(self):
        obstruction = self.small["order_two_orbit_closure_counterexample"]
        self.assertFalse(obstruction["candidate_constructions_read_target_coefficients"])
        self.assertTrue(obstruction["fixed_order_two_reference_read_only_for_required_lengths"])
        self.assertEqual(obstruction["required_order_two_string_lengths"], [1, 5])
        expected_ranges = {
            "min_upper": [1, 2], "min_lower": [0, 1],
            "max_upper": [3, 4], "max_lower": [0, 3],
        }
        expected_components = [["NENE", "NENN", "NNEE", "NNEN"], ["NNNE", "NNNN"]]
        for key, record in obstruction["candidates"].items():
            self.assertEqual(record["energy_range"], expected_ranges[key])
            self.assertEqual(record["flat_components"], expected_components)
            self.assertEqual(record["flat_component_area_multisets"], [[0, 1, 1, 2], [3, 4]])
            self.assertEqual(record["longest_flat_component"], 4)
            self.assertFalse(record["contains_required_length_five_component"])

    def test_small_witness_independent_verification_and_tampering(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "small.json"
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            for optimized in (False, True):
                command = [sys.executable] + (["-O"] if optimized else []) + [
                    str(READ_ONLY), str(path), "--sha256", digest]
                result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            alterations = []
            changed = copy.deepcopy(self.small)
            changed["metadata"]["construction_reads_target_coefficients"] = True
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["promotion_regression"][0]["kind_counts"]["first_return"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["promotion_regression"][1]["image_area_gap_terms"] = [[1, 3]]
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["promotion_regression"][2]["terminal_rows_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["order_two_orbit_closure_counterexample"]["candidates"][
                "min_upper"]["longest_flat_component"] = 5
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["fixed_shape_promotion"][0]["inversion_delta"] = 0
            alterations.append(changed)
            for altered in alterations:
                path.write_text(json.dumps(altered, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path)
            result = subprocess.run([sys.executable, str(READ_ONLY), str(path),
                                     "--sha256", "0" * 64], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)

    def test_cli_safety_and_committed_hash(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/transport/promotion_transport.py", "--max-n", "3"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/transport/promotion_transport.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/transport/promotion_transport.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)
        committed = ROOT / "见证/运输/promotion-transport.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)


if __name__ == "__main__":
    unittest.main()
