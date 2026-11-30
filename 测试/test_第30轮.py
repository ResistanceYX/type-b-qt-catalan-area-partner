#!/usr/bin/env python3
"""第 30 轮：二行表面积坐标、中心闭包与精确止损反例。"""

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

from typeb.core import research
from typeb.coordinates import two_row as tr


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读二行表验证.py"
COMMITTED_HASH = "537182fb2be59df7821da4094afd2a21730d7a91ccd88300a56efb2c59711570"


class RoundThirtyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = tr.build_analysis(4, 4, 8)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_two_row_bijection_and_ballot_counts(self):
        checked = 0
        for n in range(1, 7):
            counts = {k: 0 for k in range(n + 1)}
            for word in research.enumerate_paths(n):
                _, k = tr.shape_of(word)
                rows = tr.tableau_from_word(word)
                self.assertEqual(tr.word_from_tableau(rows), word)
                self.assertEqual((len(rows[0]), len(rows[1])), (n + k, n - k))
                counts[k] += 1
                checked += 1
            for k, count in counts.items():
                q = n - k
                self.assertEqual(count, math.comb(2 * n, q) -
                                 (math.comb(2 * n, q - 1) if q else 0))
        self.assertEqual(checked, 1274)
        for invalid in (
            ([1, 4], [2, 3]),  # second column is not strict
            ([1, 2, 4], [3, 5]),  # entries are not 1,...,5
            ([1, 3], [2]),  # odd total and unequal parity are rejected
            ([2, 1], []),  # row one is not increasing
        ):
            with self.subTest(invalid=invalid), self.assertRaises(tr.VerificationError):
                tr.word_from_tableau(invalid)

    def test_area_inversion_shift_and_extreme_words(self):
        checked = 0
        for n in range(1, 8):
            for word in research.enumerate_paths(n):
                _, k = tr.shape_of(word)
                p, q = tr.validate_shape(n, k)
                I = tr.inversion_ne(word)
                d = tr.inversion_shift(n, k)
                self.assertEqual(research.area(word), I - d)
                self.assertEqual(tr.area_from_inversion(n, k, I), research.area(word))
                lower, upper = tr.extreme_words(n, k)
                self.assertEqual(research.area(lower), k * k)
                self.assertEqual(research.area(upper), tr.capacity_sum(n, k))
                self.assertEqual(tr.inversion_ne(lower), q * (q + 1) // 2)
                self.assertEqual(tr.inversion_ne(upper), p * q)
                self.assertLessEqual(k * k, research.area(word))
                self.assertLessEqual(research.area(word), tr.capacity_sum(n, k))
                checked += 1
        self.assertEqual(checked, 4706)

    def test_shift_recurrence_and_cover_shape_transport(self):
        for n in range(1, 30):
            for k in range(n):
                self.assertEqual(tr.inversion_shift(n, k + 1),
                                 tr.inversion_shift(n, k) - (n + k) - 1)
        terminal = valley = 0
        for n in range(1, 7):
            for word in research.enumerate_paths(n):
                _, k = tr.shape_of(word)
                I = tr.inversion_ne(word)
                for new in research.local_covers(word):
                    _, new_k = tr.shape_of(new)
                    self.assertEqual(research.area(new), research.area(word) + 1)
                    if new[:-1] == word[:-1] and word.endswith("E") and new.endswith("N"):
                        self.assertEqual(new_k, k + 1)
                        self.assertEqual(tr.inversion_ne(new), I - (n + k))
                        terminal += 1
                    else:
                        self.assertEqual(new_k, k)
                        valley += 1
        self.assertEqual(terminal, 637)
        self.assertEqual(valley, 2942)

    def test_fixed_shape_area_intervals_are_filled(self):
        for n in range(1, 8):
            areas = {k: set() for k in range(n + 1)}
            counts = {k: 0 for k in range(n + 1)}
            for word in research.enumerate_paths(n):
                _, k = tr.shape_of(word)
                areas[k].add(research.area(word))
                counts[k] += 1
            for k in range(n + 1):
                self.assertEqual(areas[k], set(range(k * k, tr.capacity_sum(n, k) + 1)))
            self.assertEqual(sum(counts.values()), math.comb(2 * n, n))

    def test_central_closure_and_zero_area_orbits(self):
        checked = 0
        for n in range(1, 7):
            for prefix in research.enumerate_paths(n):
                closure = tr.central_closure(prefix)
                self.assertEqual(tr.central_open(closure), prefix)
                vector = tr.area_vector_type_a(closure)
                self.assertEqual(len(vector), 2 * n)
                self.assertTrue(all(value >= 0 for value in vector))
                checked += 1
        self.assertEqual(checked, 1274)
        for row in tr.verify_zero_area_orbits(20):
            n = row["n"]
            self.assertEqual(row["zero_area_type_A_dinv"], n * (2 * n - 1))
            self.assertEqual(row["fixed_pairs_under_reversal"], n)
            self.assertEqual(row["reversal_orbits"], n * n)
        counter = tr.candidate_counterexamples()["central_reversal_dinv_counterexample"]
        self.assertEqual((counter["dinv"], counter["reversed_dinv"]), (3, 6))

    def test_evacuation_involution_and_order_two_swap(self):
        checked = 0
        for n in range(1, 7):
            for word in research.enumerate_paths(n):
                rows = tr.tableau_from_word(word)
                evacuated = tr.evacuate_two_row(rows)
                self.assertEqual(tr.evacuate_two_row(evacuated), rows)
                self.assertEqual(tuple(map(len, evacuated)), tuple(map(len, rows)))
                tr.word_from_tableau(evacuated)
                checked += 1
        self.assertEqual(checked, 1274)
        self.assertEqual(tr.evacuated_word("NNNE"), "NENN")
        self.assertEqual(tr.evacuated_word("NENN"), "NNNE")
        self.assertEqual(tr.evacuated_word("NNEN"), "NNEN")

    def test_direct_statistics_fail_at_order_two(self):
        counter = tr.candidate_counterexamples()
        for name, row in counter["direct_statistic_candidates"].items():
            with self.subTest(name=name):
                self.assertFalse(row["matches_order_two_reference"])
                self.assertTrue(row["extra_terms"] or row["missing_terms"])
        by_word = {row["word"]: row for row in counter["rows"]}
        self.assertEqual(by_word["NNEE"]["area"], 1)
        self.assertEqual(by_word["NNEE"]["major"], 2)
        self.assertNotIn([1, 2, 1], counter["order_two_reference_terms"])

    def test_small_independent_witness_and_tampering(self):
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
            changed["two_row_regression"][0]["paths_checked"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["two_row_regression"][1]["counts_by_k"][0] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["evacuation_regression"][0]["word_and_evacuation_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["zero_area_orbit_regression"][2]["reversal_orbits"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["candidate_counterexamples"]["central_reversal_dinv_counterexample"]["reversed_dinv"] = 3
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["metadata"]["natural_area_partner_found"] = True
            alterations.append(changed)
            for altered in alterations:
                path.write_text(json.dumps(altered, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path)
            result = subprocess.run([sys.executable, str(READ_ONLY), str(path), "--sha256", "0" * 64],
                                    cwd=ROOT, text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)

    def test_cli_overwrite_optimized_and_committed_hash(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/coordinates/two_row.py", "--max-n", "4",
                    "--evacuation-max-n", "4", "--orbit-max-n", "8"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/coordinates/two_row.py", "--verify", str(output)],
                                      cwd=ROOT, text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/coordinates/two_row.py", "--verify", str(output)],
                                       cwd=ROOT, text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)
        committed = ROOT / "见证/坐标/two-row.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)


if __name__ == "__main__":
    unittest.main()
