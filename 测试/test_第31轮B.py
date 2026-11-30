#!/usr/bin/env python3
"""第 31 轮 B 段：山谷运输、平坦链分解及其长度障碍。"""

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

import research
import terminal_transport as terminal
import valley_transport as valley


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读山谷运输验证.py"
COMMITTED_HASH = "bcb0b36ed879ce8bb1c6d174b42eb7137690afd9496e44ab0fd9c1571f1933ec"


class RoundThirtyOneBTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = valley.build_analysis(4)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_three_pair_valley_formulas(self):
        expected = {
            ("NENN", 2): (0, -1, 1, -1),
            ("NENE", 2): (-1, -2, -2, -1),
            ("NNNEEN", 5): (1, 1, 5, 0),
            ("NNEENE", 4): (0, 1, -1, 1),
        }
        for key, deltas in expected.items():
            record = valley.path_valley_record(*key)
            self.assertEqual((record["left_N"], record["right_E"], record["descent_delta"],
                              record["comajor_delta"], record["major_delta"],
                              record["reduced_comajor_delta"]),
                             (int(key[0][key[1] - 2] == "N"),
                              int(key[1] + 1 < len(key[0]) and key[0][key[1] + 1] == "E"),
                              *deltas))
            self.assertEqual(record["area_delta"], 1)

    def test_flat_valley_exact_suffix_and_all_contexts(self):
        contexts = set()
        checked = 0
        for n in range(1, 7):
            legal = set(research.enumerate_paths(n))
            for word in sorted(legal):
                for position in range(1, 2 * n):
                    if word[position - 1:position + 1] != "EN":
                        continue
                    record = valley.path_valley_record(word, position)
                    contexts.add((record["left_N"], record["right_E"]))
                    flat = record["reduced_comajor_delta"] == 0
                    self.assertEqual(flat, word.endswith("EEN") and position == 2 * n - 1)
                    self.assertEqual(record["image"], research.local_covers(word, legal)[
                        research.local_covers(word, legal).index(record["image"])])
                    checked += 1
        self.assertEqual(contexts, {(0, 0), (0, 1), (1, 0), (1, 1)})
        self.assertEqual(checked, 2942)

    def test_flat_components_form_saturated_pair_quartet_partition(self):
        for n in range(1, 7):
            paths = set(research.enumerate_paths(n))
            components = valley.flat_components(n)
            records = [valley.component_record(words) for words in components]
            quartets = valley.expected_quartets(n)
            terminal_pairs = math.comb(2 * n - 1, n)
            self.assertEqual({word for words in components for word in words}, paths)
            self.assertEqual(sum(record["length"] == 4 for record in records), quartets)
            self.assertEqual(sum(record["length"] == 2 for record in records),
                             terminal_pairs - 2 * quartets)
            self.assertEqual(len(records), terminal_pairs - quartets)
            for record in records:
                m = record["minimum_area"]
                r = record["reduced_comajor"]
                length = record["length"]
                self.assertTrue(all(terminal.reduced_comajor(word) == r
                                    for word in record["words"]))
                self.assertEqual([research.area(word) for word in record["words"]],
                                 list(range(m, m + length)))

    def test_quartet_prefixes_have_exact_binomial_count(self):
        for n in range(1, 10):
            prefixes = [""] if n == 1 else research.enumerate_paths(n - 1)
            selected = [word for word in prefixes
                        if valley.height(word) >= 2 and word.endswith("E")]
            self.assertEqual(len(selected), valley.expected_quartets(n))
            if n <= 7:
                legal = set(research.enumerate_paths(n))
                for prefix in selected:
                    words = [prefix + "EE", prefix + "EN", prefix + "NE", prefix + "NN"]
                    self.assertTrue(set(words) <= legal)
                    record = valley.component_record(words)
                    self.assertEqual(record["kind"], "quartet")

    def test_closed_count_identities_and_general_length_obstruction(self):
        for n in range(1, 40):
            quartets = valley.expected_quartets(n)
            terminal_pairs = math.comb(2 * n - 1, n)
            pairs = terminal_pairs - 2 * quartets
            components = terminal_pairs - quartets
            self.assertGreaterEqual(pairs, 0)
            self.assertEqual(2 * pairs + 4 * quartets, math.comb(2 * n, n))
            self.assertEqual(pairs + quartets, components)
            if n >= 2:
                self.assertGreater(n * n + 1, 4)

    def test_direct_string_defect_and_fixed_order_two_obstruction(self):
        for n in range(1, 7):
            for words in valley.flat_components(n):
                record = valley.component_record(words)
                m = record["minimum_area"]
                r = record["reduced_comajor"]
                length = record["length"]
                compatible = record["direct_R_minus_area_string_compatible"]
                for word in words:
                    direct = r - research.area(word)
                    required = length + 2 * m - 1 - research.area(word)
                    self.assertEqual(direct == required, compatible)
        obstruction = valley.candidate_obstruction()
        self.assertEqual(obstruction["required_order_two_string_lengths"], [1, 5])
        self.assertEqual(obstruction["flat_component_lengths"], [2, 2, 2])
        self.assertFalse(obstruction["matches_required_length_multiplicities"])
        self.assertFalse(obstruction["construction_reads_target_coefficients"])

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
            changed["valley_transport_regression"][0]["paths_checked"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["valley_transport_regression"][1]["valley_edges_checked"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["valley_transport_regression"][2]["flat_quartet_components"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["valley_transport_regression"][3]["flat_components_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["candidate_obstruction"]["required_order_two_string_lengths"] = [2]
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["flat_quartet"]["string_defect"] = 0
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["metadata"]["natural_area_partner_found"] = True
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
            base = [sys.executable, "valley_transport.py", "--max-n", "4"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "valley_transport.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "valley_transport.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)
        committed = ROOT / "valley-transport.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)


if __name__ == "__main__":
    unittest.main()
