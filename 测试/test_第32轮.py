#!/usr/bin/env python3
"""第 32 轮：末步 comajor 闭包、精确范围与范围—平坦性两难。"""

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

from typeb.transport import closure_energy as closure
from typeb.core import research
from typeb.transport import terminal_transport as terminal
from typeb.transport import valley_transport as valley


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读闭包能量验证.py"
COMMITTED_HASH = "7b1792c2c6553f7e46b21345bfaac25b4665ae7ebcb7565e0018a6d0d3381dd9"


class RoundThirtyTwoTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = closure.build_analysis(4)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_suffix_identities_and_terminal_pair_invariance(self):
        for n in range(1, 7):
            for word in research.enumerate_paths(n):
                record = closure.energy_record(word)
                cc = terminal.comajor_index(word)
                self.assertEqual(record["E_closure_energy"], cc + int(word.endswith("NN")))
                self.assertEqual(record["N_closure_energy"], cc - int(word.endswith("NE")))
                prefix = word[:-1]
                self.assertEqual(record["E_closure_energy"] - record["N_closure_energy"],
                                 int(prefix.endswith("N")))
                if word.endswith("E"):
                    image = terminal.terminal_raise(word)
                    for letter in ("E", "N"):
                        self.assertEqual(closure.closure_energy(word, letter),
                                         closure.closure_energy(image, letter))
                    self.assertEqual(research.area(image), research.area(word) + 1)

    def test_exact_extrema_and_extremizers(self):
        for n in range(1, 8):
            paths = research.enumerate_paths(n)
            extrema = closure.extreme_words(n)
            for letter in ("E", "N"):
                values = {word: closure.closure_energy(word, letter) for word in paths}
                minimum = min(values.values())
                maximum = max(values.values())
                self.assertEqual(minimum, 1 if letter == "E" else 0)
                self.assertEqual(maximum, n * n - (letter == "N"))
                self.assertEqual(sorted(w for w, v in values.items() if v == minimum),
                                 extrema["minimum"])
                self.assertEqual(sorted(w for w, v in values.items() if v == maximum),
                                 extrema["maximum"])
        for n in range(1, 50):
            self.assertLess(n * n - 1, n * n)
            self.assertEqual((n - 1) * (n + 1), n * n - 1)

    def test_closure_valley_transport_and_flat_classification(self):
        expected = {
            ("NENN", 2): (-2, -1),
            ("NENE", 2): (-2, -1),
            ("NNNEEN", 5): (1, 0),
            ("NNEENE", 4): (1, 2),
        }
        for key, deltas in expected.items():
            record = closure.path_valley_energy_record(*key)
            self.assertEqual((record["E_closure_delta"], record["N_closure_delta"]), deltas)
        contexts = set()
        checked = 0
        for n in range(1, 7):
            for word in research.enumerate_paths(n):
                for position in range(1, 2 * n):
                    if word[position - 1:position + 1] != "EN":
                        continue
                    record = closure.path_valley_energy_record(word, position)
                    contexts.add((record["left_N"], record["right_E"]))
                    self.assertFalse(record["E_closure_flat"])
                    self.assertEqual(record["N_closure_flat"],
                                     word.endswith("EEN") and position == 2 * n - 1)
                    self.assertEqual(record["area_delta"], 1)
                    checked += 1
        self.assertEqual(contexts, {(0, 0), (0, 1), (1, 0), (1, 1)})
        self.assertEqual(checked, 2942)

    def test_complete_flat_partitions_and_component_energies(self):
        for n in range(1, 7):
            paths = set(research.enumerate_paths(n))
            terminal_pairs = math.comb(2 * n - 1, n)
            quartets = valley.expected_quartets(n)
            for letter in ("E", "N"):
                components = closure.flat_components(n, letter)
                records = [closure.component_record(words, letter) for words in components]
                self.assertEqual({w for words in components for w in words}, paths)
                self.assertEqual(sum(map(len, components)), len(paths))
                for record in records:
                    m = record["minimum_area"]
                    length = record["length"]
                    energy = record["closure_energy"]
                    self.assertEqual([research.area(w) for w in record["words"]],
                                     list(range(m, m + length)))
                    self.assertTrue(all(closure.closure_energy(w, letter) == energy
                                        for w in record["words"]))
            e_records = [closure.component_record(words, "E")
                         for words in closure.flat_components(n, "E")]
            n_records = [closure.component_record(words, "N")
                         for words in closure.flat_components(n, "N")]
            self.assertEqual(len(e_records), terminal_pairs)
            self.assertTrue(all(record["length"] == 2 for record in e_records))
            self.assertEqual(sum(r["length"] == 2 for r in n_records), terminal_pairs - 2 * quartets)
            self.assertEqual(sum(r["length"] == 4 for r in n_records), quartets)
            self.assertEqual([r["words"] for r in n_records], valley.flat_components(n))

    def test_closed_counts_and_arbitrary_order_obstructions(self):
        for n in range(1, 40):
            terminal_pairs = math.comb(2 * n - 1, n)
            quartets = valley.expected_quartets(n)
            pairs = terminal_pairs - 2 * quartets
            self.assertEqual(2 * terminal_pairs, math.comb(2 * n, n))
            self.assertEqual(2 * pairs + 4 * quartets, math.comb(2 * n, n))
            self.assertEqual(closure.closure_energy("NE" * n, "E"), n * n)
            self.assertEqual(closure.closure_energy("NE" * n, "N"), n * n - 1)
            self.assertLess(n * n - 1, n * n)
            if n >= 2:
                self.assertGreater(n * n + 1, 2)
                self.assertGreater(n * n + 1, 4)

    def test_direct_string_defect_and_order_one_exception(self):
        for n in range(1, 7):
            for letter in ("E", "N"):
                for words in closure.flat_components(n, letter):
                    record = closure.component_record(words, letter)
                    m = record["minimum_area"]
                    energy = record["closure_energy"]
                    length = record["length"]
                    compatible = record["direct_closure_minus_area_string_compatible"]
                    for word in words:
                        direct = energy - research.area(word)
                        required = length + 2 * m - 1 - research.area(word)
                        self.assertEqual(direct == required, compatible)
        one = self.small["closure_energy_regression"][0]
        two = self.small["closure_energy_regression"][1]
        self.assertEqual(one["E_required_longest_string_components"], 1)
        self.assertEqual(one["N_required_longest_string_components"], 0)
        self.assertEqual(two["E_required_longest_string_components"], 0)
        self.assertEqual(two["E_pair_string_defect_terms"], [[-6, 1], [-1, 1], [3, 1]])
        self.assertEqual(two["N_pair_string_defect_terms"], [[-7, 1], [-1, 1], [2, 1]])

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
            changed["metadata"]["target_coefficients_read"] = True
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["closure_energy_regression"][0]["E_maximum_energy"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["closure_energy_regression"][1]["N_flat_valley_edges"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["closure_energy_regression"][2]["E_components_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["closure_energy_regression"][3]["N_maximum_energy"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["N_closure_flat_quartet"]["string_defect"] = 0
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["order_three_extreme_terminal_pairs"][0][
                "E_closure_energy"] = 0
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
            base = [sys.executable, "src/typeb/transport/closure_energy.py", "--max-n", "4"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/transport/closure_energy.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/transport/closure_energy.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)
        committed = ROOT / "见证/运输/closure-energy.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)


if __name__ == "__main__":
    unittest.main()
