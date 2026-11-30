#!/usr/bin/env python3
"""第 29 轮：E 盈余、迭代 NDN 与孤立面积纤维的正负回归。"""

from __future__ import annotations

import copy
import hashlib
import json
import math
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from typeb.coordinates import ndn_coordinates as nd
from typeb.coordinates import ndn_slack as ns
from typeb.core import research


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读NDN盈余验证.py"
COMMITTED_HASH = "5a87869950a3903115622c2d021d1f92b7f4e80a6ac3d9f7ce998fe17f5c6d81"


class RoundTwentyNineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = ns.build_analysis(4, 3, 2, 4, 4, 7, 6)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0):
        command = [sys.executable]
        if optimized:
            command.append("-O")
        command += [str(READ_ONLY), str(path)]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_area_slack_bijection_and_zero_E(self):
        checked = 0
        for n in range(1, 7):
            for word in research.enumerate_paths(n):
                a = nd.signature(word)
                e = len(a) - 1
                u = ns.slack_from_signature(a)
                self.assertEqual(ns.signature_from_slack(n, e, u), a)
                self.assertEqual(ns.area_from_slack(n, e, u), research.area(word))
                if e == 0:
                    self.assertEqual(u, ())
                    self.assertEqual(research.area(word), n * n)
                checked += 1
        self.assertEqual(checked, 1274)
        self.assertTrue(all(row["NE_prefix_area_preserved"]
                            for row in self.small["area_slack_regression"]))

    def test_slack_domain_and_local_slide(self):
        with self.assertRaises(ns.VerificationError):
            ns.validate_slack(5, 3, (1, -1, 0))
        with self.assertRaises(ns.VerificationError):
            ns.validate_slack(5, 3, (3, 1, 0))
        with self.assertRaises(ns.VerificationError):
            ns.validate_slack(5, 3, (1, 1, 9))
        checked = 0
        for n in range(3, 7):
            for word in research.enumerate_paths(n):
                a = nd.signature(word)
                e = len(a) - 1
                u = ns.slack_from_signature(a)
                for edge, direction, w in ns.legal_adjacent_transfers(n, e, u):
                    b = list(a)
                    b[edge] -= direction
                    b[edge + 1] += 2 * direction
                    b[edge + 2] -= direction
                    self.assertEqual(ns.slack_from_signature(tuple(b)), w)
                    checked += 1
        self.assertGreater(checked, 1000)

    def test_NDN_endpoints_and_stable_screen(self):
        checked = 0
        for n, a in nd.admissible_signatures(7):
            e = len(a) - 1
            v = ns.slack_from_signature(a, ndn=True)
            old = (a[0] - 1,) + a[1:-1] + (a[-1] - 1,)
            old_word = nd.word_from_signature(old)
            lower, upper = nd.ndn_endpoints(n, a)
            R = 2 * n - e - 1
            self.assertEqual(ns.slack_from_signature(old), v)
            self.assertEqual(research.area(lower), research.area(old_word))
            self.assertEqual(research.area(upper), research.area(old_word) + R)
            for m in range(2):
                for r in range(3):
                    self.assertEqual(ns.stable_slack_equation(n, e, v, m, r),
                                     nd.stable_endpoint_equation(a, m, r))
            checked += 1
        self.assertEqual(checked, 1268)

    def test_actual_two_step_odd_E_chain(self):
        old = "NENN"
        b = nd.signature(old)
        chain = [old]
        for ell in (1, 2):
            n = 2 + ell
            a = ns.iterated_signature(b, ell)
            extension = ns.interval_words(n, a, verify_covers=True)
            chain = ["NE" + word for word in chain[:-1]] + extension
            self.assertEqual([research.area(word) for word in chain],
                             list(range(1, 1 + len(chain))))
            for lower, upper in zip(chain, chain[1:]):
                self.assertIn(upper, research.local_covers(lower))
            self.assertEqual(nd.signature(chain[-1]), a)
        self.assertEqual(len(chain), 11)
        self.assertEqual(chain[0], "NENENENN")
        self.assertEqual(research.area(chain[-1]), 11)

    def test_iterated_closed_forms_and_exact_integrality(self):
        for steps in range(21):
            row = ns.iterated_parameters(2, 1, 1, 1, 1, steps)
            self.assertEqual(row["L"], 1 + 3 * steps + steps * steps)
            self.assertEqual(row["r"], 1 + Fraction(steps, 2))
            self.assertEqual(row["integer_r"], steps % 2 == 0)
            self.assertEqual(row["integrality_congruence"], steps % 2 == 0)
        for steps in range(8):
            even = ns.iterated_parameters(4, 2, 0, 17, 0, steps)
            self.assertTrue(even["integer_r"])
            half = ns.iterated_parameters(3, 1, 0, 9, Fraction(1, 2), steps)
            self.assertEqual(half["integer_r"], steps % 2 == 1)
        with self.assertRaises(ns.VerificationError):
            ns.iterated_parameters(3, 1, 0, 10, Fraction(1, 3), 1)

    def test_iterated_rows_and_multinomial(self):
        b = (1, 2)
        for steps in range(1, 9):
            lengths = ns.iterated_root_row_lengths(b, steps)
            self.assertEqual(lengths, (steps, steps + 2))
            a = ns.iterated_signature(b, steps)
            self.assertEqual(ns.iterated_linear_extension_count(b, steps),
                             nd.linear_extension_count(a))
            self.assertEqual(ns.iterated_linear_extension_count(b, steps, first_nn=True),
                             nd.linear_extension_count(a, first_nn=True))
            self.assertEqual(sum(lengths), 2 * (2 + steps) - 2)

    def test_infinite_isolated_family(self):
        for e in range(5, 41):
            row = ns.isolated_top_family(e)
            self.assertEqual(row["n"], e + 1)
            self.assertEqual(row["area"], e + 6)
            self.assertNotEqual(row["isolated_signature"], row["other_signature"])
            self.assertEqual(ns.legal_adjacent_transfers(
                e + 1, e, row["isolated_slack"], ndn=True), [])
            self.assertGreaterEqual(row["other_legal_moves"], 1)
            self.assertEqual(ns.slack_from_signature(row["isolated_signature"], ndn=True),
                             row["isolated_slack"])

    def test_smallest_fiber_components(self):
        size, sizes = ns._fiber_components(6, 5, 11)
        self.assertEqual((size, sizes), (5, [4, 1]))
        row = ns.isolated_top_family(5)
        self.assertEqual(row["isolated_signature"], (4, 1, 0, 0, 1, 1))
        self.assertEqual(row["other_signature"], (2, 3, 1, 0, 0, 1))
        self.assertEqual(row["isolated_slack"], (2, 2, 1, 0, 0))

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
            changed["area_slack_regression"][0]["paths_checked"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["iterated_chain_regression"][0]["chain_words_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["isolated_fiber_regression"]["small_fiber_components"][0][
                "adjacent_slide_component_sizes"] = [5]
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["odd_E_two_step_example"]["records"][1]["r"] = "1"
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["metadata"]["iterated_chains_require_integral_r"] = True
            alterations.append(changed)
            for altered in alterations:
                path.write_text(json.dumps(altered, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path, expected=0)
            result = subprocess.run(
                [sys.executable, str(READ_ONLY), str(path), "--sha256", "0" * 64],
                cwd=ROOT, text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)

    def test_cli_overwrite_optimized_and_project_verification(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/coordinates/ndn_slack.py", "--max-n", "4",
                    "--iteration-base-max-n", "3", "--iteration-steps", "2",
                    "--parameter-max-n0", "4", "--parameter-steps", "4",
                    "--isolated-max-e", "7", "--component-max-e", "6"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run(
                [sys.executable, "src/typeb/coordinates/ndn_slack.py", "--verify", str(output)],
                cwd=ROOT, text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run(
                [sys.executable, "-O", "src/typeb/coordinates/ndn_slack.py", "--verify", str(output)],
                cwd=ROOT, text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)
        committed = ROOT / "见证/坐标/ndn-slack.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)


if __name__ == "__main__":
    unittest.main()
