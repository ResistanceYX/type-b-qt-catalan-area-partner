#!/usr/bin/env python3
"""第 34 轮：山谷覆盖提升运输、切返计数与全部覆盖边计数。"""

from __future__ import annotations

import ast
import copy
import hashlib
import json
import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.transport import promotion_covers as covers


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读覆盖提升验证.py"
COMMITTED_HASH = "95777d4eba1e344f88a05bd115f1b4a0faa1f1a661fee19d63304cfcdb6448b6"


class RoundThirtyFourTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = covers.build_analysis(3)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0,
                      digest: str | None = None):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        if digest:
            command += ["--sha256", digest]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_valley_transport_and_position_shift(self):
        checked = stable = cutting = 0
        for n in range(1, 7):
            path_list = covers.paths(n)
            promotions = {word: covers.promotion_record(word) for word in path_list}
            for word in path_list:
                for cover in covers.local_covers(word):
                    if word.endswith("E") and cover == word[:-1] + "N":
                        continue
                    record = covers.valley_record(word, cover, promotions)
                    k, ell = record["first_return_k"], record["cover_first_return_k"]
                    position = record["valley_position"]
                    if record["kind"] == "stable_valley":
                        stable += 1
                        self.assertEqual(ell, k)
                        self.assertEqual(record["image_valley_position"], position - 1)
                        self.assertEqual(record["image_area_gap"], 1)
                        self.assertIn(record["cover_image"],
                                      covers.local_covers(record["word_image"]))
                    else:
                        cutting += 1
                        self.assertEqual(position, 2 * k)
                        expected = 1 - 2 * (ell - k) if ell is not None else 2 * k - 2 * n
                        self.assertEqual(record["image_area_gap"], expected)
                        self.assertLess(expected, 0)
                        self.assertNotIn(record["cover_image"],
                                         covers.local_covers(record["word_image"]))
                    checked += 1
        self.assertEqual((checked, stable, cutting), (2942, 2370, 572))

    def test_exact_per_return_and_global_counts(self):
        for n in range(1, 81):
            central = math.comb(2 * n, n)
            cat = math.comb(2 * n - 2, n - 1) // n
            expected = covers.expected_counts(n)
            self.assertEqual(expected["valley_edges"], (n - 1) * central // 2)
            self.assertEqual(expected["first_return_cutting_valley_edges"], central // 2 - cat)
            self.assertEqual(expected["stable_valley_edges"],
                             (n - 2) * central // 2 + cat)
            self.assertEqual(expected["terminal_edges"], central // 2)
            self.assertEqual(expected["preserved_terminal_edges"], cat)
            self.assertEqual(expected["cover_edges"], n * central // 2)
            self.assertEqual(expected["preserved_cover_edges"],
                             (n - 2) * central // 2 + 2 * cat)
            self.assertEqual(expected["nonpreserved_cover_edges"], central - 2 * cat)
            by_k = covers.expected_cutting_by_k(n)
            self.assertEqual(sum(by_k.values()), central // 2 - cat)
            for k, value in by_k.items():
                self.assertEqual(value, covers.catalan(k - 1) *
                                 math.comb(2 * n - 2 * k, n - k))

    def test_catalan_central_binomial_convolution(self):
        for order in range(121):
            left, right = covers.convolution_identity(order)
            direct = sum(covers.catalan(j) * math.comb(2 * (order - j), order - j)
                         for j in range(order + 1))
            self.assertEqual(left, direct)
            self.assertEqual(right, math.comb(2 * order + 2, order + 1) // 2)
            self.assertEqual(2 * right, math.comb(2 * order + 2, order + 1))

    def test_representatives_and_witness_aggregates(self):
        examples = self.small["representative_examples"]
        self.assertEqual(examples["stable_valley_without_return"]["word_image"], "NENN")
        self.assertEqual(examples["stable_valley_without_return"]["cover_image"], "NNEN")
        self.assertEqual(examples["stable_valley_with_return"]["first_return_k"], 3)
        self.assertEqual(examples["stable_valley_with_return"]["cover_first_return_k"], 3)
        self.assertEqual(examples["cutting_valley_with_later_return"]["image_area_gap"], -1)
        self.assertEqual(examples["cutting_valley_without_return"]["image_area_gap"], -2)
        self.assertEqual(examples["preserved_terminal"]["image_area_gap"], 1)
        self.assertEqual(examples["nonpreserved_terminal"]["image_area_gap"], 2)
        rows = self.small["cover_regression"]
        self.assertEqual(sum(row["paths_checked"] for row in rows), 28)
        self.assertEqual(sum(row["cover_edges_checked"] for row in rows), 37)
        self.assertEqual(sum(row["preserved_cover_edges_checked"] for row in rows), 17)

    def test_small_independent_verification_and_tampering(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "small.json"
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            for optimized in (False, True):
                self.run_read_only(path, optimized=optimized, digest=digest)
            alterations = []
            changed = copy.deepcopy(self.small)
            changed["metadata"]["construction_reads_target_coefficients"] = True
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["cover_regression"][0]["cover_edges_checked"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["cover_regression"][1]["cutting_by_first_return_k"]["1"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["cover_regression"][2]["valley_rows_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["stable_valley_without_return"][
                "image_valley_position"] = 3
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["cutting_valley_with_later_return"][
                "image_area_gap"] = 0
            alterations.append(changed)
            for altered in alterations:
                path.write_text(json.dumps(altered, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path, expected=1, digest="0" * 64)

    def test_committed_independent_normal_optimized_and_hash(self):
        committed = ROOT / "见证/运输/promotion-covers.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)
        for optimized in (False, True):
            result = self.run_read_only(committed, optimized=optimized,
                                        digest=COMMITTED_HASH)
            output = json.loads(result.stdout)
            self.assertEqual(output["paths_checked"], 17576)
            self.assertEqual(output["cover_edges_checked"], 67071)
            self.assertEqual(output["preserved_cover_edges_checked"], 50747)
            self.assertFalse(output["target_file_read"])

    def test_cli_safety_determinism_and_standard_library_independence(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/transport/promotion_covers.py", "--max-n", "3"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/transport/promotion_covers.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/transport/promotion_covers.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)
        allowed = {"__future__", "argparse", "collections", "hashlib", "json", "math",
                   "pathlib", "typing"}
        for filename in ("src/typeb/transport/promotion_covers.py", "测试/只读覆盖提升验证.py"):
            tree = ast.parse((ROOT / filename).read_text())
            imports = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    imports.update(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom):
                    imports.add(node.module)
            self.assertLessEqual(imports, allowed, (filename, imports))


if __name__ == "__main__":
    unittest.main()
