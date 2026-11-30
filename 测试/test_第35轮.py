#!/usr/bin/env python3
"""第 35 轮：切返山谷的联合返回律、缺陷回文与总缺陷质量。"""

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

from typeb.transport import return_defects as defects


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读返回缺陷验证.py"
COMMITTED_HASH = "f661750e2b66cd3f05715d4cbab82267f0e0b3fa0509bd26d57cbab1204cfdc9"


class RoundThirtyFiveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = defects.build_analysis(3)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0,
                      digest: str | None = None):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        if digest:
            command += ["--sha256", digest]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_suffix_return_lifting_edge_by_edge(self):
        checked = finite = infinite = 0
        for n in range(1, 7):
            path_list = defects.pc.paths(n)
            promotions = {word: defects.pc.promotion_record(word) for word in path_list}
            for word in path_list:
                record = defects.cutting_record(word, promotions)
                if record is None:
                    continue
                k, h = record["first_return_k"], record["suffix_first_return_h"]
                ell = record["cover_first_return_ell"]
                self.assertEqual(record["primitive_dyck_prefix"], word[:2 * k])
                self.assertEqual(record["nonnegative_suffix"], word[2 * k:])
                if h is None:
                    infinite += 1
                    self.assertIsNone(ell)
                    self.assertEqual(record["promoted_area_gap"], 2 * k - 2 * n)
                    self.assertEqual(record["defect_magnitude"], 2 * (n - k))
                else:
                    finite += 1
                    self.assertEqual(ell, k + h)
                    self.assertEqual(record["promoted_area_gap"], 1 - 2 * h)
                    self.assertEqual(record["defect_magnitude"], 2 * h - 1)
                checked += 1
        self.assertEqual((checked, finite, infinite), (572, 286, 286))

    def test_joint_counts_and_half_split(self):
        for n in range(1, 81):
            pairs = defects.expected_finite_by_pair(n)
            none = defects.expected_no_return_by_k(n)
            by_t = defects.expected_finite_by_t(n)
            for (k, t), value in pairs.items():
                self.assertEqual(value, defects.catalan(k - 1) * defects.catalan(t - 1) *
                                 defects.central(n - k - t))
            for k, value in none.items():
                self.assertEqual(value, defects.catalan(k - 1) * defects.central(n - k) // 2)
            for t, value in by_t.items():
                self.assertEqual(value, none[t])
                self.assertEqual(sum(v for (k, u), v in pairs.items() if u == t), value)
            counts = defects.expected_counts(n)
            self.assertEqual(counts["finite_return_cutting_valleys"],
                             counts["no_return_cutting_valleys"])
            self.assertEqual(counts["cutting_valleys"], defects.cutting_count(n))
        # The half-split needs m>=1: the empty nonnegative word is the m=0 exception.
        for m in range(5):
            words = []

            def visit(word, height):
                if len(word) == 2 * m:
                    words.append(word)
                    return
                visit(word + "N", height + 1)
                if height:
                    visit(word + "E", height - 1)

            visit("", 0)
            finite = 0
            for word in words:
                height = 0
                returned = False
                for step in word:
                    height += 1 if step == "N" else -1
                    returned |= height == 0
                finite += returned
            infinite = len(words) - finite
            if m == 0:
                self.assertEqual((finite, infinite), (0, 1))
            else:
                self.assertEqual(finite, infinite)
                self.assertEqual(2 * finite, defects.central(m))

    def test_defect_polynomial_palindrome_and_mass(self):
        expected = {
            1: {}, 2: {1: 1, 2: 1}, 3: {1: 3, 2: 1, 3: 1, 4: 3},
            4: {1: 10, 2: 2, 3: 3, 4: 3, 5: 2, 6: 10},
        }
        for n, polynomial in expected.items():
            self.assertEqual(defects.defect_polynomial(n), polynomial)
        for n in range(1, 101):
            polynomial = defects.defect_polynomial(n)
            total = sum(polynomial.values())
            mass = sum(e * value for e, value in polynomial.items())
            self.assertEqual(total, defects.cutting_count(n))
            for exponent, value in polynomial.items():
                self.assertEqual(value, polynomial.get(2 * n - 1 - exponent, 0))
            self.assertEqual(2 * mass, (2 * n - 1) * total)
            self.assertEqual(mass, (n - 1) * defects.central(n) // 2)

    def test_convolution_and_central_catalan_identity(self):
        for order in range(121):
            left = sum(defects.catalan(j) * defects.central(order - j)
                       for j in range(order + 1))
            self.assertEqual(left, defects.central(order + 1) // 2)
            self.assertEqual(2 * left, defects.central(order + 1))
        for n in range(1, 121):
            self.assertEqual(defects.central(n),
                             2 * (2 * n - 1) * defects.catalan(n - 1))

    def test_representatives_and_small_aggregates(self):
        examples = self.small["representative_examples"]
        self.assertEqual(examples["finite_return"]["word"], "NENE")
        self.assertEqual(examples["finite_return"]["cover"], "NNEE")
        self.assertEqual(examples["finite_return"]["promoted_area_gap"], -1)
        self.assertEqual(examples["no_return"]["word"], "NENN")
        self.assertEqual(examples["no_return"]["cover"], "NNEN")
        self.assertEqual(examples["no_return"]["promoted_area_gap"], -2)
        rows = self.small["return_defect_regression"]
        self.assertEqual(sum(row["paths_checked"] for row in rows), 28)
        self.assertEqual(sum(row["cutting_valleys_checked"] for row in rows), 10)
        self.assertEqual(sum(row["finite_return_cutting_valleys"] for row in rows), 5)
        self.assertEqual(sum(row["no_return_cutting_valleys"] for row in rows), 5)
        self.assertEqual(sum(row["total_abs_defect"] for row in rows), 23)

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
            changed["return_defect_regression"][1]["cutting_valleys_checked"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["return_defect_regression"][2]["finite_by_original_k_and_return_gap_t"]["1,1"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["return_defect_regression"][2]["defect_magnitude_coefficients"]["1"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["return_defect_regression"][2]["return_defect_rows_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["finite_return"]["promoted_area_gap"] = 0
            alterations.append(changed)
            for altered in alterations:
                path.write_text(json.dumps(altered, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path, expected=1, digest="0" * 64)

    def test_committed_independent_normal_optimized_and_hash(self):
        committed = ROOT / "见证/运输/return-defects.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)
        for optimized in (False, True):
            result = self.run_read_only(committed, optimized=optimized, digest=COMMITTED_HASH)
            output = json.loads(result.stdout)
            self.assertEqual(output["paths_checked"], 17576)
            self.assertEqual(output["cutting_valleys_checked"], 8162)
            self.assertEqual(output["finite_return_cutting_valleys"], 4081)
            self.assertEqual(output["no_return_cutting_valleys"], 4081)
            self.assertEqual(output["total_abs_defect"], 58283)
            self.assertFalse(output["target_file_read"])
            self.assertFalse(output["path_level_defect_involution_constructed"])

    def test_cli_safety_determinism_and_dependency_boundary(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/transport/return_defects.py", "--max-n", "3"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/transport/return_defects.py", "--verify", str(output)],
                                      cwd=ROOT, text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/transport/return_defects.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)
        imports = {}
        for filename in ("src/typeb/transport/return_defects.py", "测试/只读返回缺陷验证.py"):
            tree = ast.parse((ROOT / filename).read_text())
            found = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    found.update(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom):
                    if node.module.startswith("typeb."):
                        found.update(f"{node.module}.{alias.name}" for alias in node.names)
                    else:
                        found.add(node.module)
            imports[filename] = found
        self.assertLessEqual(imports["src/typeb/transport/return_defects.py"],
                             {"__future__", "argparse", "collections", "hashlib", "json",
                              "math", "pathlib", "typeb.transport.promotion_covers"})
        self.assertLessEqual(imports["测试/只读返回缺陷验证.py"],
                             {"__future__", "argparse", "collections", "hashlib", "json",
                              "math", "pathlib"})
        self.assertNotIn("typeb.transport.promotion_covers", imports["测试/只读返回缺陷验证.py"])


if __name__ == "__main__":
    unittest.main()
