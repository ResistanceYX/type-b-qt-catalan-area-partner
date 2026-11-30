#!/usr/bin/env python3
"""第 36 轮：非负字返回对合与切返山谷的路径级缺陷对合。"""

from __future__ import annotations

import ast
import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.transport import defect_involution as involution
from typeb.transport import promotion_covers as pc
from typeb.transport import return_defects as rd


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读缺陷对合验证.py"
COMMITTED_HASH = "6662f486247ab8433b04fb9123eea3224bf3baf2dac18bd3c7852f7cb7901b25"


class RoundThirtySixTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = involution.build_analysis(3)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0,
                      digest: str | None = None):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        if digest:
            command += ["--sha256", digest]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_return_involution_exhaustive_and_representatives(self):
        checked = 0
        for m in range(1, 7):
            for word in pc.paths(m):
                image = involution.return_involution(word)
                self.assertEqual(involution.return_involution(image), word)
                self.assertNotEqual(image, word)
                self.assertEqual((pc.first_return(image) is not None),
                                 (pc.first_return(word) is None))
                checked += 1
        self.assertEqual(checked, 1274)
        examples = self.small["representative_examples"]["return_involution"]
        self.assertEqual([(row["word"], row["image"]) for row in examples], [
            ("NENN", "NNNN"), ("NENE", "NNNE"), ("NNEE", "NNEN"),
            ("NNNN", "NENN"), ("NNNE", "NENE"), ("NNEN", "NNEE"),
        ])
        for invalid in ("", "N", "NEE", "EN"):
            with self.assertRaises(ValueError):
                involution.return_involution(invalid)

    def test_cutting_involution_edge_by_edge(self):
        checked = finite = infinite = 0
        for n in range(1, 7):
            paths = pc.paths(n)
            promotions = {word: pc.promotion_record(word) for word in paths}
            for word in paths:
                source = rd.cutting_record(word, promotions)
                if source is None:
                    self.assertIsNone(involution.cutting_involution(word, promotions))
                    continue
                record = involution.cutting_involution(word, promotions)
                self.assertIsNotNone(record)
                image = record["image"]
                inverse = involution.cutting_involution(image, promotions)
                self.assertEqual(inverse["image"], word)
                self.assertEqual(record["source_defect_magnitude"]
                                 + record["image_defect_magnitude"], 2 * n - 1)
                if record["direction"] == "finite_to_no_return":
                    finite += 1
                    self.assertEqual(record["return_parameter_t"],
                                     source["suffix_first_return_h"])
                    self.assertIsNone(record["image_suffix_first_return_h"])
                    self.assertEqual(record["image_first_return_k"],
                                     source["suffix_first_return_h"])
                else:
                    infinite += 1
                    self.assertEqual(record["return_parameter_t"], source["first_return_k"])
                    self.assertEqual(record["image_suffix_first_return_h"],
                                     source["first_return_k"])
                checked += 1
        self.assertEqual((checked, finite, infinite), (572, 286, 286))

    def test_parameter_bijections_counts_and_defect_palindrome(self):
        for n in range(1, 81):
            expected = rd.expected_finite_by_t(n)
            self.assertEqual(expected, rd.expected_no_return_by_k(n))
            for t, value in expected.items():
                finite_defect = 2 * t - 1
                no_return_defect = 2 * (n - t)
                self.assertEqual(finite_defect + no_return_defect, 2 * n - 1)
                self.assertEqual(value, rd.catalan(t - 1) * rd.central(n - t) // 2)
            polynomial = rd.defect_polynomial(n)
            for exponent, value in polynomial.items():
                self.assertEqual(value, polynomial.get(2 * n - 1 - exponent, 0))
        rows = self.small["cutting_involution_regression"]
        self.assertEqual(sum(row["cutting_valleys_checked"] for row in rows), 10)
        self.assertEqual(sum(row["unordered_defect_pairs_checked"] for row in rows), 5)
        self.assertEqual(sum(row["fixed_points"] for row in rows), 0)

    def test_concatenation_counterexample_and_area_boundary(self):
        examples = self.small["representative_examples"]
        counterexample = examples["concatenation_order_counterexample"]
        self.assertEqual(counterexample, {
            "no_return_input": "NNEENN",
            "correct_image": "NENNEE",
            "naive_block_rotation_image": "NNEENE",
            "naive_image_mapped_again": "NENNEN",
            "naive_rule_is_not_inverse": True,
        })
        self.assertEqual(involution.cutting_involution("NENNEE")["image"], "NNEENN")
        self.assertNotEqual(involution.cutting_involution("NNEENE")["image"], "NNEENN")
        area_example = examples["area_nonpreservation_example"]
        self.assertEqual((area_example["area"], area_example["image_area"]), (1, 4))
        self.assertNotEqual(area_example["area"], area_example["image_area"])
        metadata = self.small["metadata"]
        self.assertTrue(metadata["path_level_defect_involution_constructed"])
        self.assertFalse(metadata["area_preservation_claimed"])
        self.assertFalse(metadata["unit_defect_valley_edge_bijection_constructed"])
        self.assertFalse(metadata["nonpreserved_terminal_edges_included"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        self.assertEqual(metadata["new_chains_added_to_official_family"], 0)

    def test_small_independent_verification_and_tampering(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "small.json"
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            for optimized in (False, True):
                self.run_read_only(path, optimized=optimized, digest=digest)
            alterations = []
            changed = copy.deepcopy(self.small)
            changed["metadata"]["path_level_defect_involution_constructed"] = False
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["nonnegative_word_regression"][1]["fixed_points"] = 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["cutting_involution_regression"][2]["finite_to_no_return_by_t"]["1"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["cutting_involution_regression"][2]["defect_magnitude_sum"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["cutting_involution_regression"][2]["cutting_involution_rows_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["concatenation_order_counterexample"]["correct_image"] = "NNEENE"
            alterations.append(changed)
            for altered in alterations:
                path.write_text(json.dumps(altered, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path, expected=1, digest="0" * 64)

    def test_committed_independent_normal_optimized_and_hash(self):
        committed = ROOT / "见证/运输/defect-involution.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)
        for optimized in (False, True):
            result = self.run_read_only(committed, optimized=optimized, digest=COMMITTED_HASH)
            output = json.loads(result.stdout)
            self.assertEqual(output["nonnegative_words_checked"], 17576)
            self.assertEqual(output["cutting_valleys_checked"], 8162)
            self.assertEqual(output["unordered_defect_pairs_checked"], 4081)
            self.assertEqual(output["fixed_points"], 0)
            self.assertTrue(output["path_level_defect_involution_constructed"])
            self.assertFalse(output["target_file_read"])
            self.assertFalse(output["natural_area_partner_claimed"])
            self.assertFalse(output["complete_decomposition_claimed"])

    def test_cli_safety_determinism_and_optimized_project_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/transport/defect_involution.py", "--max-n", "3"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/transport/defect_involution.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/transport/defect_involution.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)

    def test_dependency_boundary_and_explicit_exceptions(self):
        imports = {}
        for filename in ("src/typeb/transport/defect_involution.py", "测试/只读缺陷对合验证.py"):
            tree = ast.parse((ROOT / filename).read_text())
            self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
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
        self.assertLessEqual(imports["src/typeb/transport/defect_involution.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "pathlib",
            "typeb.transport.promotion_covers", "typeb.transport.return_defects",
        })
        self.assertLessEqual(imports["测试/只读缺陷对合验证.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "math", "pathlib",
        })
        self.assertNotIn("typeb.transport.promotion_covers", imports["测试/只读缺陷对合验证.py"])
        self.assertNotIn("typeb.transport.return_defects", imports["测试/只读缺陷对合验证.py"])
        self.assertNotIn("typeb.transport.defect_involution", imports["测试/只读缺陷对合验证.py"])


if __name__ == "__main__":
    unittest.main()
