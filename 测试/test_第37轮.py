#!/usr/bin/env python3
"""第 37 轮：循环旋转双射与覆盖面积的精确运输。"""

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

from typeb.transport import area_transport as transport
from typeb.transport import promotion_covers as pc
from typeb.transport import return_defects as rd


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读面积运输验证.py"
COMMITTED_HASH = "bdd1fd0128b741b37ed85c16335140fad10d4fbe6e2c309b3540274ca4999392"


class RoundThirtySevenTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = transport.build_analysis(3)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0,
                      digest: str | None = None):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        if digest:
            command += ["--sha256", digest]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_rotation_is_edge_bijection_through_order_six(self):
        checked = 0
        for n in range(1, 7):
            paths = pc.paths(n)
            promotions = {word: pc.promotion_record(word) for word in paths}
            rotated = set()
            terminals = set()
            for word in paths:
                record = transport.rotation_record(word, promotions)
                if record is not None:
                    rotated.add(record["rotated_word"])
                    self.assertEqual(record["lower_area_delta"],
                                     record["first_return_k"] * record["suffix_height"])
                    h = record["suffix_first_return_h"]
                    d = record["lower_area_delta"]
                    k = record["first_return_k"]
                    if h is None:
                        self.assertEqual(record["promoted_lower_area_delta"],
                                         d + 2 * k - (2 * n + 1))
                        self.assertEqual(record["promoted_cover_area_delta"], d + 1)
                    else:
                        self.assertEqual(record["promoted_lower_area_delta"], d + 2 * (k - h))
                        self.assertEqual(record["promoted_cover_area_delta"], d + 2 * k + 1)
                    checked += 1
                if word.endswith("E"):
                    inverse = transport.terminal_record(word, promotions)
                    if inverse is not None:
                        terminals.add(word)
                        self.assertEqual(inverse["cutting_word"][:-len(inverse[
                            "nonnegative_prefix_q"])], inverse["primitive_dyck_suffix_a"])
                        rotated_record = transport.rotation_record(
                            inverse["cutting_word"], promotions)
                        self.assertEqual(rotated_record["rotated_word"], word)
            self.assertEqual(rotated, terminals)
            self.assertEqual(len(rotated), rd.cutting_count(n))
        self.assertEqual(checked, 572)

    def test_inverse_last_height_split_and_preserved_exception(self):
        self.assertEqual(transport.last_primitive_suffix("NNNE"), ("NN", "NE"))
        self.assertEqual(transport.last_primitive_suffix("NENENNEE"), ("NENE", "NNEE"))
        with self.assertRaises(ValueError):
            transport.last_primitive_suffix("NNEE")
        self.assertIsNone(transport.terminal_record("NNEE"))
        self.assertIsNone(transport.terminal_record("NENN"))
        fixed_word = transport.rotation_record("NENE")
        self.assertEqual(fixed_word["rotated_word"], "NENE")
        self.assertNotEqual(fixed_word["cover"], fixed_word["rotated_cover"])

    def test_exact_area_examples_and_field_error_counterexample(self):
        examples = self.small["representative_examples"]
        no_return = examples["rotation_no_return"]
        self.assertEqual((no_return["word"], no_return["rotated_word"]), ("NENN", "NNNE"))
        self.assertEqual((no_return["lower_area_delta"],
                          no_return["promoted_lower_area_delta"],
                          no_return["promoted_cover_area_delta"]), (2, -1, 3))
        self.assertEqual((no_return["source_promoted_area"],
                          no_return["rotated_promoted_area"],
                          no_return["source_cover_promoted_area"],
                          no_return["rotated_cover_promoted_area"]), (3, 2, 1, 4))
        self.assertEqual(pc.promotion_record("NENN")["image"], "NNNE")
        self.assertEqual(pc.promotion_record("NNNE")["image"], "NNEN")
        defect = examples["defect_involution_finite_to_no_return"]
        reverse = examples["defect_involution_no_return_to_finite"]
        self.assertEqual((defect["lower_area_delta"], defect["promoted_lower_area_delta"],
                          defect["promoted_cover_area_delta"]), (1, 2, 1))
        self.assertEqual((reverse["lower_area_delta"], reverse["promoted_lower_area_delta"],
                          reverse["promoted_cover_area_delta"]), (-1, -2, -1))
        marker = examples["promotion_area_field_counterexample"]
        self.assertTrue(marker["old_equal_delta_claim_refuted"])
        self.assertEqual(marker["correct_promotion_field"], "image_area")

    def test_counts_metadata_and_witness_boundaries(self):
        for n in range(1, 81):
            self.assertEqual(rd.cutting_count(n),
                             rd.central(n) // 2 - rd.catalan(n - 1))
            expected = rd.expected_counts(n)
            self.assertEqual(expected["finite_return_cutting_valleys"],
                             expected["no_return_cutting_valleys"])
        rows = self.small["rotation_regression"]
        self.assertEqual(sum(row["cutting_valleys_checked"] for row in rows), 10)
        self.assertEqual(sum(row["nonpreserved_terminal_edges_checked"] for row in rows), 10)
        metadata = self.small["metadata"]
        self.assertTrue(metadata["cutting_to_nonpreserved_terminal_bijection_constructed"])
        self.assertTrue(metadata["nonpreserved_terminal_edges_included"])
        self.assertFalse(metadata["area_preservation_claimed"])
        self.assertFalse(metadata["promoted_lower_area_preserved"])
        self.assertTrue(metadata["unit_promoted_cover_transport_for_defect_involution"])
        self.assertFalse(metadata["unit_defect_valley_edge_bijection_constructed"])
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
            changed["metadata"]["cutting_to_nonpreserved_terminal_bijection_constructed"] = False
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["rotation_regression"][1]["unique_rotated_words"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["rotation_regression"][2]["lower_area_delta_distribution"]["0"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["rotation_regression"][2]["rotation_rows_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["defect_area_regression"][2]["promoted_cover_area_delta_distribution"] = {"0": 8}
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["promotion_area_field_counterexample"][
                "promoted_lower_area_delta"] = 2
            alterations.append(changed)
            for altered in alterations:
                path.write_text(json.dumps(altered, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path, expected=1, digest="0" * 64)

    def test_committed_independent_normal_optimized_and_hash(self):
        committed = ROOT / "见证/运输/area-transport.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)
        for optimized in (False, True):
            result = self.run_read_only(committed, optimized=optimized, digest=COMMITTED_HASH)
            output = json.loads(result.stdout)
            self.assertEqual(output["paths_checked"], 17576)
            self.assertEqual(output["cutting_valleys_checked"], 8162)
            self.assertEqual(output["nonpreserved_terminal_edges_checked"], 8162)
            self.assertEqual(output["directed_defect_edges_checked"], 8162)
            self.assertTrue(output["cutting_to_nonpreserved_terminal_bijection_constructed"])
            self.assertFalse(output["area_preservation_claimed"])
            self.assertFalse(output["natural_area_partner_claimed"])
            self.assertFalse(output["complete_decomposition_claimed"])

    def test_cli_safety_determinism_and_optimized_project_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/transport/area_transport.py", "--max-n", "3"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/transport/area_transport.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/transport/area_transport.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)

    def test_dependency_boundary_and_explicit_exceptions(self):
        imports = {}
        for filename in ("src/typeb/transport/area_transport.py", "测试/只读面积运输验证.py"):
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
        self.assertLessEqual(imports["src/typeb/transport/area_transport.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "pathlib",
            "typeb.transport.promotion_covers", "typeb.transport.return_defects", "typeb.transport.defect_involution",
        })
        self.assertLessEqual(imports["测试/只读面积运输验证.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "math", "pathlib",
        })
        for forbidden in ("typeb.transport.promotion_covers", "typeb.transport.return_defects", "typeb.transport.defect_involution",
                          "typeb.transport.area_transport"):
            self.assertNotIn(forbidden, imports["测试/只读面积运输验证.py"])


if __name__ == "__main__":
    unittest.main()
