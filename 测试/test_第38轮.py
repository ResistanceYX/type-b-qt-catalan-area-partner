#!/usr/bin/env python3
"""第 38 轮：非保留末步边上的共轭对合与精确面积运输。"""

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

from typeb.transport import area_transport as at
from typeb.transport import conjugated_transport as ct
from typeb.transport import promotion_covers as pc
from typeb.transport import return_defects as rd


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读共轭运输验证.py"
COMMITTED_HASH = "38a057208b9746a0cd10aeb40f1cac67218883979b9fa2a7adab530e9593bb07"


class RoundThirtyEightTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = ct.build_analysis(3)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0,
                      digest: str | None = None):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        if digest:
            command += ["--sha256", digest]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_complete_involution_and_formulas_through_order_six(self):
        checked = pairs = units = nonunit = 0
        for n in range(1, 7):
            path_list = pc.paths(n)
            promotions = {word: pc.promotion_record(word) for word in path_list}
            terminals = set()
            images = set()
            for word in path_list:
                if not word.endswith("E"):
                    continue
                record = ct.terminal_involution_record(word, promotions)
                if record is None:
                    continue
                checked += 1
                terminals.add(word)
                images.add(record["image"])
                self.assertNotEqual(record["image"], word)
                k = record["finite_side_first_return_k"]
                t = record["return_parameter_t"]
                u = record["tail_semilength_u"]
                r = record["tail_height_parameter_r"]
                sign = 1 if record["direction"] == "finite_to_no_return" else -1
                self.assertEqual(record["lower_area_delta"],
                                 sign * (2 * (t * (r + 1) - k * r) + 2 * u + 1))
                self.assertEqual(record["promoted_lower_area_delta"],
                                 sign * (2 * (t - k) * (r + 1) + 1))
                self.assertEqual(record["cover_area_delta"], record["lower_area_delta"])
                self.assertEqual(record["promoted_cover_area_delta"],
                                 record["promoted_lower_area_delta"])
                self.assertNotEqual(record["lower_area_delta"], 0)
                self.assertNotEqual(record["promoted_lower_area_delta"], 0)
                inverse = ct.terminal_involution_record(record["image"], promotions)
                self.assertEqual(inverse["image"], word)
                if sign == 1:
                    pairs += 1
                    if abs(record["promoted_cover_area_delta"]) == 1:
                        units += 1
                    else:
                        nonunit += 1
            self.assertEqual(images, terminals)
            self.assertEqual(len(images), rd.cutting_count(n))
        self.assertEqual((checked, pairs, units, nonunit), (572, 286, 125, 161))

    def test_direct_word_formula_on_finite_side(self):
        checked = 0
        for n in range(2, 7):
            path_list = pc.paths(n)
            promotions = {word: pc.promotion_record(word) for word in path_list}
            for word in path_list:
                source = rd.cutting_record(word, promotions)
                if source is None or source["suffix_first_return_h"] is None:
                    continue
                parameters = ct.finite_parameters(word, promotions)
                a = parameters["primitive_dyck_a"]
                primitive_r = parameters["primitive_dyck_r"]
                tail = parameters["tail_s"]
                terminal = at.rotation_record(word, promotions)["rotated_word"]
                self.assertEqual(terminal, primitive_r + tail + a)
                record = ct.terminal_involution_record(terminal, promotions)
                expected = a[:-1] + "N" + tail + primitive_r
                self.assertEqual(record["image"], expected)
                checked += 1
        self.assertEqual(checked, 286)

    def test_examples_general_nonunit_family_and_closed_counts(self):
        examples = self.small["representative_examples"]
        positive = examples["unit_positive_n2"]
        nonunit = examples["smallest_nonunit_n3"]
        negative = examples["unit_negative_n3"]
        self.assertEqual((positive["word"], positive["image"],
                          positive["lower_area_delta"],
                          positive["promoted_cover_area_delta"]), ("NENE", "NNNE", 3, 1))
        self.assertEqual((nonunit["word"], nonunit["image"],
                          nonunit["lower_area_delta"],
                          nonunit["promoted_cover_area_delta"]),
                         ("NNEENE", "NNNNEE", 5, 3))
        self.assertEqual((negative["word"], negative["image"],
                          negative["lower_area_delta"],
                          negative["promoted_cover_area_delta"]),
                         ("NENNEE", "NNENNE", 3, -1))
        for n in range(3, 13):
            finite = "NENNEE" + "NE" * (n - 3)
            terminal = at.rotation_record(finite)["rotated_word"]
            record = ct.terminal_involution_record(terminal)
            self.assertEqual(record["promoted_cover_area_delta"], 3)
            self.assertEqual(record["lower_area_delta"], 2 * n - 1)
        expected = [(0, 0), (1, 0), (2, 1), (7, 1), (22, 4), (80, 7), (280, 28),
                    (1043, 62), (3814, 250), (14420, 633)]
        for n, pair in enumerate(expected, 1):
            self.assertEqual((ct.forward_positive_unit_count(n),
                              ct.forward_negative_unit_count(n)), pair)
            self.assertLessEqual(ct.absolute_unit_pair_count(n), rd.cutting_count(n) // 2)
        for n in range(3, 81):
            self.assertLess(ct.absolute_unit_pair_count(n), rd.cutting_count(n) // 2)

    def test_counts_metadata_and_witness_boundaries(self):
        rows = self.small["conjugated_transport_regression"]
        self.assertEqual(sum(row["nonpreserved_terminal_edges_checked"] for row in rows), 10)
        self.assertEqual(sum(row["unordered_conjugated_pairs_checked"] for row in rows), 5)
        self.assertEqual(sum(row["absolute_unit_pairs"] for row in rows), 4)
        self.assertEqual(sum(row["nonunit_pairs"] for row in rows), 1)
        metadata = self.small["metadata"]
        self.assertTrue(metadata["complete_fixed_point_free_terminal_involution"])
        self.assertTrue(metadata["unique_predecessor_and_no_image_merging"])
        self.assertEqual(metadata["area_preserving_pairs_under_conjugation"], 0)
        self.assertFalse(metadata["universal_unit_promoted_transport"])
        self.assertFalse(metadata["saturated_chain_decomposition_constructed"])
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
            changed["metadata"]["complete_fixed_point_free_terminal_involution"] = False
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["conjugated_transport_regression"][2]["unique_images"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["conjugated_transport_regression"][2]["promoted_area_delta_distribution"]["3"] = 0
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["conjugated_transport_regression"][2]["absolute_unit_pairs"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["conjugated_transport_regression"][2]["directed_rows_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["smallest_nonunit_n3"][
                "promoted_cover_area_delta"] = 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["general_nonunit_family"][
                "promoted_area_delta"] = 1
            alterations.append(changed)
            for altered in alterations:
                path.write_text(json.dumps(altered, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path, expected=1, digest="0" * 64)

    def test_committed_independent_normal_optimized_and_hash(self):
        committed = ROOT / "见证/运输/conjugated-transport.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)
        for optimized in (False, True):
            result = self.run_read_only(committed, optimized=optimized, digest=COMMITTED_HASH)
            output = json.loads(result.stdout)
            self.assertEqual(output["paths_checked"], 17576)
            self.assertEqual(output["nonpreserved_terminal_edges_checked"], 8162)
            self.assertEqual(output["unordered_conjugated_pairs_checked"], 4081)
            self.assertEqual(output["absolute_unit_pairs"], 1538)
            self.assertEqual(output["nonunit_pairs"], 2543)
            self.assertTrue(output["complete_fixed_point_free_terminal_involution"])
            self.assertFalse(output["universal_unit_promoted_transport"])
            self.assertFalse(output["natural_area_partner_claimed"])
            self.assertFalse(output["complete_decomposition_claimed"])

    def test_cli_safety_determinism_and_optimized_project_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/transport/conjugated_transport.py", "--max-n", "3"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/transport/conjugated_transport.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/transport/conjugated_transport.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)

    def test_dependency_boundary_and_explicit_exceptions(self):
        imports = {}
        for filename in ("src/typeb/transport/conjugated_transport.py", "测试/只读共轭运输验证.py"):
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
        self.assertLessEqual(imports["src/typeb/transport/conjugated_transport.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "pathlib",
            "typeb.transport.promotion_covers", "typeb.transport.return_defects", "typeb.transport.defect_involution", "typeb.transport.area_transport",
        })
        self.assertLessEqual(imports["测试/只读共轭运输验证.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "math", "pathlib",
        })
        for forbidden in ("typeb.transport.promotion_covers", "typeb.transport.return_defects", "typeb.transport.defect_involution",
                          "typeb.transport.area_transport", "typeb.transport.conjugated_transport"):
            self.assertNotIn(forbidden, imports["测试/只读共轭运输验证.py"])


if __name__ == "__main__":
    unittest.main()
