#!/usr/bin/env python3
"""第 40 轮：增广提升覆盖的孤立顶与秩对称障碍。"""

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

from typeb.transport import augmented_cover_obstruction as ao
from typeb.transport import promotion_covers as pc


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读增广覆盖障碍验证.py"
COMMITTED_HASH = "b1eda3a67d34bf595d9c7be712c13098429748c3f4dfee72c0101f2aca36983f"


class RoundFortyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = ao.build_analysis(3)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0,
                      digest: str | None = None):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        if digest:
            command += ["--sha256", digest]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_isolated_family_complete_local_classification_through_eighty(self):
        for n in range(3, 81):
            record = ao.candidate_record(n)
            self.assertEqual(record["original_word"], "NNEE" + "N" * (2 * n - 4))
            self.assertEqual(record["promoted_word"], "NE" + "N" * (2 * n - 3) + "E")
            self.assertEqual(record["promoted_area"], n * (n - 2))
            self.assertEqual(record["twice_area_minus_maximum_rank"], n * (n - 4))
            self.assertEqual(record["original_cover_predecessors_checked"], 2)
            self.assertEqual(record["original_cover_successors_checked"], 1)
            self.assertEqual(record["valley_predecessor_kind"],
                             "first_return_cutting_valley")
            self.assertEqual(record["terminal_predecessor_kind"], "nonpreserved_terminal")
            self.assertEqual(record["valley_successor_kind"],
                             "first_return_cutting_valley")
            self.assertEqual(record["good_original_source_roles"], [])
            self.assertFalse(record["good_original_target_possible"])
            self.assertEqual(record["is_central_rank"], n == 4)
            self.assertEqual(record[
                "off_center_isolation_obstructs_rank_symmetric_decomposition"], n != 4)
        self.assertEqual(ao.candidate_record(3)["valley_successor"], "NNENEN")

    def test_preserved_collision_family_and_actual_promoted_degrees(self):
        for n in range(3, 81):
            record = ao.collision_record(n)
            self.assertEqual(record["first_kind"], "stable_valley")
            self.assertEqual(record["second_kind"], "stable_valley")
            self.assertTrue(record["distinct_promoted_predecessors"])
        for n in range(3, 7):
            paths = pc.paths(n)
            promotions = {word: pc.promotion_record(word) for word in paths}
            targets, _ = ao.uc.preserved_cover_graph(paths, promotions)
            record = ao.collision_record(n, promotions)
            self.assertGreaterEqual(len(targets[record["promoted_target"]]), 2)
            self.assertIn(record["first_promoted_predecessor"],
                          targets[record["promoted_target"]])
            self.assertIn(record["second_promoted_predecessor"],
                          targets[record["promoted_target"]])

    def test_good_source_parser_matches_direct_diagonal_enumeration(self):
        for n in range(1, 7):
            paths = pc.paths(n)
            promotions = {word: pc.promotion_record(word) for word in paths}
            expected = {}
            for record in ao.iter_good_pair_records(n, promotions):
                expected[record["finite_terminal_word"]] = ["lower"]
                expected[record["finite_terminal_cover"]] = ["upper"]
            actual = {}
            for word in paths:
                roles = ao.good_original_source_roles(word)
                if roles:
                    actual[word] = roles
            self.assertEqual(actual, expected, n)
            for record in ao.iter_good_pair_records(n, promotions):
                self.assertIsNone(pc.first_return(record["no_return_terminal_word"]))
                self.assertIsNone(pc.first_return(record["no_return_terminal_cover"]))

    def test_counts_metadata_and_precise_obstruction_boundary(self):
        rows = self.small["augmented_cover_regression"]
        self.assertEqual(sum(row["paths_checked"] for row in rows), 28)
        self.assertEqual(sum(row["preserved_cover_edges"] for row in rows), 17)
        self.assertEqual(sum(row["good_cover_edges"] for row in rows), 6)
        self.assertEqual(sum(row["augmented_cover_edges"] for row in rows), 23)
        self.assertEqual(rows[2]["augmented_isolated_vertices"], 2)
        self.assertEqual(rows[2]["augmented_off_center_isolated_vertices"], 2)
        self.assertEqual(rows[2]["preserved_multi_predecessor_targets"], 2)
        metadata = self.small["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertTrue(metadata["restricted_to_preserved_plus_good_edges"])
        self.assertTrue(metadata["additional_nonunit_or_other_nonpreserved_edges_not_excluded"])
        self.assertTrue(metadata["positive_rank_chain_starts_are_allowed_in_general"])
        self.assertTrue(metadata["missing_predecessor_alone_does_not_obstruct_chain_decomposition"])
        self.assertFalse(metadata["finite_isolated_counts_are_general_classification"])
        self.assertEqual(metadata["new_chains_added_to_official_family"], 0)
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])

    def test_small_independent_verification_and_tampering(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "small.json"
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            for optimized in (False, True):
                self.run_read_only(path, optimized=optimized, digest=digest)
            alterations = []
            changed = copy.deepcopy(self.small)
            changed["metadata"]["restricted_to_preserved_plus_good_edges"] = False
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["augmented_cover_regression"][2]["explicit_candidate"][
                "promoted_area"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["augmented_cover_regression"][2]["augmented_isolated_vertices"] -= 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["augmented_cover_regression"][2]["explicit_preserved_collision"][
                "first_kind"] = "first_return_cutting_valley"
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["augmented_cover_regression"][2][
                "augmented_isolated_rows_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["central_isolation_at_order_four"][
                "is_central_rank"] = False
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["minimum_off_center_isolation"][
                "good_original_target_possible"] = True
            alterations.append(changed)
            for altered in alterations:
                path.write_text(json.dumps(altered, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path, expected=1, digest="0" * 64)

    def test_committed_independent_normal_optimized_and_hash(self):
        committed = ROOT / "见证/运输/augmented-cover-obstruction.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)
        for optimized in (False, True):
            result = self.run_read_only(committed, optimized=optimized, digest=COMMITTED_HASH)
            output = json.loads(result.stdout)
            self.assertEqual(output["paths_checked"], 17576)
            self.assertEqual(output["preserved_cover_edges"], 50747)
            self.assertEqual(output["good_cover_edges"], 2794)
            self.assertEqual(output["augmented_cover_edges"], 53541)
            self.assertEqual(output["finite_isolated_vertices"], 7)
            self.assertEqual(output["finite_off_center_isolated_vertices"], 6)
            self.assertTrue(output["restricted_edge_set_obstruction_only"])
            self.assertFalse(output["natural_area_partner_claimed"])
            self.assertFalse(output["complete_decomposition_claimed"])

    def test_cli_safety_determinism_and_optimized_project_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/transport/augmented_cover_obstruction.py", "--max-n", "3"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/transport/augmented_cover_obstruction.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/transport/augmented_cover_obstruction.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)

    def test_dependency_boundary_and_explicit_exceptions(self):
        imports = {}
        for filename in ("src/typeb/transport/augmented_cover_obstruction.py", "测试/只读增广覆盖障碍验证.py"):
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
        self.assertLessEqual(imports["src/typeb/transport/augmented_cover_obstruction.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "pathlib",
            "typeb.transport.promotion_covers", "typeb.transport.unit_cover_conflicts",
        })
        self.assertLessEqual(imports["测试/只读增广覆盖障碍验证.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "math", "pathlib",
        })
        for forbidden in ("typeb.transport.promotion_covers", "typeb.transport.unit_cover_conflicts",
                          "typeb.transport.augmented_cover_obstruction"):
            self.assertNotIn(forbidden, imports["测试/只读增广覆盖障碍验证.py"])


if __name__ == "__main__":
    unittest.main()
