#!/usr/bin/env python3
"""第 39 轮：单位提升覆盖的精确判据与前驱冲突。"""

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

from typeb.transport import conjugated_transport as ct
from typeb.transport import promotion_covers as pc
from typeb.transport import unit_cover_conflicts as uc


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读单位覆盖冲突验证.py"
COMMITTED_HASH = "3a4dcdd86168bcd6fe427135c1d54b62764a984d243e5afbb177bdb592c65bb0"


class RoundThirtyNineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = uc.build_analysis(3)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0,
                      digest: str | None = None):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        if digest:
            command += ["--sha256", digest]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_direct_blocks_match_conjugated_unit_subset_through_six(self):
        total = good = 0
        for n in range(1, 7):
            path_list = pc.paths(n)
            promotions = {word: pc.promotion_record(word) for word in path_list}
            from_involution = {}
            for word in path_list:
                record = ct.terminal_involution_record(word, promotions)
                if (record is None or record["direction"] != "finite_to_no_return"
                        or abs(record["promoted_cover_area_delta"]) != 1):
                    continue
                parameters = ct.finite_parameters(record["finite_side_cutting_word"], promotions)
                from_involution[word] = (
                    record["promoted_cover_area_delta"],
                    parameters["primitive_dyck_a"],
                    parameters["primitive_dyck_r"],
                    parameters["tail_s"],
                )
            direct = {}
            for record in uc.iter_unit_pair_records(n, promotions):
                direct[record["finite_terminal_word"]] = (
                    record["promoted_area_delta"], record["primitive_dyck_a"],
                    record["primitive_dyck_r"], record["tail_s"],
                )
                self.assertEqual(record["lower_is_cover"], record["upper_is_cover"])
                self.assertEqual(record["good_pair"],
                                 record["kind"] == "positive"
                                 and record["primitive_dyck_a"]
                                 == record["primitive_dyck_r"])
                good += record["good_pair"]
            self.assertEqual(direct, from_involution, n)
            total += len(direct)
        self.assertEqual((total, good), (125, 110))

    def test_direct_word_formulas_and_cover_criterion(self):
        diagonal = uc.unit_pair_record("positive", 1, 1, "NE", "NE", "")
        self.assertEqual((diagonal["finite_promoted"], diagonal["no_return_promoted"]),
                         ("NNEE", "NNEN"))
        self.assertTrue(diagonal["lower_is_cover"] and diagonal["upper_is_cover"])
        off_diagonal = uc.unit_pair_record(
            "positive", 3, 3, "NNENEE", "NNNEEE", "")
        x, y = "NENE", "NNEE"
        self.assertEqual(off_diagonal["finite_promoted"], y + "N" + "NNENEE" + "E")
        self.assertEqual(off_diagonal["no_return_promoted"], x + "N" + "NNNEEE" + "N")
        self.assertFalse(off_diagonal["lower_is_cover"])
        self.assertFalse(off_diagonal["upper_is_cover"])
        negative = uc.unit_pair_record("negative", 2, 1, "NNEE", "NE", "")
        self.assertEqual(negative["promoted_area_delta"], -1)
        self.assertEqual(negative["finite_promoted"].count("N") + 1,
                         negative["no_return_promoted"].count("N"))
        self.assertFalse(negative["lower_is_cover"] or negative["upper_is_cover"])

    def test_high_ne_lemma_canonical_family_and_closed_counts(self):
        for n in range(2, 31):
            record = uc.canonical_maximum_record(n)
            self.assertTrue(record["good_pair"])
            self.assertEqual(record["no_return_terminal_cover"], "N" * (2 * n))
            self.assertEqual(record["no_return_cover_promoted"], "N" * (2 * n))
            self.assertIsNotNone(uc.high_ne_stable_preimage(
                record["no_return_terminal_word"]))
            self.assertIsNone(uc.high_ne_stable_preimage(
                record["no_return_terminal_cover"]))
        expected = [0, 1, 2, 7, 22, 78, 276, 1011, 3734, 13978]
        for n, value in enumerate(expected, 1):
            self.assertEqual(uc.diagonal_unit_pair_count(n), value)
            self.assertEqual(uc.good_cover_edge_count(n), 2 * value)
            self.assertEqual(uc.conflict_target_count(n), max(0, 2 * value - 1))
        uc.verify_closed_formulas(80)

    def test_counts_metadata_and_witness_boundaries(self):
        rows = self.small["unit_conflict_regression"]
        self.assertEqual(sum(row["unit_pairs_checked"] for row in rows), 4)
        self.assertEqual(sum(row["diagonal_positive_unit_pairs"] for row in rows), 3)
        self.assertEqual(sum(row["good_cover_edges"] for row in rows), 6)
        self.assertEqual(sum(row["conflicted_good_targets"] for row in rows), 4)
        self.assertEqual(sum(row["unconflicted_good_targets"] for row in rows), 2)
        self.assertEqual(sum(row["unit_pairs_without_cover"] for row in rows), 1)
        self.assertEqual(sum(row["preserved_cover_edges"] for row in rows), 17)
        metadata = self.small["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["direct_union_is_predecessor_unique"])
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
            changed["metadata"]["direct_union_is_predecessor_unique"] = True
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["unit_conflict_regression"][2]["good_cover_edges"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["unit_conflict_regression"][2]["conflicted_good_targets"] -= 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["unit_conflict_regression"][2][
                "all_N_target_is_unique_unconflicted_target"] = False
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["unit_conflict_regression"][2]["unit_rows_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["minimum_order_two_conflict"][
                "conflicted_target"] = "NNNN"
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["minimum_negative_noncover"][
                "promoted_area_delta"] = 1
            alterations.append(changed)
            for altered in alterations:
                path.write_text(json.dumps(altered, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path, expected=1, digest="0" * 64)

    def test_committed_independent_normal_optimized_and_hash(self):
        committed = ROOT / "见证/运输/unit-cover-conflicts.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)
        for optimized in (False, True):
            result = self.run_read_only(committed, optimized=optimized, digest=COMMITTED_HASH)
            output = json.loads(result.stdout)
            self.assertEqual(output["paths_checked"], 17576)
            self.assertEqual(output["unit_pairs_checked"], 1538)
            self.assertEqual(output["good_cover_edges"], 2794)
            self.assertEqual(output["conflicted_good_targets"], 2787)
            self.assertFalse(output["direct_union_is_predecessor_unique"])
            self.assertFalse(output["natural_area_partner_claimed"])
            self.assertFalse(output["complete_decomposition_claimed"])

    def test_cli_safety_determinism_and_optimized_project_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/transport/unit_cover_conflicts.py", "--max-n", "3"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/transport/unit_cover_conflicts.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/transport/unit_cover_conflicts.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)

    def test_dependency_boundary_and_explicit_exceptions(self):
        imports = {}
        for filename in ("src/typeb/transport/unit_cover_conflicts.py", "测试/只读单位覆盖冲突验证.py"):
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
        self.assertLessEqual(imports["src/typeb/transport/unit_cover_conflicts.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "math",
            "pathlib", "typeb.transport.promotion_covers",
        })
        self.assertLessEqual(imports["测试/只读单位覆盖冲突验证.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "math", "pathlib",
        })
        for forbidden in ("typeb.transport.promotion_covers", "typeb.transport.conjugated_transport", "typeb.transport.unit_cover_conflicts"):
            self.assertNotIn(forbidden, imports["测试/只读单位覆盖冲突验证.py"])


if __name__ == "__main__":
    unittest.main()
