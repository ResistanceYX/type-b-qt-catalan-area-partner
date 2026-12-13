#!/usr/bin/env python3
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import yaml

from typeb.transport import oblomkov_valley_inverse_rotation as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-valley-inverse-rotation.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov最低谷逆像与旋转验证.py"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-valley-lowest-terms.json"
EXPECTED_WITNESS_SHA256 = "9d0bcc52748c7dcdccb030a9422e55f8f4941275ab2d9e02cfb6707661f12eed"
EXPECTED_MODULE_SHA256 = "dc13cd1195cbbc996214b9ad4d20694433c4372ad3e1b7506b57678f957212ed"
EXPECTED_INDEPENDENT_SHA256 = "c0adfe2234b4b0c525a86fbfa4cccb7e914bbddde3772943afd6bfb45b4961f9"
EXPECTED_OLD_WITNESS_SHA256 = "c343a5e5e848b429aa80417be3fdc4184580f9394039daa140d3a051763f7850"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round227Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_metadata_hashes_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 41915)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/oblomkov_valley_inverse_rotation.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (227, 233))
        for key in ("inverse_first_valley_classification_proved",
                    "refined_deletion_recurrence_proved",
                    "marked_dyck_rotation_bijection_proved", "rotation_U_formula_proved"):
            self.assertTrue(metadata[key])
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used", "old_formal_witnesses_modified",
                    "github_uploaded", "update_package_created", "full_repository_tests_run",
                    "next_round_started", "natural_area_partner_constructed",
                    "original_problem_solved", "general_marginal_theorem_proved",
                    "U_depth_recurrence_proved", "all_orders_direct_branch_pairing_disproved"):
            self.assertFalse(metadata[key])

    def test_02_all_parent_10_cuts_and_same_depth_legality(self) -> None:
        rows = self.result["exact_examples"]["parent_10_all_cuts"]
        self.assertEqual([row["image"] for row in rows], ["0110", "1010", "1001"])
        self.assertEqual([row["kind"] for row in rows], ["parent_drop", None, "parent_drop"])
        self.assertEqual([row["crossings"] for row in rows], [0, 1, 1])
        self.assertEqual([row["U_delta"] for row in rows], [1, 1, 2])
        same = transport.inverse_insertion_certificate("01", 0)
        self.assertEqual((same["image"], same["kind"], same["depth"],
                          same["minimum_coordinate_count"], same["next_level_before"],
                          same["U_delta"]), ("0101", "parent_same", 1, 1, 0, 2))
        self.assertTrue(same["inverse_of_first_valley"])
        after_old_minimum = transport.inverse_insertion_certificate("01", 2)
        self.assertEqual(after_old_minimum["image"], "0101")
        self.assertFalse(after_old_minimum["inverse_of_first_valley"])
        self.assertIsNone(after_old_minimum["kind"])

    def test_03_inverse_drop_index_and_f_branch(self) -> None:
        parent = "10"
        self.assertEqual(transport.minimum_cuts(parent), (0, 2))
        for j, cut in enumerate((0, 2)):
            row = transport.inverse_insertion_certificate(parent, cut)
            self.assertEqual(row["j"], j)
            self.assertEqual(row["crossings"], j)
            self.assertEqual(row["U_delta"], 1 + j)
        self.assertEqual(transport.same_depth_cuts("01"), (0,))
        self.assertEqual(transport.same_depth_cuts("10"), ())

    def test_04_marked_dyck_rotation_coordinates_and_weight(self) -> None:
        row = transport.marked_dyck_certificate("1001")
        self.assertEqual((row["dyck"], row["cut"], row["depth"]), ("1100", 1, 1))
        self.assertEqual((row["dyck_U"], row["word_U"], row["U_delta"]), (0, 2, 2))
        self.assertEqual((row["cross_delta"], row["low_count"], row["low_sum"]), (1, 1, -1))
        self.assertEqual(row["level_cross_delta"], 1)
        self.assertEqual(transport.rotate(row["dyck"], row["cut"]), "1001")
        self.assertEqual(transport.b_values("1001"), (1, 0))
        for dyck in transport.words(4):
            if transport.depth(dyck) == 0:
                for cut in transport.marked_cuts(dyck):
                    word = transport.rotate(dyck, cut)
                    reverse = transport.marked_dyck_certificate(word)
                    self.assertEqual((reverse["dyck"], reverse["cut"]), (dyck, cut))

    def test_05_finite_census_totals_and_refined_layers(self) -> None:
        rows = self.result["finite_censuses"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 10)))
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["balanced_words"], 66196)
        self.assertEqual(summary["depth_layers"], 54)
        self.assertEqual(summary["positive_depth_words"], 59279)
        self.assertEqual(summary["all_parent_insertion_cuts"], 285861)
        self.assertEqual(summary["inverse_insertions"], 59279)
        self.assertEqual(summary["marked_dyck_vertices"], 59279)
        self.assertEqual(summary["F_branch_words"], 17577)
        self.assertEqual(summary["extra_A_words"], 15521)
        for row in rows:
            self.assertEqual(row["inverse_drop_insertions"] + row["inverse_same_insertions"],
                             row["positive_depth_words"])
            self.assertEqual(row["marked_dyck_vertices"], row["positive_depth_words"])
            for layer in row["layers"]:
                self.assertEqual(layer["A_words"] + layer["B_words"], layer["words"])
                self.assertEqual(layer["A_words"] - layer["F_words"], layer["extra_A_words"])

    def test_06_direct_pairing_is_only_a_finite_obstruction(self) -> None:
        row = self.result["direct_branch_pairing_finite_obstruction"]
        self.assertEqual((row["cells"], row["nontrivial_cells"],
                          row["failed_nontrivial_cells"], row["trivial_full_depth_matches"]),
                         (27, 21, 21, 6))
        self.assertEqual(row["smallest_example"]["actual_A"], [[1, 1], [2, 1]])
        self.assertEqual(row["smallest_example"]["guessed_A"], [[1, 1]])
        self.assertEqual(row["smallest_example"]["actual_B"], [[3, 1]])
        self.assertEqual(row["smallest_example"]["guessed_B"], [[2, 1], [3, 1]])
        self.assertIn("does not reject the actual total recurrence", row["boundary"])

    def test_07_exact_examples_and_unsolved_boundary(self) -> None:
        example = self.result["exact_examples"]["rotation_1001"]
        self.assertEqual(example["dyck"], "1100")
        self.assertTrue(self.result["evidence_summary"]["target_two_step_recurrence_remains_unproved"])
        self.assertTrue(self.result["evidence_summary"]["general_marginal_remains_unresolved"])
        self.assertIn("simple four-branch", self.result["scope_boundary"])
        self.assertIn("Finite pairing failures do not disprove", self.result["scope_boundary"])

    def test_08_independent_ordinary_and_optimized_readonly_replay(self) -> None:
        env = dict(os.environ, PYTHONPATH="src", PYTHONDONTWRITEBYTECODE="1")
        outputs = []
        for optimized in (False, True):
            command = [sys.executable] + (["-O"] if optimized else []) + [str(INDEPENDENT)]
            outputs.append(subprocess.check_output(command, cwd=ROOT, env=env))
        self.assertEqual(outputs, [self.raw, self.raw])

    def test_09_overwrite_tamper_source_and_document_boundaries(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "witness.json"
            transport.write_new(self.result, target)
            self.assertEqual(target.read_bytes(), self.raw)
            with self.assertRaises(transport.VerificationError):
                transport.write_new(self.result, target)
            changed = json.loads(self.raw)
            changed["metadata"]["U_depth_recurrence_proved"] = True
            target.write_bytes(transport.canonical_bytes(changed))
            with mock.patch.object(transport, "build_analysis", return_value=self.rebuilt):
                with self.assertRaises(transport.VerificationError):
                    transport.verify_witness(target)
        main_source = (ROOT / "src/typeb/transport/oblomkov_valley_inverse_rotation.py").read_text()
        independent_source = INDEPENDENT.read_text()
        self.assertNotIn("load_targets", main_source)
        self.assertNotIn("milp", main_source)
        self.assertNotIn("from typeb", independent_source)
        document = (ROOT / "文档/定理/Oblomkov最低谷逆像与标记Dyck旋转.md").read_text()
        for phrase in ("定理233.4", "完整的实际删除递归", "目标四支递归、一般阶边际和原问题仍未解决",
                       "不自动开始第228轮", "不集中执行全仓测试"):
            self.assertIn(phrase, document)

    def test_10_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 228)
        self.assertEqual(len(registry["claims"]), 159)
        self.assertEqual([row["id"] for row in registry["claims"][-5:]],
                         ["T441", "T442", "T443", "T444", "T445"])
        historical = [row for row in registry["claims"]
                      if row["id"] in {"T435", "T436", "T437", "T438", "T439", "T440"}]
        self.assertEqual(len(historical), 6)
        for claim in historical:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        old = next(row for row in registry["claims"] if row["id"] == "T434")
        self.assertEqual(old["witnesses"][0]["sha256"], EXPECTED_OLD_WITNESS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计459条", readme)
        self.assertIn("第228轮", readme)


if __name__ == "__main__":
    unittest.main()
