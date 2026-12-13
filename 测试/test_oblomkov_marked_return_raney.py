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

from typeb.transport import oblomkov_marked_return_raney as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-marked-return-raney.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov标记返回与Raney验证.py"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-valley-inverse-rotation.json"
EXPECTED_WITNESS_SHA256 = "f5356088667b581577e2fbbddb73771ca054a756983dafbb168b3f080ebd4548"
EXPECTED_MODULE_SHA256 = "550b8e384601622a7cb2f8d2e6f5323912b226d178036e56ac563198fa8e58b2"
EXPECTED_INDEPENDENT_SHA256 = "19529b525ebb8cddc14eedb4da8c3c687e2a5706f7fb30c752ede2a45d1474e4"
EXPECTED_OLD_WITNESS_SHA256 = "9d0bcc52748c7dcdccb030a9422e55f8f4941275ab2d9e02cfb6707661f12eed"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round228Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_metadata_hashes_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 624139)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/oblomkov_marked_return_raney.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (228, 234))
        for key in ("minimum_marked_rotation_proved", "return_decomposition_and_K_index_proved",
                    "unweighted_marked_identities_proved", "conditional_q_Raney_reduction_proved"):
            self.assertTrue(metadata[key])
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used", "old_formal_witnesses_modified",
                    "github_uploaded", "update_package_created", "full_repository_tests_run",
                    "next_round_started", "natural_area_partner_constructed",
                    "original_problem_solved", "general_marginal_theorem_proved",
                    "U_depth_recurrence_proved", "general_q_Raney_identities_proved",
                    "last_component_weight_preserving_bijection_constructed"):
            self.assertFalse(metadata[key])

    def test_02_alpha_translation_and_primitive_components(self) -> None:
        row = transport.alpha_translation_certificate("1010")
        self.assertEqual((row["alpha"], row["components"], row["rule"]), (3, 2, "c+1"))
        row = transport.alpha_translation_certificate("100101")
        self.assertEqual((row["depth"], row["dyck"], row["alpha"], row["components"]),
                         (1, "101100", 2, 2))
        for n in range(1, 7):
            for word in transport.words(n):
                row = transport.alpha_translation_certificate(word)
                self.assertEqual(row["alpha"], len(transport.minimum_cuts(word)))
                if row["depth"] == 0:
                    self.assertEqual(row["alpha"], row["components"] + 1)
                else:
                    self.assertEqual(row["alpha"], row["components"])

    def test_03_every_minimum_vertex_rotates_to_marked_dyck_vertex(self) -> None:
        for n in range(1, 6):
            for word in transport.words(n):
                row = transport.minimum_marked_certificate(word)
                self.assertEqual(len(row["marks"]), len(transport.minimum_cuts(word)))
                for j, mark in enumerate(row["marks"]):
                    self.assertEqual(mark["j"], j)
                    self.assertEqual(transport.heights(mark["dyck"])[mark["marked"]], row["depth"])
                    self.assertEqual(transport.depth(mark["dyck"]), 0)
                    self.assertEqual(transport.rotate(mark["dyck"], mark["marked"]), word)
        self.assertEqual(transport.marked_size(3, 0), 14)
        self.assertEqual(transport.marked_size(3, 1), 14)

    def test_04_return_factor_legal_cuts_and_K_index(self) -> None:
        row = transport.return_decomposition_certificate("100101")
        self.assertEqual((row["depth"], row["D"], row["components"], row["M"]),
                         (1, "10", 1, 2))
        self.assertEqual([cut["cut"] for cut in row["cuts"]], [0, 2])
        self.assertEqual([cut["K"] for cut in row["cuts"]], [0, 1])
        for n in range(1, 7):
            for word in transport.words(n):
                if transport.depth(word) >= 1:
                    row = transport.return_decomposition_certificate(word)
                    self.assertEqual(transport.depth(row["D"]), 0)
                    self.assertEqual(len(row["cuts"]), row["components"] + 1)
                    self.assertEqual([cut["K"] for cut in row["cuts"]],
                                     list(range(row["components"] + 1)))

    def test_05_arbitrary_order_unweighted_formulas_and_gf_coefficients(self) -> None:
        for m in range(1, 31):
            for d in range(m + 1):
                value = transport.marked_size(m, d)
                self.assertEqual(value, transport.layer_size(m, d) + transport.layer_size(m, d + 1))
                self.assertEqual(value, transport.binomial(2 * m, m + d)
                                 - transport.binomial(2 * m, m + d + 2))
        self.assertEqual([transport.marked_size(3, d) for d in range(4)], [14, 14, 6, 1])
        self.assertEqual([transport.layer_size(3, d) for d in range(4)], [5, 9, 5, 1])

    def test_06_finite_polynomial_candidates_and_branch_rearrangements(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["orders"], list(range(1, 11)))
        self.assertEqual(summary["balanced_words"], 250952)
        self.assertEqual(summary["dyck_words"], 23713)
        self.assertEqual(summary["alpha_marked_records"], 478191)
        self.assertEqual(summary["return_marked_records"], 395693)
        self.assertEqual(summary["dyck_height_vertices"], 478191)
        self.assertEqual(summary["recursive_cells_checked"], 54)
        self.assertEqual(summary["both_q_Raney_candidates_hold_coefficientwise_through_order"], 10)
        for census in self.result["finite_censuses"]:
            for layer in census["layers"]:
                self.assertTrue(layer["alpha_q_Raney_candidate_matches"])
                self.assertEqual(layer["alpha_marked_polynomial"], layer["target_Q_d_plus_Q_d1"])
                self.assertEqual(layer["alpha_marks"], layer["unweighted_marked_formula"])
                self.assertEqual(layer["dyck_height_vertices"], layer["unweighted_marked_formula"])
                if layer["depth"] >= 1:
                    self.assertTrue(layer["return_q_Raney_candidate_matches"])
                    self.assertEqual(layer["return_marked_polynomial"], layer["target_Q_d_plus_Q_d1"])
                    self.assertEqual(layer["return_marks"], layer["unweighted_marked_formula"])
        for row in self.result["finite_branch_rearrangements"]:
            self.assertTrue(row["candidate_A_matches"])
            self.assertTrue(row["candidate_B_matches"])

    def test_07_failed_embedding_is_not_promoted_and_general_problem_is_open(self) -> None:
        row = self.result["failed_embedding_counterexample"]
        self.assertEqual((row["source"], row["dyck"], row["image_dyck"], row["image"]),
                         ("100101", "110010", "111000", "100011"))
        self.assertEqual((row["source_U"], row["image_U"], row["actual_U_delta"],
                          row["required_U_delta"]), (5, 5, 0, 1))
        self.assertEqual(transport.depth(row["image"]), 2)
        self.assertTrue(self.result["evidence_summary"]["finite_computation_is_not_general_proof"])
        self.assertTrue(self.result["evidence_summary"]["target_two_step_recurrence_remains_unproved"])
        self.assertIn("only verified through order 10", self.result["scope_boundary"])
        self.assertIn("original problem remain unresolved", self.result["scope_boundary"])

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
            changed["metadata"]["general_q_Raney_identities_proved"] = True
            target.write_bytes(transport.canonical_bytes(changed))
            with mock.patch.object(transport, "build_analysis", return_value=self.rebuilt):
                with self.assertRaises(transport.VerificationError):
                    transport.verify_witness(target)
        main_source = (ROOT / "src/typeb/transport/oblomkov_marked_return_raney.py").read_text()
        independent_source = INDEPENDENT.read_text()
        self.assertNotIn("load_targets", main_source)
        self.assertNotIn("milp", main_source)
        self.assertNotIn("from typeb", independent_source)
        document = (ROOT / "文档/定理/Oblomkov标记返回与qRaney归约.md").read_text()
        for phrase in ("定理234.4", "候选234.A", r"一般 \(x\) 仍是未决问题",
                       r"不保持 \(U+j\)", "不自动开始第229轮", "不集中执行全仓测试"):
            self.assertIn(phrase, document)

    def test_10_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 228)
        self.assertEqual(len(registry["claims"]), 159)
        self.assertEqual([row["id"] for row in registry["claims"][-5:]],
                         ["T441", "T442", "T443", "T444", "T445"])
        for claim in registry["claims"][-5:]:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        self.assertTrue(next(row for row in registry["claims"] if row["id"] == "T444")["conditional_target"])
        old = next(row for row in registry["claims"] if row["id"] == "T440")
        self.assertEqual(old["witnesses"][0]["sha256"], EXPECTED_OLD_WITNESS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计459条", readme)
        self.assertIn("第228轮", readme)


if __name__ == "__main__":
    unittest.main()
