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

from typeb.transport import oblomkov_codepth_two_raney as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-two-raney.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov余深度二Raney验证.py"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-one-raney.json"
OLDER_WITNESS = ROOT / "见证" / "运输" / "oblomkov-primitive-cycle-raney.json"
EXPECTED_WITNESS_SHA256 = "59683fdcc823dc0f8c5ecb612875b03ff5ba89b5d5aff08f37a09b38ace4d965"
EXPECTED_MODULE_SHA256 = "6d6fc27bf60212c7865d7430c9193fb009f09d29c2dae8bde3c5088f726ea51f"
EXPECTED_INDEPENDENT_SHA256 = "0728d9ad325a0ca4ebf48fda97cf10ebfb6fc4c83d418b736c730b6714976922"
EXPECTED_OLD_WITNESS_SHA256 = "e94cf4322838a66b915c554ff83d3efcfae4cac1fc76d580f9551bebc20fb05a"
EXPECTED_OLDER_WITNESS_SHA256 = "0ad162dc79b950444ec4c63e92e7c9b10bebb7cd1a1681efcb5dbb8af2898b06"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round231Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_hashes_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 1603949)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/oblomkov_codepth_two_raney.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_WITNESS_SHA256)
        self.assertEqual(sha256(OLDER_WITNESS), EXPECTED_OLDER_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (231, 237))
        for key in ("codepth_two_classification_and_U_proved",
                    "alpha_q_Raney_codepth_two_proved",
                    "return_q_Raney_codepth_two_proved"):
            self.assertTrue(metadata[key])
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used", "old_formal_witnesses_modified",
                    "github_uploaded", "update_package_created", "full_repository_tests_run",
                    "next_round_started", "natural_area_partner_constructed",
                    "original_problem_solved", "general_marginal_theorem_proved",
                    "U_depth_recurrence_proved", "general_q_Raney_identities_proved",
                    "general_depth_primitive_cycle_proved",
                    "symmetric_trapezoid_conjecture_proved"):
            self.assertFalse(metadata[key])

    def test_02_insertion_formulas_and_closed_layer(self) -> None:
        for d in range(21):
            certificate = transport.explicit_certificate(d + 2)
            self.assertEqual(certificate["word_count"], (d + 2) * (2 * d + 1))
            self.assertEqual(certificate["Q_d"], certificate["closed_Q_d"])
            for row in certificate["words"]:
                expected = transport.single_increment(d, row["i"], row["block"]) \
                    if row["family"] == "single" else transport.double_increment(d, row["i"], row["j"])
                self.assertEqual(row["U"], d * d + expected)

    def test_03_both_codepth_two_q_Raney_identities(self) -> None:
        self.assertEqual(len(self.result["explicit_certificates"]), 19)
        for certificate in self.result["explicit_certificates"]:
            target = certificate["target_Q_d_plus_Q_next"]
            self.assertEqual(certificate["alpha_marked"], target)
            self.assertTrue(certificate["alpha_candidate_proved_at_codepth_two"])
            if certificate["m"] >= 3:
                self.assertEqual(certificate["return_marked"], target)
                self.assertTrue(certificate["return_candidate_proved_at_codepth_two"])
            else:
                self.assertIsNone(certificate["return_marked"])

    def test_04_exhaustive_census_is_only_no_omission_check(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["explicit_codepth_two_words"], 5111)
        self.assertEqual(summary["exhaustive_orders"], list(range(2, 10)))
        self.assertEqual(summary["exhaustive_balanced_words"], 66194)
        self.assertEqual(summary["exhaustive_codepth_two_words"], 436)
        self.assertEqual(summary["exhaustive_codepth_one_words"], 80)
        self.assertFalse(summary["arbitrary_order_theorem_depends_on_finite_census"])
        for census in self.result["exhaustive_censuses"]:
            self.assertTrue(census["word_set_matches"])
            self.assertTrue(census["Q_matches"])
            self.assertTrue(census["next_Q_matches"])
            self.assertEqual(census["codepth_two_words"],
                             census["m"] * (2 * census["m"] - 3))

    def test_05_symmetric_trapezoid_fit_is_formally_rejected(self) -> None:
        row = self.result["rejected_symmetric_trapezoid"]
        self.assertEqual(row["actual_coefficients"], [1, 2, 2, 2, 1, 1])
        self.assertEqual(row["rejected_coefficients"], [1, 2, 2, 2, 2, 1])
        self.assertEqual((row["actual_total"], row["rejected_total"]), (9, 10))
        self.assertEqual(transport.rejected_symmetric_formula(3), row["rejected_coefficients"])

    def test_06_independent_ordinary_and_optimized_readonly_replay(self) -> None:
        env = dict(os.environ, PYTHONPATH="src", PYTHONDONTWRITEBYTECODE="1")
        outputs = []
        for optimized in (False, True):
            command = [sys.executable] + (["-O"] if optimized else []) + [str(INDEPENDENT)]
            outputs.append(subprocess.check_output(command, cwd=ROOT, env=env))
        self.assertEqual(outputs, [self.raw, self.raw])

    def test_07_overwrite_tamper_source_and_document_boundaries(self) -> None:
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
        main_source = (ROOT / "src/typeb/transport/oblomkov_codepth_two_raney.py").read_text()
        independent_source = INDEPENDENT.read_text()
        self.assertNotIn("load_targets", main_source)
        self.assertNotIn("milp", main_source)
        self.assertNotIn("from typeb", independent_source)
        document = (ROOT / "文档/定理/Oblomkov余深度二Raney闭包.md").read_text()
        for phrase in ("定理237.1", "定理237.2", "定理237.3", "候选234.A",
                       "候选234.B", "不是**对称梯形", "不自动开始第232轮",
                       "不集中执行全仓测试"):
            self.assertIn(phrase, document)

    def test_08_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 231)
        self.assertEqual(len(registry["claims"]), 169)
        self.assertEqual([row["id"] for row in registry["claims"][-3:]],
                         ["T453", "T454", "T455"])
        for claim in registry["claims"][-3:]:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        self.assertFalse(next(row for row in registry["claims"] if row["id"] == "T455")["arbitrary_order"])
        old = next(row for row in registry["claims"] if row["id"] == "T452")
        self.assertEqual(old["witnesses"][0]["sha256"], EXPECTED_OLD_WITNESS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计469条", readme)
        self.assertIn("第231轮", readme)


if __name__ == "__main__":
    unittest.main()
