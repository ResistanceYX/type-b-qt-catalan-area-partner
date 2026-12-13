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

from typeb.transport import oblomkov_codepth_one_raney as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-one-raney.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov余深度一Raney验证.py"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-primitive-cycle-raney.json"
EXPECTED_WITNESS_SHA256 = "e94cf4322838a66b915c554ff83d3efcfae4cac1fc76d580f9551bebc20fb05a"
EXPECTED_MODULE_SHA256 = "367b3265d092a99cdb33225701f5fc1a1a9a4d959e3d67d15743c75ffbc357e1"
EXPECTED_INDEPENDENT_SHA256 = "dc4c954cba5732b826f8b20546c5edc0c9e5e982f04743b50a70ff78ab128221"
EXPECTED_OLD_WITNESS_SHA256 = "0ad162dc79b950444ec4c63e92e7c9b10bebb7cd1a1681efcb5dbb8af2898b06"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round230Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_hashes_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 2224128)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/oblomkov_codepth_one_raney.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (230, 236))
        for key in ("codepth_one_classification_and_U_proved",
                    "alpha_q_Raney_codepth_one_proved",
                    "return_q_Raney_codepth_one_proved"):
            self.assertTrue(metadata[key])
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used", "old_formal_witnesses_modified",
                    "github_uploaded", "update_package_created", "full_repository_tests_run",
                    "next_round_started", "natural_area_partner_constructed",
                    "original_problem_solved", "general_marginal_theorem_proved",
                    "U_depth_recurrence_proved", "general_q_Raney_identities_proved",
                    "general_depth_primitive_cycle_proved"):
            self.assertFalse(metadata[key])

    def test_02_explicit_classification_and_U_formulas(self) -> None:
        for m in range(1, 21):
            rows = transport.explicit_rows(m)
            self.assertEqual(len(rows), 2 * m - 1)
            self.assertEqual(len({row["word"] for row in rows}), 2 * m - 1)
            certificate = transport.explicit_certificate(m)
            self.assertEqual(certificate["Q_d"], certificate["closed_Q_d"])
            self.assertEqual(certificate["Q_maximum"], [[m * m, 1]])
            for row in certificate["words"]:
                self.assertEqual(transport.depth(row["word"]), m - 1)
                self.assertEqual(row["U"], next(
                    source["expected_U"] for source in rows
                    if source["word"] == row["word"]))

    def test_03_both_codepth_one_q_Raney_identities(self) -> None:
        self.assertEqual(len(self.result["explicit_certificates"]), 64)
        for certificate in self.result["explicit_certificates"]:
            target = certificate["target_Q_d_plus_Q_maximum"]
            self.assertEqual(certificate["alpha_marked"], target)
            self.assertTrue(certificate["alpha_candidate_proved_at_codepth_one"])
            if certificate["m"] >= 2:
                self.assertEqual(certificate["return_marked"], target)
                self.assertTrue(certificate["return_candidate_proved_at_codepth_one"])
            else:
                self.assertIsNone(certificate["return_marked"])

    def test_04_exhaustive_census_is_only_no_omission_check(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["explicit_codepth_one_words"], 4096)
        self.assertEqual(summary["exhaustive_orders"], list(range(1, 10)))
        self.assertEqual(summary["exhaustive_balanced_words"], 66196)
        self.assertEqual(summary["exhaustive_codepth_one_words"], 81)
        self.assertFalse(summary["arbitrary_order_theorem_depends_on_finite_census"])
        for census in self.result["exhaustive_censuses"]:
            self.assertTrue(census["word_set_matches"])
            self.assertTrue(census["Q_matches"])
            self.assertEqual(census["codepth_one_words"], 2 * census["m"] - 1)

    def test_05_naive_full_wrap_counterexample_is_preserved(self) -> None:
        row = self.result["rejected_full_wrap_counterexample"]
        self.assertEqual((row["source"], row["image"]), ("0101", "1001"))
        self.assertEqual((row["source_depth"], row["image_depth"],
                          row["required_image_depth"]), (1, 1, 2))
        self.assertEqual((row["source_U"], row["image_U"],
                          row["actual_U_delta"], row["required_U_delta"]),
                         (3, 2, -1, 1))
        self.assertEqual(transport.rejected_full_wrap("0101"), "1001")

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
        main_source = (ROOT / "src/typeb/transport/oblomkov_codepth_one_raney.py").read_text()
        independent_source = INDEPENDENT.read_text()
        self.assertNotIn("load_targets", main_source)
        self.assertNotIn("milp", main_source)
        self.assertNotIn("from typeb", independent_source)
        document = (ROOT / "文档/定理/Oblomkov余深度一Raney闭包.md").read_text()
        for phrase in ("定理236.1", "定理236.2", "定理236.3", "候选234.A",
                       "候选234.B", "0101\\longmapsto1001", "不自动开始第231轮",
                       "不集中执行全仓测试"):
            self.assertIn(phrase, document)

    def test_08_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 230)
        self.assertEqual(len(registry["claims"]), 166)
        self.assertEqual([row["id"] for row in registry["claims"][-3:]],
                         ["T450", "T451", "T452"])
        for claim in registry["claims"][-3:]:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        self.assertFalse(next(row for row in registry["claims"] if row["id"] == "T452")["arbitrary_order"])
        old = next(row for row in registry["claims"] if row["id"] == "T449")
        self.assertEqual(old["witnesses"][0]["sha256"], EXPECTED_OLD_WITNESS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计466条", readme)
        self.assertIn("第230轮", readme)


if __name__ == "__main__":
    unittest.main()
