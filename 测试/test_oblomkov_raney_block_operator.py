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

from typeb.transport import oblomkov_raney_block_operator as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-block-operator.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov一般Raney块算子验证.py"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-two-raney.json"
OLDER_WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-one-raney.json"
EXPECTED_WITNESS_SHA256 = "7af2f6f18e23c461347c53b83ddff8efb84cc4aa0b755aae07bc310b57f95cb1"
EXPECTED_MODULE_SHA256 = "116cb537cf4b7c9d978c5a54f112c9afaf49a4b7471230bfb12eb22dc8861321"
EXPECTED_INDEPENDENT_SHA256 = "cd45921633e703dcfcd3f7b827e76639ababa78c4bc138ff503ff3da84786d4b"
EXPECTED_OLD_WITNESS_SHA256 = "59683fdcc823dc0f8c5ecb612875b03ff5ba89b5d5aff08f37a09b38ace4d965"
EXPECTED_OLDER_WITNESS_SHA256 = "e94cf4322838a66b915c554ff83d3efcfae4cac1fc76d580f9551bebc20fb05a"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round232Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_hashes_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 1466539)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/oblomkov_raney_block_operator.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_WITNESS_SHA256)
        self.assertEqual(sha256(OLDER_WITNESS), EXPECTED_OLDER_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (232, 238))
        for key in ("general_raney_block_U_operator_proved",
                    "return_factor_localization_proved",
                    "q_Raney_configuration_reformulation_proved"):
            self.assertTrue(metadata[key])
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used", "old_formal_witnesses_modified",
                    "github_uploaded", "update_package_created", "full_repository_tests_run",
                    "next_round_started", "natural_area_partner_constructed",
                    "original_problem_solved", "general_marginal_theorem_proved",
                    "U_depth_recurrence_proved", "codepth_three_layer_proved",
                    "codepth_three_q_Raney_identities_proved",
                    "general_q_Raney_identities_proved"):
            self.assertFalse(metadata[key])

    def test_02_general_coordinate_and_U_operator(self) -> None:
        self.assertEqual(len(self.result["operator_censuses"]), 7)
        for census in self.result["operator_censuses"]:
            self.assertTrue(census["U_operator_matches"])
            self.assertTrue(census["marker_localization_matches"])
        for d in range(7):
            for i in range(2 * d + 1):
                expected = -i if i <= d else i - 2 * d
                self.assertEqual(transport.coordinate_shift(d, i), expected)
        factors = ("10", "", "10")
        self.assertEqual(transport.configuration_U(1, factors), 3)
        self.assertEqual(transport.inserted_coordinates(1, 2, "10"), (1,))

    def test_03_marker_localization_and_finite_codepth_three_matches(self) -> None:
        self.assertEqual(len(self.result["explicit_codepth_three_certificates"]), 10)
        for certificate in self.result["explicit_codepth_three_certificates"]:
            target = certificate["target_Q_d_plus_Q_next"]
            self.assertEqual(certificate["alpha_marked"], target)
            self.assertTrue(certificate["alpha_candidate_finite_match"])
            self.assertFalse(certificate["codepth_three_theorem_claimed"])
            if certificate["m"] >= 4:
                self.assertEqual(certificate["return_marked"], target)
                self.assertTrue(certificate["return_candidate_finite_match"])
            else:
                self.assertIsNone(certificate["return_marked"])

    def test_04_exhaustive_census_is_only_no_omission_check(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["operator_single_configurations"], 441)
        self.assertEqual(summary["operator_pair_configurations"], 4466)
        self.assertEqual(summary["operator_return_checks"], 4898)
        self.assertEqual(summary["explicit_codepth_three_words"], 5645)
        self.assertEqual(summary["exhaustive_balanced_words"], 66188)
        self.assertEqual(summary["exhaustive_codepth_three_words"], 1638)
        self.assertEqual(summary["exhaustive_codepth_two_words"], 434)
        self.assertTrue(summary["codepth_three_matches_are_finite_only"])
        self.assertFalse(summary["arbitrary_order_theorem_depends_on_finite_census"])
        for census in self.result["exhaustive_censuses"]:
            self.assertTrue(census["word_set_matches"])
            self.assertTrue(census["Q_matches"])
            self.assertTrue(census["next_Q_matches"])

    def test_05_wrong_suffix_shift_is_preserved_as_counterexample(self) -> None:
        row = self.result["rejected_suffix_coordinate_shift"]
        self.assertEqual(row["word"], "100110")
        self.assertEqual((row["wrong_coordinate"], row["correct_coordinate"]), (2, 1))
        self.assertEqual(row["correct_U"], 3)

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
            changed["metadata"]["codepth_three_q_Raney_identities_proved"] = True
            target.write_bytes(transport.canonical_bytes(changed))
            with mock.patch.object(transport, "build_analysis", return_value=self.rebuilt):
                with self.assertRaises(transport.VerificationError):
                    transport.verify_witness(target)
        main_source = (ROOT / "src/typeb/transport/oblomkov_raney_block_operator.py").read_text()
        independent_source = INDEPENDENT.read_text()
        self.assertNotIn("load_targets", main_source)
        self.assertNotIn("milp", main_source)
        self.assertNotIn("from typeb", independent_source)
        document = (ROOT / "文档/定理/Oblomkov一般Raney块算子.md").read_text()
        for phrase in ("定理238.1", "定理238.2", "定理238.3", "不是**两条一般恒等式的证明",
                       "不自动开始第233轮", "不集中执行全仓测试"):
            self.assertIn(phrase, document)

    def test_08_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 232)
        self.assertEqual(len(registry["claims"]), 172)
        self.assertEqual([row["id"] for row in registry["claims"][-3:]],
                         ["T456", "T457", "T458"])
        for claim in registry["claims"][-3:]:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        self.assertFalse(next(row for row in registry["claims"] if row["id"] == "T458")["arbitrary_order"])
        old = next(row for row in registry["claims"] if row["id"] == "T455")
        self.assertEqual(old["witnesses"][0]["sha256"], EXPECTED_OLD_WITNESS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计472条", readme)
        self.assertIn("第232轮", readme)


if __name__ == "__main__":
    unittest.main()
