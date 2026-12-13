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

from typeb.transport import oblomkov_codepth_three_raney as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-three-raney.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov余深度三Raney验证.py"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-block-operator.json"
OLDER_WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-two-raney.json"
OLDEST_WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-one-raney.json"
EXPECTED_WITNESS_SHA256 = "31655baa9874b73c3651889498fe32c80d2d47e6416d4faa264e4e45305b5bcb"
EXPECTED_MODULE_SHA256 = "cd8ca38e834edfa1b259b9e19a6650bd15c23dcbf12b11224e2d47d9e51b7962"
EXPECTED_INDEPENDENT_SHA256 = "9d6c5f38749e2ce0b195cd537b6d53d887f01512c67a6d56802c2ccbba90afe1"
EXPECTED_OLD_WITNESS_SHA256 = "7af2f6f18e23c461347c53b83ddff8efb84cc4aa0b755aae07bc310b57f95cb1"
EXPECTED_OLDER_WITNESS_SHA256 = "59683fdcc823dc0f8c5ecb612875b03ff5ba89b5d5aff08f37a09b38ace4d965"
EXPECTED_OLDEST_WITNESS_SHA256 = "e94cf4322838a66b915c554ff83d3efcfae4cac1fc76d580f9551bebc20fb05a"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round233Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_hashes_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 6448288)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/oblomkov_codepth_three_raney.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_WITNESS_SHA256)
        self.assertEqual(sha256(OLDER_WITNESS), EXPECTED_OLDER_WITNESS_SHA256)
        self.assertEqual(sha256(OLDEST_WITNESS), EXPECTED_OLDEST_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (233, 239))
        for key in ("dyck_nu_equals_components_proved", "positive_depth_M_equals_alpha_proved",
                    "codepth_three_classification_and_U_proved",
                    "alpha_q_Raney_codepth_three_proved",
                    "return_q_Raney_codepth_three_proved"):
            self.assertTrue(metadata[key])
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "external_symbolic_package_used_in_certificate",
                    "old_formal_witnesses_modified", "github_uploaded",
                    "update_package_created", "full_repository_tests_run", "next_round_started",
                    "natural_area_partner_constructed", "original_problem_solved",
                    "general_marginal_theorem_proved", "U_depth_recurrence_proved",
                    "general_q_Raney_identities_proved"):
            self.assertFalse(metadata[key])

    def test_02_exact_symbolic_zero_certificate_and_previous_target(self) -> None:
        certificate = transport.symbolic_certificate()
        rows = certificate["zero_numerator_differences"]
        self.assertEqual([row["name"] for row in rows],
                         ["alpha_minus_return", "alpha_minus_target", "return_minus_target"])
        for row in rows:
            self.assertTrue(row["is_zero"])
            self.assertEqual(row["numerator_terms"], 0)
        expressions = {row["name"]: row for row in certificate["expressions"]}
        self.assertEqual([expressions[name]["numerator_terms"]
                          for name in ("layer", "alpha_extra", "return_extra", "target_extra")],
                         [49, 16, 16, 8])
        self.assertEqual(expressions["alpha_extra"]["signature_sha256"],
                         expressions["return_extra"]["signature_sha256"])
        for d in range(5, 18):
            expected = transport.shifted(transport.closed_next_layer(d + 3), -d * d)
            self.assertEqual(transport.target_extra_formula().evaluate(d), expected)

    def test_03_marker_theorems_and_five_direct_base_cases(self) -> None:
        census = self.result["dyck_marker_census"]
        self.assertEqual(census["dyck_words_checked"], 2056)
        self.assertTrue(census["nu_equals_primitive_components"])
        self.assertFalse(census["finite_census_is_proof_premise"])
        for order in range(9):
            for word in transport.dyck_words(order):
                self.assertEqual(transport.dyck_coordinates(word).count(1),
                                 len(transport.dyck_components(word)))
        bases = self.result["explicit_certificates"][:5]
        self.assertEqual([row["word_count"] for row in bases], [5, 28, 75, 154, 273])
        for row in bases:
            self.assertEqual(row["proof_branch"], "direct exceptional base")
            for word in row["words"]:
                if row["d"] >= 1:
                    self.assertEqual(word["M"], word["alpha"])

    def test_04_classification_and_closed_layer(self) -> None:
        self.assertEqual(len(self.result["explicit_certificates"]), 15)
        for certificate in self.result["explicit_certificates"]:
            m = certificate["m"]
            self.assertEqual(certificate["word_count"], m * (2 * m - 5) * (2 * m - 1) // 3)
            self.assertEqual(certificate["Q_d"], certificate["closed_Q_d"])
            self.assertEqual(certificate["Q_d"],
                             transport.sparse(transport.closed_layer(m)))
            self.assertEqual(len({row["word"] for row in certificate["words"]}),
                             certificate["word_count"])

    def test_05_both_codepth_three_q_Raney_identities(self) -> None:
        for certificate in self.result["explicit_certificates"]:
            target = certificate["target_Q_d_plus_Q_next"]
            self.assertEqual(certificate["alpha_marked"], target)
            self.assertTrue(certificate["alpha_candidate_proved_at_codepth_three"])
            if certificate["m"] >= 4:
                self.assertEqual(certificate["return_marked"], target)
                self.assertTrue(certificate["return_candidate_proved_at_codepth_three"])
            else:
                self.assertIsNone(certificate["return_marked"])

    def test_06_exhaustive_census_is_only_no_omission_check(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["explicit_codepth_three_words"], 24330)
        self.assertEqual(summary["exhaustive_balanced_words"], 66188)
        self.assertEqual(summary["exhaustive_codepth_three_words"], 1638)
        self.assertEqual(summary["exhaustive_codepth_two_words"], 434)
        self.assertEqual(summary["positive_depth_M_alpha_checks"], 59274)
        self.assertFalse(summary["arbitrary_order_theorem_depends_on_finite_census"])
        self.assertTrue(summary["general_q_Raney_identities_remain_unproved"])
        for census in self.result["exhaustive_censuses"]:
            self.assertTrue(census["word_set_matches"])
            self.assertTrue(census["Q_matches"])
            self.assertTrue(census["next_Q_matches"])
            self.assertTrue(census["M_equals_alpha_matches"])

    def test_07_independent_ordinary_and_optimized_readonly_replay(self) -> None:
        env = dict(os.environ, PYTHONPATH="src", PYTHONDONTWRITEBYTECODE="1")
        outputs = []
        for optimized in (False, True):
            command = [sys.executable] + (["-O"] if optimized else []) + [str(INDEPENDENT)]
            outputs.append(subprocess.check_output(command, cwd=ROOT, env=env))
        self.assertEqual(outputs, [self.raw, self.raw])

    def test_08_overwrite_tamper_source_and_document_boundaries(self) -> None:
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
        main_source = (ROOT / "src/typeb/transport/oblomkov_codepth_three_raney.py").read_text()
        independent_source = INDEPENDENT.read_text()
        for forbidden in ("load_targets", "milp", "sympy"):
            self.assertNotIn(forbidden, main_source)
        self.assertNotIn("from typeb", independent_source)
        document = (ROOT / "文档/定理/Oblomkov余深度三Raney闭包.md").read_text()
        for phrase in ("定理239.1", "定理239.2", "定理239.3", "定理239.4",
                       "候选234.A", "候选234.B", "不是一般余深度定理",
                       "不自动开始第234轮", "不集中执行全仓测试"):
            self.assertIn(phrase, document)

    def test_09_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 233)
        self.assertEqual(len(registry["claims"]), 176)
        self.assertEqual([row["id"] for row in registry["claims"][-4:]],
                         ["T459", "T460", "T461", "T462"])
        for claim in registry["claims"][-4:]:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        old = next(row for row in registry["claims"] if row["id"] == "T458")
        self.assertEqual(old["witnesses"][0]["sha256"], EXPECTED_OLD_WITNESS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计476条", readme)
        self.assertIn("第233轮", readme)


if __name__ == "__main__":
    unittest.main()
