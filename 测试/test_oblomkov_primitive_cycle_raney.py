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

from typeb.transport import oblomkov_primitive_cycle_raney as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-primitive-cycle-raney.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov本原循环与Raney基底验证.py"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-marked-return-raney.json"
OLDER_WITNESS = ROOT / "见证" / "运输" / "oblomkov-valley-inverse-rotation.json"
EXPECTED_WITNESS_SHA256 = "0ad162dc79b950444ec4c63e92e7c9b10bebb7cd1a1681efcb5dbb8af2898b06"
EXPECTED_MODULE_SHA256 = "25a6ef8e4c39df053846a9267bb1624f2f2441f937811ddf1fcc5bd4028f1bb5"
EXPECTED_INDEPENDENT_SHA256 = "acfacb524e324bb48aca81e01660807bd8f4d8a82efda7b5da59601b73cac12f"
EXPECTED_OLD_WITNESS_SHA256 = "f5356088667b581577e2fbbddb73771ca054a756983dafbb168b3f080ebd4548"
EXPECTED_OLDER_WITNESS_SHA256 = "9d0bcc52748c7dcdccb030a9422e55f8f4941275ab2d9e02cfb6707661f12eed"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round229Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_hashes_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 684380)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/oblomkov_primitive_cycle_raney.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_WITNESS_SHA256)
        self.assertEqual(sha256(OLDER_WITNESS), EXPECTED_OLDER_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (229, 235))
        for key in ("canonical_Raney_factorization_proved",
                    "primitive_component_cycle_and_weight_law_proved",
                    "alpha_q_Raney_d0_proved"):
            self.assertTrue(metadata[key])
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used", "old_formal_witnesses_modified",
                    "github_uploaded", "update_package_created", "full_repository_tests_run",
                    "next_round_started", "natural_area_partner_constructed",
                    "original_problem_solved", "general_marginal_theorem_proved",
                    "U_depth_recurrence_proved", "general_q_Raney_identities_proved",
                    "general_depth_primitive_cycle_proved"):
            self.assertFalse(metadata[key])

    def test_02_raney_factorization_rebuild_and_central_components(self) -> None:
        self.assertEqual(transport.raney_decomposition("100101"), ("10", "10", ""))
        self.assertEqual(transport.raney_decomposition("001101"), ("", "", "", "10", ""))
        self.assertEqual(transport.raney_rebuild(("10", "10", "")), "100101")
        for n in range(1, 7):
            for word in transport.words(n):
                row = transport.raney_certificate(word)
                self.assertEqual(len(row["factors"]), 2 * row["depth"] + 1)
                self.assertEqual(transport.raney_rebuild(row["factors"]), word)
                self.assertEqual(row["alpha"], row["central_components"] + 1)

    def test_03_primitive_cycle_inverse_dinv_and_U_law(self) -> None:
        expected = [("1100", 1, "0110", 0, 1),
                    ("1010", 1, "1001", 1, 2),
                    ("1010", 2, "0101", 1, 3)]
        for dyck, j, image, source_U, image_U in expected:
            row = transport.cycle_certificate(dyck, j)
            self.assertEqual((row["image"], row["source_U"], row["image_U"]),
                             (image, source_U, image_U))
            self.assertEqual(transport.primitive_cycle_inverse(image), (dyck, j))
        for n in range(1, 7):
            images = set()
            for dyck in transport.dyck_words(n):
                for j in range(1, len(transport.dyck_components(dyck)) + 1):
                    row = transport.cycle_certificate(dyck, j)
                    images.add(row["image"])
                    self.assertEqual(row["image_U"], row["source_U"] + j)
                    self.assertEqual(row["image_A_minus"], row["source_A_minus"] + j)
            self.assertEqual(images, {w for w in transport.words(n) if transport.depth(w) == 1})

    def test_04_proved_d0_q_Raney_base(self) -> None:
        for census in self.result["finite_censuses"]:
            self.assertEqual(census["proved_d0_marked_polynomial"],
                             census["proved_d0_target_polynomial"])
            self.assertEqual(census["depth1_cycle_polynomial"], census["layers"][1]["Q"])
            self.assertEqual(census["layers"][0]["alpha_marked_polynomial"],
                             census["proved_d0_marked_polynomial"])

    def test_05_general_candidates_are_only_finite_through_eleven(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["orders"], list(range(1, 12)))
        self.assertEqual(summary["balanced_words"], 956384)
        self.assertEqual(summary["dyck_words"], 82499)
        self.assertEqual(summary["primitive_cycle_records"], 208011)
        self.assertEqual(summary["alpha_marked_records"], 1830269)
        self.assertEqual(summary["return_marked_records"], 1539759)
        self.assertEqual(summary["both_general_depth_candidates_hold_coefficientwise_through_order"], 11)
        for census in self.result["finite_censuses"]:
            for layer in census["layers"]:
                self.assertTrue(layer["alpha_candidate_matches"])
                self.assertEqual(layer["alpha_marked_polynomial"],
                                 layer["target_Q_d_plus_Q_d1"])
                if layer["depth"] >= 1:
                    self.assertTrue(layer["return_candidate_matches"])
                    self.assertEqual(layer["return_marked_polynomial"],
                                     layer["target_Q_d_plus_Q_d1"])

    def test_06_plain_convolution_and_direct_center_failures_are_preserved(self) -> None:
        row = self.result["plain_first_return_convolution_counterexample"]
        self.assertEqual(row["actual_Q_2_1"], [[1, 1], [2, 1], [3, 1]])
        self.assertEqual(row["plain_convolution"], [[0, 2], [1, 1]])
        failures = self.result["direct_central_lift_counterexamples"]
        self.assertEqual([(r["source"], r["image"], r["actual_U_delta"],
                           r["required_U_delta"]) for r in failures],
                         [("100101", "100011", 0, 1),
                          ("011001", "001101", 2, 1)])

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
        main_source = (ROOT / "src/typeb/transport/oblomkov_primitive_cycle_raney.py").read_text()
        independent_source = INDEPENDENT.read_text()
        self.assertNotIn("load_targets", main_source)
        self.assertNotIn("milp", main_source)
        self.assertNotIn("from typeb", independent_source)
        document = (ROOT / "文档/定理/Oblomkov本原分量循环与Raney基底.md").read_text()
        for phrase in ("定理235.1", "定理235.2", "定理235.3", "候选234.A",
                       r"\(d=0\) 切片已经任意阶证明", "普通首返卷积不成立",
                       "不自动开始第230轮", "不集中执行全仓测试"):
            self.assertIn(phrase, document)

    def test_09_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 229)
        self.assertEqual(len(registry["claims"]), 163)
        self.assertEqual([row["id"] for row in registry["claims"][-4:]],
                         ["T446", "T447", "T448", "T449"])
        for claim in registry["claims"][-4:]:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        self.assertFalse(next(row for row in registry["claims"] if row["id"] == "T449")["arbitrary_order"])
        old = next(row for row in registry["claims"] if row["id"] == "T445")
        self.assertEqual(old["witnesses"][0]["sha256"], EXPECTED_OLD_WITNESS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计463条", readme)
        self.assertIn("第229轮", readme)


if __name__ == "__main__":
    unittest.main()
