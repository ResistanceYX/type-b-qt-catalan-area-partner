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

import yaml

from typeb.transport import oblomkov_depth_marginal as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-marginal.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov深度边际验证.py"
EXPECTED_WITNESS_SHA256 = "47ef84d7a329e1f400897f401cb7fbdae6e5bc7ab691d453d526c5c440d441bd"
EXPECTED_MODULE_SHA256 = "0dd5be9c2390d15c02e9c535e77b7a6129e5ec74b471532f0d12ae286610e419"
EXPECTED_INDEPENDENT_SHA256 = "857bf7f6622905d2f56a2532ef4d40115724fecc1bc126a3f98834ddc443bf66"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round224Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 280327)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/oblomkov_depth_marginal.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (224, 230))
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used", "old_formal_witnesses_modified",
                    "github_uploaded", "update_package_created", "full_repository_tests_run",
                    "next_round_started", "natural_area_partner_constructed",
                    "original_problem_solved", "general_marginal_theorem_proved"):
            self.assertFalse(metadata[key])

    def test_02_ten_order_marginals_are_finite_evidence(self) -> None:
        rows = self.result["finite_marginal_censuses"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 11)))
        self.assertEqual([row["paths"] for row in rows],
                         [2, 6, 20, 70, 252, 924, 3432, 12870, 48620, 184756])
        self.assertTrue(all(row["all_three_equal"] for row in rows))
        self.assertTrue(all(row["area_marginal"] == row["U_marginal"] == row["V_marginal"]
                            for row in rows))
        self.assertEqual(rows[1]["area_marginal"], [[0, 1], [1, 2], [2, 1], [3, 1], [4, 1]])
        self.assertEqual(self.result["evidence_summary"]["paths_or_words_per_order"], 250952)
        self.assertTrue(self.result["evidence_summary"]["finite_computation_is_not_general_proof"])

    def test_03_depth_boundaries_and_dinv_area_base(self) -> None:
        for n in range(1, 9):
            for word in transport.balanced_words(n):
                self.assertEqual(transport.depth(word) == 0,
                                 all(value >= 1 for value in transport.b_values(word)))
                self.assertEqual(transport.depth(word) == n,
                                 word == "0" * n + "1" * n)
        zero = transport.actual_depth_distribution(3, 0)
        self.assertEqual(zero, {(0,): 1, (1,): 2, (2,): 1, (3,): 1})
        self.assertEqual(transport.actual_depth_distribution(3, 3), {(9,): 1})

    def test_04_rotation_coordinate_and_u_formulas(self) -> None:
        first = transport.rotation_certificate("1001")
        self.assertEqual(first["rotation"], "0011")
        self.assertEqual((first["depth"], first["rotated_depth"]), (1, 2))
        self.assertEqual(first["U_delta"], 2)
        second = transport.rotation_certificate("0101")
        self.assertEqual(second["U_delta"], -2)
        third = transport.rotation_certificate("0110")
        self.assertEqual(third["U_delta"], -1)
        self.assertNotEqual(second["U_delta"], third["U_delta"])
        for word in ("1100", "1010", "0011", "110010", "001011", "000111"):
            transport.rotation_certificate(word)
        self.assertEqual(self.result["evidence_summary"]["rotation_identity_checks"], 17576)

    def test_05_depth_layers_match_correct_qballot_recurrence(self) -> None:
        rows = self.result["finite_depth_censuses"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 8)))
        self.assertTrue(all(row["all_depth_layers_match_qballot_area"] for row in rows))
        self.assertEqual(sum(len(row["layers"]) for row in rows), 35)
        self.assertEqual(sum(sum(layer["words"] for layer in row["layers"]) for row in rows), 4706)
        for n in range(1, 8):
            for r in range(n + 1):
                self.assertEqual(transport.actual_depth_distribution(n, r),
                                 {(key,): value for key, value in
                                  transport.depth_target_distribution(n, r).items()})

    def test_06_target_two_step_recurrence_and_boundaries(self) -> None:
        row = transport.target_two_step_recurrence(2, 1)
        self.assertEqual(row["branches"], ["down", "same"])
        self.assertEqual(row["shifts"], {"down": 1, "same": [1, 2], "up": 2})
        top = transport.target_two_step_recurrence(5, 5)
        self.assertEqual(top["branches"], ["down"])
        with self.assertRaises(transport.VerificationError):
            transport.target_two_step_recurrence(3, 0)
        with self.assertRaises(transport.VerificationError):
            transport.target_two_step_recurrence(1, 1)
        self.assertEqual(len(self.result["finite_target_recurrence_replays"]), 464)
        self.assertEqual(self.result["evidence_summary"]["target_recurrence_replays_sha256"],
                         "57732e94db1bc4ac15684b2f3dc4a5ff9dbdacb77d476a297bc9f3044d1a40fb")

    def test_07_actual_u_recurrence_is_finite_not_general(self) -> None:
        self.assertEqual(len(self.result["finite_U_recurrence_replays"]), 27)
        self.assertTrue(all(row["matches"] for row in self.result["finite_U_recurrence_replays"]))
        self.assertFalse(self.result["arbitrary_order_structure"]["U_recurrence_proved"])
        self.assertIn("If the actual U strata", self.result["arbitrary_order_structure"]["conditional_reduction"])

    def test_08_exact_interface_counterexamples(self) -> None:
        rows = transport.fixed_interface_counterexamples()
        self.assertEqual(rows["zeta_C"]["image_binary"], "1110")
        self.assertEqual((rows["zeta_C"]["U"], rows["zeta_C"]["image_area"]), (2, 3))
        self.assertEqual((rows["zeta_B"]["U"], rows["zeta_B"]["image_area"]), (5, 6))
        self.assertEqual((rows["tunnel_xi"]["U"], rows["tunnel_xi"]["image_area"]), (2, 1))
        self.assertEqual((rows["Nelson_nu"]["U"], rows["Nelson_nu"]["image_area"]), (2, 3))
        self.assertEqual(rows["negative_block_reflection"]["order_two_distinct_images"], 2)
        self.assertEqual(rows["negative_block_reflection"]["order_three_distinct_images"], 5)
        self.assertEqual(rows["zero_u_one_recursion"]["actual_increment"], 4)

    def test_09_independent_ordinary_optimized_and_readonly_replay(self) -> None:
        env = dict(os.environ, PYTHONPATH="src")
        outputs = []
        for optimized in (False, True):
            command = [sys.executable] + (["-O"] if optimized else []) + [str(INDEPENDENT)]
            outputs.append(subprocess.check_output(command, cwd=ROOT, env=env))
        self.assertEqual(outputs, [self.raw, self.raw])
        for optimized in (False, True):
            command = [sys.executable] + (["-O"] if optimized else []) + [str(INDEPENDENT), "--verify"]
            subprocess.check_call(command, cwd=ROOT, env=env,
                                  stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def test_10_overwrite_tamper_source_and_document_boundaries(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "witness.json"
            transport.write_new(self.result, target)
            self.assertEqual(target.read_bytes(), self.raw)
            with self.assertRaises(transport.VerificationError):
                transport.write_new(self.result, target)
            changed = json.loads(self.raw)
            changed["metadata"]["general_marginal_theorem_proved"] = True
            target.write_bytes(transport.canonical_bytes(changed))
            with self.assertRaises(transport.VerificationError):
                transport.verify_witness(target)
        main_source = (ROOT / "src/typeb/transport/oblomkov_depth_marginal.py").read_text()
        independent_source = INDEPENDENT.read_text()
        self.assertNotIn("load_targets", main_source)
        self.assertNotIn("milp", main_source)
        self.assertNotIn("from typeb", independent_source)
        document = (ROOT / "文档/定理/Oblomkov深度分层边际.md").read_text()
        for phrase in ("一般阶边际恒等式仍未证明", "定理230.5", "不自动开始第225轮",
                       "不打包、不上传 GitHub、不集中执行全仓测试"):
            self.assertIn(phrase, document)
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 225)
        self.assertEqual(len(registry["claims"]), 143)
        self.assertEqual([row["id"] for row in registry["claims"][-5:]],
                         ["T425", "T426", "T427", "T428", "T429"])
        historical = [row for row in registry["claims"]
                      if row["id"] in {"T420", "T421", "T422", "T423", "T424"}]
        self.assertEqual([row["id"] for row in historical],
                         ["T420", "T421", "T422", "T423", "T424"])
        for claim in historical:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计443条", readme)


if __name__ == "__main__":
    unittest.main()
