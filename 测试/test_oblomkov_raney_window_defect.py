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

from typeb.transport import oblomkov_raney_window_defect as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-window-defect.json"
INDEPENDENT = ROOT / "测试" / "只读OblomkovRaney窗口缺陷验证.py"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-three-raney.json"
OLDER_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-block-operator.json"
EXPECTED_WITNESS_SHA256 = "3905b1b0ba1ee8981bac353d2e91f8956ea7857ff5684e7db2d03741cfb2dc27"
EXPECTED_MODULE_SHA256 = "01f13facbc921e391cab1b750a55d7be82560757fc05f47478e4bb0b4ace100e"
EXPECTED_INDEPENDENT_SHA256 = "ae655c5250e8fddc9d1ce96a51519fa015fd5ef3c155df0e9cef8ad138d5d24d"
EXPECTED_OLD_WITNESS_SHA256 = "31655baa9874b73c3651889498fe32c80d2d47e6416d4faa264e4e45305b5bcb"
EXPECTED_OLDER_WITNESS_SHA256 = "7af2f6f18e23c461347c53b83ddff8efb84cc4aa0b755aae07bc310b57f95cb1"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round234Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_hashes_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 558737)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/oblomkov_raney_window_defect.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_WITNESS_SHA256)
        self.assertEqual(sha256(OLDER_WITNESS), EXPECTED_OLDER_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (234, 240))
        for key in ("one_particle_window_defect_proved",
                    "minimal_universal_one_particle_window_characterized",
                    "two_particle_four_window_obstruction_proved",
                    "fixed_four_window_two_particle_recursion_disproved"):
            self.assertTrue(metadata[key])
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "external_symbolic_package_used_in_certificate",
                    "old_formal_witnesses_modified", "github_uploaded",
                    "update_package_created", "full_repository_tests_run", "next_round_started",
                    "natural_area_partner_constructed", "original_problem_solved",
                    "general_marginal_theorem_proved", "U_depth_recurrence_proved",
                    "general_q_Raney_identities_proved",
                    "general_two_particle_recursion_disproved"):
            self.assertFalse(metadata[key])

    def test_02_one_particle_formula_and_finite_replay_scope(self) -> None:
        replay = self.result["one_particle_finite_replay"]
        self.assertEqual(replay["certificate_count"], 465)
        self.assertEqual(replay["minimal_window_certificate_count"], 87)
        self.assertEqual(len(replay["necessity_counterexamples"]), 9)
        for row in replay["certificates"]:
            self.assertEqual(row["actual_defect"], row["formula_defect"])
            expected_u = row["empty_window_U"] + 2 * row["d"]
            self.assertEqual(row["central_U"], expected_u)
            self.assertEqual(row["precentral_U"], expected_u - 1 + row["chi"])
            if row["contains_both_sensitive_neighbors"]:
                self.assertEqual(row["actual_defect"], [])
        self.assertTrue(replay["finite_checks_are_not_the_arbitrary_order_proof"])
        self.assertFalse(self.result["evidence_summary"]
                         ["arbitrary_order_theorems_depend_on_finite_replay"])

    def test_03_minimal_window_necessity_and_two_word_counterexample(self) -> None:
        for d in range(1, 9):
            row = transport.pair_window_counterexample(d)
            u = d * d + 4 * d - 2
            self.assertEqual(row["common_U"], u)
            self.assertEqual(row["defect"], [[u, 1], [u + 1, -1]])
        smallest = self.result["minimal_depth_one_example"]
        self.assertEqual({row["word"] for row in smallest["configurations"]},
                         {"100110", "010110"})
        self.assertEqual(smallest["alpha_marked"], [[3, 2], [4, 1]])
        self.assertEqual(smallest["return_marked"], [[3, 1], [4, 2]])
        for row in self.result["one_particle_finite_replay"]["necessity_counterexamples"]:
            self.assertGreaterEqual(row["chi"], 1)
            self.assertTrue(row["nonzero"])
            self.assertTrue(row["defect"])

    def test_04_fourteen_symbolic_rows_and_exact_residual(self) -> None:
        certificate = transport.symbolic_two_particle_certificate()
        self.assertEqual(certificate["row_count"], 14)
        expected_k = [-8, -7, -6, -5, -3, -6, -4, -7, -5, -7, -6, -6, -10, -7]
        self.assertEqual([row["U_minus_d2_minus_6d"] for row in certificate["rows"]],
                         expected_k)
        for row in certificate["rows"]:
            self.assertEqual(row["U_quadratic_c_l_q"][1:], [6, 1])
            self.assertEqual(row["proof_branch"], "uniform integer coordinates for d>=4")
        self.assertEqual(certificate["alpha_offset_coefficients"],
                         [[-10, 1], [-8, 1], [-7, 4], [-6, 4], [-5, 4],
                          [-4, 2], [-3, 2], [-2, 1], [-1, 1]])
        self.assertEqual(certificate["return_offset_coefficients"],
                         [[-10, 1], [-8, 1], [-7, 4], [-6, 3], [-5, 5],
                          [-4, 2], [-3, 2], [-2, 1], [-1, 1]])
        self.assertEqual(certificate["defect_offset_coefficients"], [[-6, 1], [-5, -1]])
        self.assertFalse(certificate["finite_interpolation_used"])

    def test_05_direct_bases_regressions_and_depth_two_exception(self) -> None:
        bases = self.result["two_particle_direct_bases"]
        self.assertEqual([row["d"] for row in bases], [2, 3])
        self.assertEqual([row["defect"] for row in bases],
                         [[[10, 1], [11, -1]], [[21, 1], [22, -1]]])
        for d in range(2, 10):
            row = transport.direct_two_particle_certificate(d)
            base = d * d + 6 * d
            self.assertEqual(row["defect"], [[base - 6, 1], [base - 5, -1]])
        exception = self.result["depth_two_coordinate_exception"]
        self.assertEqual((exception["actual_U"],
                          exception["uniform_d_ge_4_formula_would_give"]), (7, 6))
        self.assertEqual(exception["final_defect_still"], [[10, 1], [11, -1]])
        for row in self.result["two_particle_symbolic_regressions"]:
            self.assertGreaterEqual(row["d"], 4)
            self.assertTrue(row["fourteen_symbolic_weights_match_direct_coordinates"])
            self.assertTrue(row["finite_regression_not_proof_premise"])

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
        main_source = (ROOT / "src/typeb/transport/oblomkov_raney_window_defect.py").read_text()
        independent_source = INDEPENDENT.read_text()
        for forbidden in ("load_targets", "milp", "sympy"):
            self.assertNotIn(forbidden, main_source)
        self.assertNotIn("from typeb", independent_source)
        document = (ROOT / "文档/定理/OblomkovRaney窗口缺陷与递归边界.md").read_text()
        for phrase in ("定理240.1", "定理240.2", "定理240.3", "候选234.A", "候选234.B",
                       "不否定一切扩大窗口", "d=2,3", "不自动开始第235轮",
                       "不集中执行全仓测试"):
            self.assertIn(phrase, document)

    def test_08_scope_does_not_overclaim_general_recursion(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertTrue(summary["general_q_Raney_candidates_remain_unproved"])
        self.assertTrue(summary["general_recursive_interface_remains_open"])
        self.assertTrue(summary["fixed_four_window_is_not_a_two_particle_operator"])
        self.assertEqual(summary["two_particle_rows"], 14)
        self.assertEqual(summary["two_particle_direct_base_depths"], [2, 3])
        boundary = self.result["scope_boundary"]
        self.assertIn("does not disprove either general q-Raney candidate", boundary)
        self.assertIn("or every larger-window recursion", boundary)

    def test_09_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 234)
        self.assertEqual(len(registry["claims"]), 179)
        self.assertEqual([row["id"] for row in registry["claims"][-3:]],
                         ["T463", "T464", "T465"])
        for claim in registry["claims"][-3:]:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        old = next(row for row in registry["claims"] if row["id"] == "T462")
        self.assertEqual(old["witnesses"][0]["sha256"], EXPECTED_OLD_WITNESS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计479条", readme)
        self.assertIn("第234轮", readme)


if __name__ == "__main__":
    unittest.main()
