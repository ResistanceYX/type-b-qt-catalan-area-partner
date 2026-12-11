#!/usr/bin/env python3
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import branch01_contact_path_cover_rank_law as branch
from typeb.transport import branch01_contact_m_h_rank_law as round8

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-contact-path-cover-rank-law.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第009轮接触路径覆盖验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_contact_path_cover_rank_law.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
EXPECTED_WITNESS_SHA256 = "0b37dea99688162f0f03f8748f49a3f29287e86b5719d41d20ab5c53610dd22c"
EXPECTED_MODULE_SHA256 = "ee04dcde856a180df937c10f412c0e790f0ff3a765e3e076cae85df8c28965a8"
EXPECTED_INDEPENDENT_SHA256 = "c14bd5ce7b746b4a861704e2aa6228c49c2a23d66eaf7e9d62d6d1d791436329"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND8_WITNESS_SHA256 = "57547763c4e851ea9b16b2af4eaaa81a04d5df56c104374d6286bdf73b9e2592"
ROUND8_MODULE_SHA256 = "3a972e30cccb013956b34e7abca99504e63067e878b19e1e15be79b370a4bf23"
ROUND8_INDEPENDENT_SHA256 = "98846709ba051f9a06b9d356fc7dbd06595fbbd97eaae041776fec794035b885"
ROUND7_WITNESS_SHA256 = "cc451b2615e98a94ece797ba909dba0731a860948b13e1789732145f672f3b74"
ROUND6_WITNESS_SHA256 = "ce051c0b8fcd75c2a442dc9d7defb02c88dafd6c22704aad57492366ae9ecab1"
ROUND5_WITNESS_SHA256 = "d8b893afcc4e3e278be5068ee9c337d10b47566368c84bd917211d120924420d"
ROUND4_WITNESS_SHA256 = "25d60b402c7d50bb00c26f4dc9ec2f9f7daa1222623da96ed58f4ba0320b3ecd"
ROUND3_WITNESS_SHA256 = "98a0b1df2b8a7e92c7ed312f9f08cc10dad52e6276262556b14555fa9aee9d27"
ROUND2_WITNESS_SHA256 = "a738875733903e007e0d93621c54ef6ff32ecf04ab19dfdec77755baf2def3f1"
ROUND1_WITNESS_SHA256 = "aa4808eaaa175f407c369c7266379400edf40b4f9447801c7049a29db1b499f4"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round009Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_unique_witness_metadata_scope_and_claims(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(len(self.raw), 127737)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 9))
        self.assertEqual(metadata["previous_round_commit"], branch.PREVIOUS_ROUND_COMMIT)
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "root_readme_modified",
                    "main_registry_modified", "full_repository_tests_run",
                    "cloud_operations_performed", "next_round_started",
                    "periodic_dominance_threshold_claimed_optimal",
                    "uniform_three_m_minus_one_threshold_asserted",
                    "unrestricted_gap_three_m_classified_for_m_at_least_three",
                    "arbitrary_gap_closed_form_multiplicities_classified",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key])
        for key in ("external_two_block_path_cover_theorem_proved",
                    "left_loop_charge_theorem_proved", "path_polynomial_merging_theorem_proved",
                    "all_path_constructions_attain_closed_form",
                    "contact_m_h_all_rank_maximum_classified",
                    "rank_zero_terminal_path_law_classified", "three_term_conjecture_disproved"):
            self.assertTrue(metadata[key])
        self.assertEqual([row["id"] for row in self.result["arbitrary_order_theorems"]],
                         [f"B01-T{index:03d}" for index in range(46, 50)])

    def test_02_path_polynomials_match_brute_force_and_endpoint_relaxations(self) -> None:
        audit = branch.path_polynomial_audit()
        self.assertEqual(audit, self.result["brute_path_cover_audit"])
        self.assertEqual(branch.g_polynomial(0), (1, 1))
        self.assertEqual(branch.g_polynomial(1), (0, 2, 1))
        self.assertEqual(branch.g_polynomial(2), (0, 1, 3, 1))
        self.assertEqual(branch.g_polynomial(3), (0, 0, 3, 4, 1))
        self.assertEqual(branch.h_polynomial(1), (0, 1))
        self.assertEqual(branch.h_polynomial(4), (0, 0, 1, 3, 1))
        for d in range(1, 10):
            self.assertEqual(branch.brute_path_cover_polynomial(d), branch.g_polynomial(d))
            self.assertEqual(branch.brute_path_cover_polynomial(d, False), branch.h_polynomial(d))
            self.assertTrue(branch.polynomial_leq(
                branch.brute_path_cover_polynomial(d, True, False), branch.g_polynomial(d)))
            self.assertTrue(branch.polynomial_leq(
                branch.brute_path_cover_polynomial(d, False, False), branch.h_polynomial(d)))

    def test_03_polynomial_and_multiblock_merging_audits(self) -> None:
        self.assertEqual(branch.polynomial_merge_audit(), self.result["polynomial_merge_audit"])
        multi = branch.multiblock_merge_audit()
        self.assertEqual(multi, self.result["multiblock_merge_audit"])
        self.assertEqual(multi["composition_and_left_loop_patterns_checked"], 2186)
        one_x = (1, 1)
        for a in range(7):
            for b in range(1, 7):
                self.assertTrue(branch.polynomial_leq(
                    branch.polynomial_product(branch.g_polynomial(a), branch.h_polynomial(b)),
                    branch.g_polynomial(a + b)))
                self.assertTrue(branch.polynomial_leq(
                    branch.polynomial_product(one_x, branch.polynomial_product(
                        branch.h_polynomial(a) if a else (1,), branch.h_polynomial(b))),
                    branch.g_polynomial(a + b)) if a else True)
            for b in range(7):
                self.assertTrue(branch.polynomial_leq(
                    branch.polynomial_product(branch.g_polynomial(a), branch.g_polynomial(b)),
                    branch.polynomial_product(one_x, branch.g_polynomial(a + b))))

    def test_04_exact_all_rank_formula_and_small_m_recovery(self) -> None:
        expected = {
            1: [1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
            2: [2, 3, 4, 5, 7, 10, 15, 21, 28, 36, 45, 55, 66],
            3: [3, 6, 7, 10, 13, 19, 26, 36, 56, 84, 120, 165, 220],
            4: [6, 10, 14, 18, 26, 35, 51, 71, 105, 148, 210, 330, 495],
            5: [10, 20, 25, 36, 48, 70, 96, 141, 197, 288, 414, 615, 880],
        }
        for m, values in expected.items():
            actual = [branch.exact_rank_maximum(m, rank) for rank in range(13)]
            self.assertEqual(actual, values)
            saved = [row["exact_maximum"] for row in self.result["exact_rank_formula_table"]
                     if row["core_count"] == m]
            self.assertEqual(saved, values)
        for m in (1, 2):
            for rank in range(101):
                self.assertEqual(branch.exact_rank_maximum(m, rank), branch.small_m_law(m, rank))
        self.assertEqual(branch.path_cover_value(2, 4, 0), 6)
        self.assertEqual(branch.path_cover_value(2, 4, 1), 7)
        self.assertEqual(branch.path_cover_value(2, 4, 2), 6)

    def test_05_external_blocks_left_loop_charges_and_no_unified_gap(self) -> None:
        fiber = branch.block_cover_bound_from_key(
            5, 2, 7, round8.contact_record(5, 2, (0, 3), (2,))["signature"])
        self.assertEqual((fiber["rank"], fiber["external_size"],
                          len(fiber["internal_candidates"]), fiber["left_loop_count"]),
                         (1, 1, 1, 0))
        self.assertEqual(fiber["internal_candidates"], [3])
        self.assertEqual(fiber["external_candidates"], [0])
        self.assertEqual(fiber["complete_contact_subfamily_fiber_size"], 1)
        info = branch.block_cover_bound_from_key(
            9, 3, 10, (2, 5, 9, 13, 17))
        self.assertEqual((info["rank"], info["external_size"], info["left_loop_count"]),
                         (1, 3, 1))
        self.assertEqual(info["blocks"][0]["left_loop_charge_row"], 0)
        self.assertEqual(info["complete_contact_subfamily_fiber_size"], 4)
        self.assertLessEqual(len(info["internal_candidates"]) + info["left_loop_count"], info["rank"])
        self.assertTrue(info["actual_leq_block_leq_merged_leq_global"])

    def test_06_complete_reading_census_matches_saved_witness(self) -> None:
        saved = {(row["core_count"], row["order"]): row
                 for row in self.result["finite_contact_key_census"]}
        for core_count, n in branch.CENSUS_SPECS:
            with self.subTest(core_count=core_count, order=n):
                row = branch.reading_census(n, core_count)
                self.assertEqual(row, saved[(core_count, n)])
                self.assertEqual(row["actual_or_block_or_merged_or_global_bound_violations"], 0)
                self.assertEqual(row["complete_inverse_mismatches"], 0)
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["census_reading_count"], 23136)
        self.assertEqual(summary["census_full_inverse_key_count"], 19383)
        self.assertEqual(summary["old_three_term_violation_count"], 424)
        self.assertTrue(all(saved[(3, n)]["old_three_term_violation_count"] == 0
                            for n in range(6, 9)))
        self.assertGreater(saved[(3, 9)]["old_three_term_violation_count"], 0)

    def test_07_complete_path_fibers_match_saved_replays(self) -> None:
        saved = {(row["core_count"], row["rank"], row["path_d"]): row
                 for row in self.result["complete_path_fiber_replays"]}
        self.assertEqual(len(saved), 124)
        for spec in branch.PATH_FULL_SPECS:
            with self.subTest(spec=spec):
                row = branch.path_formula_replay(*spec, True)
                self.assertEqual(row, saved[spec])
                self.assertTrue(row["complete_fiber_enumerated"])
                self.assertEqual(row["path_cover_value"], branch.path_cover_value(*spec))
        self.assertEqual(self.result["evidence_summary"]["complete_path_fiber_replay_count"], 124)

    def test_08_high_rank_replays_do_not_fake_complete_enumeration(self) -> None:
        saved = {(row["core_count"], row["rank"]): row
                 for row in self.result["extremal_formula_replays"]}
        self.assertEqual(len(saved), 28)
        for core_count, rank in branch.FORMULA_REPLAY_SPECS:
            row = branch.path_formula_replay(core_count, rank, None, False)
            self.assertEqual(row, saved[(core_count, rank)])
            self.assertFalse(row["complete_fiber_enumerated"])
            self.assertTrue(row["is_maximizing_d"])
            self.assertEqual(row["path_cover_value"], row["exact_cross_order_rank_maximum"])
        for core_count in range(1, 6):
            row = saved[(core_count, 1000)]
            self.assertEqual(row["path_d"], 0)
            self.assertEqual(row["representative_check_level"],
                             "linear_loss_word_area_signature_skeleton_checked")
            self.assertEqual(row["path_cover_value"], math.comb(1000, core_count))

    def test_09_counterexamples_and_zero_rank_terminal_path(self) -> None:
        selected = branch.selected_examples()
        self.assertEqual(selected, self.result["selected_counterexamples_and_terminal_example"])
        minimal = selected["minimal_order_three_core_counterexample"]
        self.assertEqual((minimal["order"], minimal["rank"], minimal["path_d"],
                          minimal["fiber_size"], minimal["old_positive_rank_three_term_value"]),
                         (9, 1, 3, 4, 1))
        self.assertEqual(minimal["heavy_start_tuples"],
                         [[1, 3, 5], [1, 3, 7], [1, 5, 7], [3, 5, 7]])
        self.assertEqual(selected["four_core_rank_four_d_three"]["fiber_size"], 22)
        self.assertEqual(selected["four_core_rank_four_d_four"]["fiber_size"], 26)
        self.assertEqual(selected["three_core_rank_two_path"]["fiber_size"], 7)
        self.assertEqual(selected["three_core_rank_three_path"]["fiber_size"], 10)
        self.assertEqual(selected["zero_rank_terminal_path"]["fiber_size"], 3)

    def test_10_explicit_constructions_have_exact_candidates_and_members(self) -> None:
        for spec in [(3, 1, 3), (3, 2, 4), (3, 3, 3), (4, 4, 3), (4, 4, 4)]:
            m, rank, d = spec
            fiber = branch.path_cover_fiber(m, rank, d, False, False)
            n, rows, external, internal, external_zero = branch.path_parameters(m, rank, d)
            self.assertEqual(fiber["order"], n)
            self.assertEqual(fiber["even_rows"], list(rows))
            self.assertEqual(fiber["candidate_starts"], sorted(external + internal))
            self.assertEqual(fiber["external_candidates"], list(external))
            self.assertEqual(fiber["internal_candidates"], list(internal))
            self.assertEqual(fiber["external_zero_rows"], list(external_zero))
            self.assertEqual(len(fiber["heavy_start_tuples"]), branch.path_cover_value(m, rank, d))
        zero = branch.zero_rank_path_fiber(3, 4, False, False)
        self.assertEqual(zero["candidate_starts"], [0, 2, 4, 6])
        self.assertEqual(zero["complete_contact_subfamily_fiber_size"], 3)

    def test_11_evidence_summary_and_scope_boundary(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertTrue(summary["finite_audits_are_not_the_arbitrary_m_or_rank_proof"])
        self.assertTrue(summary["high_rank_replays_do_not_enumerate_complete_fibers"])
        self.assertEqual(summary["actual_or_block_or_merged_or_global_bound_violations"], 0)
        self.assertEqual(summary["complete_inverse_mismatches"], 0)
        self.assertEqual(summary["minimal_order_m_three_counterexample_order"], 9)
        self.assertIn("does not classify unrestricted gap-(3m) fibers for m>=3",
                      self.result["scope_boundary"])
        self.assertIn("No optimal periodic-dominance threshold", self.result["scope_boundary"])

    def test_12_four_end_byte_identity(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH="src")
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_contact_path_cover_rank_law"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_contact_path_cover_rank_law"],
            [sys.executable, str(INDEPENDENT)],
            [sys.executable, "-O", str(INDEPENDENT)],
        ]
        for command in commands:
            with self.subTest(command=command):
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True)
                self.assertEqual(completed.stderr, b"")
                self.assertEqual(completed.stdout, self.raw)

    def test_13_no_overwrite_tamper_rejection_and_registry(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            branch.write_new(self.result, path)
            with self.assertRaises(branch.VerificationError):
                branch.write_new(self.result, path)
            path.write_bytes(path.read_bytes() + b" ")
            with self.assertRaises(branch.VerificationError):
                branch.verify_witness(path)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 10)
        self.assertEqual(registry["snapshot"]["claim_count"], 53)
        self.assertEqual(len(registry["claims"]), 53)
        self.assertTrue(registry["snapshot"]["contact_m_h_all_rank_maximum_classified"])
        self.assertTrue(registry["snapshot"]["uniform_three_m_minus_one_threshold_asserted"])
        self.assertFalse(registry["snapshot"]["unrestricted_gap_three_m_classified_for_m_at_least_three"])
        self.assertFalse(registry["snapshot"]["arbitrary_gap_closed_form_multiplicities_classified"])
        for index, claim in enumerate(registry["claims"], 1):
            self.assertEqual(claim["id"], f"B01-T{index:03d}")
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["solver_used"])
            expected = (ROUND1_WITNESS_SHA256 if index <= 8 else
                        ROUND2_WITNESS_SHA256 if index <= 15 else
                        ROUND3_WITNESS_SHA256 if index <= 21 else
                        ROUND4_WITNESS_SHA256 if index <= 27 else
                        ROUND5_WITNESS_SHA256 if index <= 33 else
                        ROUND6_WITNESS_SHA256 if index <= 37 else
                        ROUND7_WITNESS_SHA256 if index <= 41 else
                        ROUND8_WITNESS_SHA256 if index <= 45 else
                        EXPECTED_WITNESS_SHA256 if index <= 49 else
                        "f741bdfb8df928773fbfb643da94634def39e61ce517816d9e09e3713b46c2a6")
            self.assertEqual(claim["witnesses"][0]["sha256"], expected)

    def test_14_frozen_identities_documents_ast_and_no_target_solver(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), EXPECTED_ROOT_README_SHA256)
        for path, expected in [
            (ROOT / "src" / "typeb" / "transport" / "branch01_contact_m_h_rank_law.py", ROUND8_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第008轮任意m接触H验证.py", ROUND8_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-contact-m-h-rank-law.json", ROUND8_WITNESS_SHA256),
        ]:
            self.assertEqual(sha256(path), expected, str(path))
        theorem = ROOT / "文档" / "分支01" / "定理" / "接触外部块路径覆盖与全秩重数.md"
        thought = ROOT / "思维过程" / "分支01" / "第009轮-2026-12-11.md"
        self.assertTrue(theorem.is_file())
        self.assertTrue(thought.is_file())
        ast.parse(MODULE.read_text(encoding="utf-8"))
        ast.parse(INDEPENDENT.read_text(encoding="utf-8"))
        combined = MODULE.read_text(encoding="utf-8") + INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("ortools", combined)
        self.assertNotIn("data/polynomials", combined)
        self.assertNotIn("saved_target_compared\": True", combined)
        self.assertNotIn("if False", combined)
        independent = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertNotIn("open(", independent)


if __name__ == "__main__":
    unittest.main(verbosity=2)
