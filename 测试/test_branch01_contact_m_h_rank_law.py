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

from typeb.transport import branch01_contact_m_h_rank_law as branch
from typeb.transport import branch01_gap_six_global_multiplicity as round7
from typeb.transport import branch01_residual_fixed_gap_fibers as residual

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-contact-m-h-rank-law.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第008轮任意m接触H验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_contact_m_h_rank_law.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
EXPECTED_WITNESS_SHA256 = "57547763c4e851ea9b16b2af4eaaa81a04d5df56c104374d6286bdf73b9e2592"
EXPECTED_MODULE_SHA256 = "3a972e30cccb013956b34e7abca99504e63067e878b19e1e15be79b370a4bf23"
EXPECTED_INDEPENDENT_SHA256 = "98846709ba051f9a06b9d356fc7dbd06595fbbd97eaae041776fec794035b885"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND7_WITNESS_SHA256 = "cc451b2615e98a94ece797ba909dba0731a860948b13e1789732145f672f3b74"
ROUND7_MODULE_SHA256 = "4a1cff7641d75298e88e32a141f1473f9fcdc05f11c14d697b2406919e65cecb"
ROUND7_INDEPENDENT_SHA256 = "838f41964ac1b48ebb037dfd395a042ad39721115a1c927b7cee4717b746ca04"
ROUND6_WITNESS_SHA256 = "ce051c0b8fcd75c2a442dc9d7defb02c88dafd6c22704aad57492366ae9ecab1"
ROUND5_WITNESS_SHA256 = "d8b893afcc4e3e278be5068ee9c337d10b47566368c84bd917211d120924420d"
ROUND4_WITNESS_SHA256 = "25d60b402c7d50bb00c26f4dc9ec2f9f7daa1222623da96ed58f4ba0320b3ecd"
ROUND3_WITNESS_SHA256 = "98a0b1df2b8a7e92c7ed312f9f08cc10dad52e6276262556b14555fa9aee9d27"
ROUND2_WITNESS_SHA256 = "a738875733903e007e0d93621c54ef6ff32ecf04ab19dfdec77755baf2def3f1"
ROUND1_WITNESS_SHA256 = "aa4808eaaa175f407c369c7266379400edf40b4f9447801c7049a29db1b499f4"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round008Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_unique_witness_metadata_scope_and_claims(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(len(self.raw), 61062)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 8))
        self.assertEqual(metadata["previous_round_commit"], branch.PREVIOUS_ROUND_COMMIT)
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "root_readme_modified",
                    "main_registry_modified", "full_repository_tests_run",
                    "cloud_operations_performed", "next_round_started",
                    "simple_threshold_claimed_optimal",
                    "unrestricted_gap_three_m_classified_for_m_at_least_three",
                    "arbitrary_gap_closed_form_multiplicities_classified",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key])
        for key in ("arbitrary_contact_m_h_family_classified",
                    "contact_m_h_two_power_skeletons_proved",
                    "contact_m_h_exact_rank_count_proved",
                    "contact_m_h_full_subfamily_fibers_classified",
                    "contact_m_h_external_vandermonde_bound_proved",
                    "contact_m_h_eventual_sharp_binomial_law_proved",
                    "contact_m_h_explicit_sufficient_threshold_proved"):
            self.assertTrue(metadata[key])
        self.assertEqual([row["id"] for row in self.result["arbitrary_order_theorems"]],
                         [f"B01-T{index:03d}" for index in range(42, 46)])

    def test_02_contact_labels_minimal_words_and_exact_rank_counts(self) -> None:
        for core_count in range(1, 7):
            labels = branch.contact_labels(core_count)
            self.assertEqual(len(labels), 2 ** core_count)
            n = 2 * core_count
            heavy = tuple(range(0, n, 2))
            member = branch.contact_member(n, core_count, heavy, (), True)
            self.assertEqual(member["skeleton"], "T(" + ",".join(["2", "1"] * core_count) + ")")
            self.assertEqual(branch.contact_total_count(n, core_count), 1)
            self.assertEqual(sum(branch.contact_rank_count(n, core_count, rank)
                                 for rank in range(n)), 1)
            self.assertEqual(branch.decode_contact(member["word"], core_count), (heavy, ()))
        for core_count in range(1, 6):
            for n in range(2 * core_count, 2 * core_count + 5):
                total = sum(len(list(branch.contact_readings(n, core_count)))
                            for _ in [0])
                self.assertEqual(total, branch.contact_total_count(n, core_count))

    def test_03_complete_reading_census_matches_saved_witness(self) -> None:
        saved = {(row["core_count"], row["order"]): row
                 for row in self.result["finite_contact_reading_census"]}
        for core_count, n in branch.CENSUS_SPECS:
            with self.subTest(core_count=core_count, order=n):
                row = branch.reading_census(n, core_count,
                                            n <= branch.FULL_INVERSE_MAX_ORDERS[core_count])
                self.assertEqual(row, saved[(core_count, n)])
                self.assertEqual((row["inverse_or_vandermonde_bound_violations"],
                                  row["sharp_criterion_violations"]), (0, 0))
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["census_reading_count"], 40256)
        self.assertEqual(summary["census_distinct_key_count"], 33520)
        self.assertEqual(summary["full_inverse_key_count"], 28830)
        self.assertEqual(summary["skeleton_label_coverage_by_core_count"],
                         {"1": 2, "2": 4, "3": 8, "4": 16, "5": 32})

    def test_04_actual_ballot_word_crosschecks(self) -> None:
        saved = {row["order"]: row for row in self.result["finite_actual_word_crosschecks"]}
        for n in branch.ACTUAL_AUDIT_ORDERS:
            row = branch.actual_contact_word_crosscheck(n)
            self.assertEqual(row, saved[n])
            self.assertEqual(row["actual_path_count"], math.comb(2 * n, n))
            for item in row["contact_crosschecks"]:
                self.assertEqual((item["missing_actual_words"],
                                  item["unexpected_actual_words"]), (0, 0))
                self.assertEqual(item["actual_contact_word_count"],
                                 item["predicted_contact_word_count"])
        self.assertEqual(sum(row["actual_path_count"] for row in saved.values()), 66196)
        self.assertEqual(self.result["evidence_summary"]["actual_contact_word_count_by_core_count"],
                         {"1": 1024, "2": 672, "3": 160, "4": 10})

    def test_05_two_core_family_is_exactly_the_round_five_contact_reading(self) -> None:
        total = 0
        for n in range(4, 13):
            expected = list(residual.contact_readings(n))
            actual = list(branch.contact_readings(n, 2))
            self.assertEqual(actual, expected)
            self.assertEqual(len(actual), branch.contact_total_count(n, 2))
            total += len(actual)
        self.assertEqual(total, 11520)
        self.assertEqual(set(branch.contact_labels(2)), set(residual.CONTACT_LABELS))

    def test_06_complete_inverse_and_tight_double_hub_vandermonde_bound(self) -> None:
        fiber = branch.contact_fiber_from_key(
            14, 2, 10, (2, 5, 9, 12, 15, 18, 21, 24, 27), False, False)
        self.assertEqual(fiber["complete_contact_subfamily_fiber_size"], 7)
        self.assertEqual((fiber["rank"], len(fiber["internal_candidates"]),
                          len(fiber["external_candidates"])), (4, 3, 2))
        self.assertEqual(fiber["vandermonde_tight_count_bound"], 7)
        self.assertEqual(fiber["universal_external_rank_bound"], 60)
        old = round7.external_family(4, False, False)
        self.assertEqual(fiber["heavy_start_tuples"],
                         [member["heavy_starts"] for member in old["contact"]["members"]])
        self.assertEqual(branch.external_vandermonde_bound(4, 3, 2, 2), 7)
        self.assertEqual(branch.external_vandermonde_bound(4, 4, 2, 2), 9)

    def test_07_periodic_full_contact_fibers(self) -> None:
        for core_count in range(1, 6):
            for rank in range(core_count, core_count + 3):
                with self.subTest(core_count=core_count, rank=rank):
                    fiber = branch.periodic_contact_fiber(core_count, rank, False, False)
                    n, rows, candidates = branch.periodic_parameters(core_count, rank)
                    self.assertEqual(fiber["order"], n)
                    self.assertEqual(fiber["even_rows"], list(rows))
                    self.assertEqual(fiber["candidate_starts"], list(candidates))
                    self.assertEqual(fiber["complete_contact_subfamily_fiber_size"],
                                     math.comb(rank, core_count))
                    self.assertEqual(fiber["heavy_start_tuples"],
                                     [list(x) for x in itertools.combinations(candidates, core_count)])

    def test_08_sharp_criterion_and_explicit_sufficient_threshold(self) -> None:
        saved = self.result["sharp_criterion_thresholds"]
        self.assertEqual(saved, [branch.threshold_row(m) for m in branch.THRESHOLD_CORE_COUNTS])
        self.assertEqual([row["first_rank_satisfying_general_external_criterion"]
                          for row in saved[:5]], [4, 20, 48, 87, 137])
        for core_count in range(1, 16):
            sufficient = branch.simple_sufficient_rank(core_count)
            self.assertTrue(branch.sharp_criterion(sufficient, core_count))
            self.assertGreater(2 * math.comb(sufficient, core_count),
                               math.comb(sufficient + 4 * core_count, core_count))
        self.assertFalse(self.result["metadata"]["simple_threshold_claimed_optimal"])

    def test_09_high_rank_replays_do_not_fake_complete_enumeration(self) -> None:
        saved = {(row["core_count"], row["rank"]): row
                 for row in self.result["periodic_formula_replays"]}
        for core_count in range(1, 6):
            row = branch.periodic_formula_replay(core_count, 1000, False)
            self.assertEqual(row, saved[(core_count, 1000)])
            self.assertFalse(row["complete_fiber_enumerated"])
            self.assertEqual(row["representative_check_level"],
                             "linear_loss_word_area_signature_skeleton_checked")
            self.assertTrue(row["sharp_criterion_applies"])
        for core_count in range(1, 6):
            row = branch.periodic_formula_replay(core_count, core_count, True)
            self.assertTrue(row["complete_fiber_enumerated"])
            self.assertEqual(row["complete_contact_subfamily_fiber_size"], 1)

    def test_10_selected_examples_and_label_coverage(self) -> None:
        selected = branch.selected_examples()
        self.assertEqual(selected, self.result["selected_examples"])
        self.assertEqual(selected["three_core_periodic_rank_five"]
                         ["complete_contact_subfamily_fiber_size"], 10)
        self.assertEqual(selected["round_seven_double_hub_in_general_framework"]
                         ["vandermonde_tight_count_bound"], 7)
        self.assertEqual(len(selected["minimal_order_terminal_contact_words"]), 5)

    def test_11_evidence_summary_and_scope_boundary(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertTrue(summary["finite_audits_are_not_the_arbitrary_m_proof"])
        self.assertTrue(summary["simple_sufficient_threshold_is_not_claimed_optimal"])
        self.assertEqual(summary["inverse_or_vandermonde_bound_violations"], 0)
        self.assertEqual(summary["sharp_criterion_violations"], 0)
        self.assertIn("does not classify unrestricted gap-(3m) fibers for m>=3",
                      self.result["scope_boundary"])

    def test_12_four_end_byte_identity(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH="src")
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_contact_m_h_rank_law"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_contact_m_h_rank_law"],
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
        self.assertTrue(registry["snapshot"]["contact_m_h_eventual_sharp_binomial_law_proved"])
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
                        EXPECTED_WITNESS_SHA256 if index <= 45 else
                        "0b37dea99688162f0f03f8748f49a3f29287e86b5719d41d20ab5c53610dd22c" if index <= 49 else
                        "f741bdfb8df928773fbfb643da94634def39e61ce517816d9e09e3713b46c2a6")
            self.assertEqual(claim["witnesses"][0]["sha256"], expected)

    def test_14_frozen_identities_documents_ast_and_no_target_solver(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), EXPECTED_ROOT_README_SHA256)
        for path, expected in [
            (ROOT / "src" / "typeb" / "transport" / "branch01_gap_six_global_multiplicity.py", ROUND7_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第007轮gap六全局重数验证.py", ROUND7_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-gap-six-global-multiplicity.json", ROUND7_WITNESS_SHA256),
        ]:
            self.assertEqual(sha256(path), expected, str(path))
        theorem = ROOT / "文档" / "分支01" / "定理" / "任意m接触H核心与二项式秩定律.md"
        thought = ROOT / "思维过程" / "分支01" / "第008轮-2026-12-11.md"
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
