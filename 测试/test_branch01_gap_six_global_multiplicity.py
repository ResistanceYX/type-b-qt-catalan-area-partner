#!/usr/bin/env python3
from __future__ import annotations

import ast
import collections
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import branch01_gap_six_global_multiplicity as branch
from typeb.transport import branch01_residual_fixed_gap_fibers as residual
from typeb.transport import branch01_gap_five_token_fibers as gap5

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-gap-six-global-multiplicity.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第007轮gap六全局重数验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_gap_six_global_multiplicity.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
EXPECTED_WITNESS_SHA256 = "cc451b2615e98a94ece797ba909dba0731a860948b13e1789732145f672f3b74"
EXPECTED_MODULE_SHA256 = "4a1cff7641d75298e88e32a141f1473f9fcdc05f11c14d697b2406919e65cecb"
EXPECTED_INDEPENDENT_SHA256 = "838f41964ac1b48ebb037dfd395a042ad39721115a1c927b7cee4717b746ca04"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND6_WITNESS_SHA256 = "ce051c0b8fcd75c2a442dc9d7defb02c88dafd6c22704aad57492366ae9ecab1"
ROUND6_MODULE_SHA256 = "bd7edb0f973602bd068dc5dafe7816f7e325c97b0ebdae92d55c439624f42287"
ROUND6_INDEPENDENT_SHA256 = "2839d6c84fff3e1d3459ed77c524f743074a360539681016db7474922469f1f4"
ROUND5_WITNESS_SHA256 = "d8b893afcc4e3e278be5068ee9c337d10b47566368c84bd917211d120924420d"
ROUND4_WITNESS_SHA256 = "25d60b402c7d50bb00c26f4dc9ec2f9f7daa1222623da96ed58f4ba0320b3ecd"
ROUND3_WITNESS_SHA256 = "98a0b1df2b8a7e92c7ed312f9f08cc10dad52e6276262556b14555fa9aee9d27"
ROUND2_WITNESS_SHA256 = "a738875733903e007e0d93621c54ef6ff32ecf04ab19dfdec77755baf2def3f1"
ROUND1_WITNESS_SHA256 = "aa4808eaaa175f407c369c7266379400edf40b4f9447801c7049a29db1b499f4"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round007Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_unique_witness_metadata_scope_and_claims(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(len(self.raw), 82943)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 7))
        self.assertEqual(metadata["previous_round_commit"], branch.PREVIOUS_ROUND_COMMIT)
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "root_readme_modified",
                    "main_registry_modified", "full_repository_tests_run",
                    "cloud_operations_performed", "next_round_started",
                    "arbitrary_gap_closed_form_multiplicities_classified",
                    "natural_area_partner_constructed", "original_problem_solved"):
            self.assertFalse(metadata[key])
        for key in ("gap_five_to_noncontact_gap_six_bijection_classified",
                    "noncontact_gap_six_full_fibers_classified",
                    "noncontact_gap_six_sharp_maximum_classified",
                    "unified_external_token_bounds_classified",
                    "all_gap_six_cross_order_maximum_classified",
                    "periodic_contact_dominates_from_rank_five",
                    "old_max_conjecture_disproved"):
            self.assertTrue(metadata[key])
        self.assertEqual([row["id"] for row in self.result["arbitrary_order_theorems"]],
                         [f"B01-T{index:03d}" for index in range(38, 42)])

    def test_02_noncontact_gap5_bijection_words_and_order_three_boundary(self) -> None:
        checked = 0
        for n in range(3, 8):
            readings = list(branch.noncontact_readings(n))
            self.assertEqual(len(readings), (n - 1) * 2 ** (n - 3))
            words = set()
            for heavy, rows in readings:
                member = branch.noncontact_member(n, heavy, rows, True, n <= 5, True)
                member5 = gap5.gap5_member(n, heavy, rows, False)
                self.assertEqual(member["even_rows"], member5["even_rows"])
                self.assertEqual(set(member["zero_rows"]),
                                 set(member5["zero_rows"]) | {n - 1})
                self.assertEqual(member["area"], member5["area"] + 1)
                self.assertIn(member["skeleton"], branch.NONCONTACT_LABELS)
                words.add(member["word"])
                checked += 1
            self.assertEqual(len(words), len(readings))
        self.assertEqual(checked, 160)
        order_three = [branch.noncontact_member(3, 0, rows, True, True, True)
                       for rows in ((), (1,))]
        self.assertEqual({member["skeleton"] for member in order_three},
                         {"T(2,3,1)", "T(3,3,1)"})

    def test_03_actual_ballot_words_match_two_family_model_key_by_key(self) -> None:
        saved = {row["order"]: row for row in self.result["finite_actual_word_crosschecks"]}
        for n in range(1, 11):
            row = branch.actual_model_crosscheck(n)
            self.assertEqual(row, saved[n])
            self.assertEqual(row["actual_path_count"], math.comb(2 * n, n))
            self.assertEqual((row["missing_actual_words"], row["unexpected_model_words"],
                              row["missing_or_unexpected_keys"]), (0, 0, 0))
        self.assertEqual(sum(row["actual_path_count"] for row in saved.values()), 250952)
        self.assertEqual(sum(row["actual_gap_six_path_count"] for row in saved.values()), 3840)

    def test_04_complete_model_census_and_external_bounds(self) -> None:
        saved = {row["order"]: row for row in self.result["finite_model_census"]}
        for n in range(11, 17):
            row = branch.model_census(n)
            self.assertEqual(row, saved[n])
            self.assertEqual((row["global_bound_violations"],
                              row["external_bound_violations"]), (0, 0))
        self.assertEqual(sum(row["model_word_count"] for row in saved.values()), 602112)
        self.assertEqual(sum(row["distinct_key_count"] for row in saved.values()), 464608)
        maxima = {}
        for row in saved.values():
            for external_size, rank, size in row["external_rank_maximum_multiplicity"]:
                maxima[(external_size, rank)] = max(maxima.get((external_size, rank), 0), size)
        self.assertEqual(maxima[(1, 4)], 7)
        self.assertEqual(maxima[(2, 4)], 6)
        self.assertEqual(maxima[(3, 0)], 2)
        self.assertEqual(maxima[(3, 1)], 3)
        self.assertEqual(maxima[(4, 0)], 1)

    def test_05_noncontact_sharp_law_and_two_actual_gap5_preimages(self) -> None:
        for rank in range(11):
            fiber = branch.noncontact_sharp_family(rank, False)
            self.assertEqual(fiber["complete_noncontact_fiber_size"],
                             branch.noncontact_maximum(rank))
            self.assertLessEqual(len(fiber["gap_five_preimages"]), 2)
        fiber = branch.noncontact_sharp_family(4, False)
        self.assertEqual(fiber["heavy_starts"], [2, 6, 10, 14])
        self.assertEqual([row["size"] for row in fiber["gap_five_preimages"]], [3, 1])
        for preimage in fiber["gap_five_preimages"]:
            actual5 = gap5.gap5_fiber_from_key(18, preimage["area"], preimage["signature"], False)
            self.assertEqual(actual5["heavy_starts"], preimage["heavy_starts"])
            self.assertEqual(actual5["complete_actual_fiber_size"], preimage["size"])

    def test_06_low_rank_extrema_and_initial_values(self) -> None:
        rows = branch.low_rank_extrema(True)
        self.assertEqual(rows, self.result["selected_examples"]["low_rank_extrema"])
        self.assertEqual([row["complete_unrestricted_fiber_size"] for row in rows], [2, 3, 4])
        self.assertEqual([branch.global_maximum(rank) for rank in range(8)],
                         [2, 3, 4, 5, 7, 10, 15, 21])
        self.assertEqual([branch.noncontact_maximum(rank) for rank in range(6)],
                         [1, 2, 2, 3, 4, 5])

    def test_07_minimal_order_fourteen_rank_four_counterexample(self) -> None:
        fiber = branch.external_family(4, True, True)
        summary = branch.summarize_global_fiber(fiber, True)
        saved = self.result["selected_examples"]["minimal_counterexample"]
        for key in summary:
            self.assertEqual(summary[key], saved[key])
        self.assertEqual(fiber["complete_unrestricted_fiber_size"], 7)
        self.assertEqual((fiber["contact_size"], fiber["noncontact_size"]), (7, 0))
        self.assertEqual(fiber["sharp_global_bound"], 7)
        self.assertEqual(branch.old_conjectured_maximum(4), 6)
        labels = collections.Counter(residual.fast_skeleton(member["word"])["label"]
                                     for member in fiber["contact"]["members"])
        self.assertEqual(labels, {"N(2,1)+N(2,1)": 3, "N(2,1,2,1)": 2,
                                  "N(2,1)+T(2,1)": 2})
        for row in self.result["finite_model_census"]:
            if row["order"] < 14:
                self.assertEqual(row["old_conjecture_violations"], [])

    def test_08_double_hub_external_family(self) -> None:
        for rank in range(3, 9):
            fiber = branch.external_family(rank, False, False)
            self.assertEqual(fiber["complete_unrestricted_fiber_size"], 2 * rank - 1)
            self.assertEqual(fiber["external_zero_rows"], [3])
            self.assertEqual(fiber["noncontact_size"], 0)
            self.assertEqual(len(fiber["contact"]["internal_candidates"]), rank - 1)
        self.assertEqual(branch.external_family(3, True, True)["complete_unrestricted_fiber_size"], 5)

    def test_09_periodic_unrestricted_extrema_and_crossover(self) -> None:
        for rank in (3, 5, 6, 7):
            fiber = branch.periodic_family(rank, False)
            self.assertEqual(fiber["complete_unrestricted_fiber_size"], math.comb(rank, 2))
            self.assertEqual(fiber["noncontact_size"], 0)
        for rank in range(3, 101):
            self.assertEqual(branch.global_maximum(rank),
                             max(rank + 2, 2 * rank - 1, math.comb(rank, 2)))
            self.assertEqual(branch.global_maximum(rank) == math.comb(rank, 2), rank >= 5)

    def test_10_high_rank_replays_do_not_fake_complete_enumeration(self) -> None:
        saved = {row["rank"]: row for row in self.result["formula_replays"]}
        for rank in (10, 25, 100, 1000):
            row = branch.formula_replay(rank)
            self.assertEqual(row, saved[rank])
            self.assertFalse(row["complete_extremal_fibers_enumerated"])
            self.assertTrue(row["arbitrary_rank_loss_constructions_checked"])
        self.assertEqual(saved[1000]["global_maximum"], 499500)
        self.assertEqual(saved[1000]["periodic_contact_term"], 499500)
        self.assertEqual(saved[1000]["double_hub_external_term"], 1999)

    def test_11_selected_examples_and_noncontact_summary(self) -> None:
        selected = branch.selected_examples()
        self.assertEqual(selected, self.result["selected_examples"])
        self.assertEqual(selected["periodic_rank_five_unrestricted_extremum"]
                         ["complete_unrestricted_fiber_size"], 10)
        self.assertEqual(selected["noncontact_rank_four_sharp_fiber"]
                         ["complete_noncontact_fiber_size"], 4)
        self.assertTrue(selected["minimal_counterexample"]["minimal_counterexample_to_old_conjecture"])

    def test_12_four_end_byte_identity(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH="src")
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_gap_six_global_multiplicity"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gap_six_global_multiplicity"],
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
        self.assertTrue(registry["snapshot"]["all_gap_six_cross_order_maximum_classified"])
        self.assertTrue(registry["snapshot"]["noncontact_gap_six_sharp_maximum_classified"])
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
                        EXPECTED_WITNESS_SHA256 if index <= 41 else
                        "57547763c4e851ea9b16b2af4eaaa81a04d5df56c104374d6286bdf73b9e2592" if index <= 45 else
                        "0b37dea99688162f0f03f8748f49a3f29287e86b5719d41d20ab5c53610dd22c" if index <= 49 else
                        "f741bdfb8df928773fbfb643da94634def39e61ce517816d9e09e3713b46c2a6")
            self.assertEqual(claim["witnesses"][0]["sha256"], expected)

    def test_14_frozen_identities_documents_ast_and_no_target_solver(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), EXPECTED_ROOT_README_SHA256)
        for path, expected in [
            (ROOT / "src" / "typeb" / "transport" / "branch01_periodic_run_tiles.py", ROUND6_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第006轮周期run瓦片验证.py", ROUND6_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-periodic-run-tiles.json", ROUND6_WITNESS_SHA256),
        ]:
            self.assertEqual(sha256(path), expected, str(path))
        theorem = ROOT / "文档" / "分支01" / "定理" / "gap六非接触双射与全局尖锐重数.md"
        thought = ROOT / "思维过程" / "分支01" / "第007轮-2026-12-11.md"
        self.assertTrue(theorem.is_file())
        self.assertTrue(thought.is_file())
        ast.parse(MODULE.read_text(encoding="utf-8"))
        ast.parse(INDEPENDENT.read_text(encoding="utf-8"))
        combined = MODULE.read_text(encoding="utf-8") + INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("ortools", combined)
        self.assertNotIn("data/polynomials", combined)
        self.assertNotIn("saved_target_compared\": True", combined)
        independent = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertNotIn("open(", independent)


if __name__ == "__main__":
    unittest.main(verbosity=2)
