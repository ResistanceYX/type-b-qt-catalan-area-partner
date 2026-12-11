#!/usr/bin/env python3
from __future__ import annotations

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

from typeb.transport import branch01_periodic_run_tiles as branch
from typeb.transport import branch01_residual_fixed_gap_fibers as previous

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-periodic-run-tiles.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第006轮周期run瓦片验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_periodic_run_tiles.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
EXPECTED_WITNESS_SHA256 = "ce051c0b8fcd75c2a442dc9d7defb02c88dafd6c22704aad57492366ae9ecab1"
EXPECTED_MODULE_SHA256 = "bd7edb0f973602bd068dc5dafe7816f7e325c97b0ebdae92d55c439624f42287"
EXPECTED_INDEPENDENT_SHA256 = "2839d6c84fff3e1d3459ed77c524f743074a360539681016db7474922469f1f4"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND5_WITNESS_SHA256 = "d8b893afcc4e3e278be5068ee9c337d10b47566368c84bd917211d120924420d"
ROUND5_MODULE_SHA256 = "ef9ea59d37625c98df82cb73174bfbdc590d7670069e4e4157145a56f27468c3"
ROUND5_INDEPENDENT_SHA256 = "80e63694a847f17914d13442adfd680fae9a70af22d4ee7c7f5ae1ea5f95c30e"
ROUND4_WITNESS_SHA256 = "25d60b402c7d50bb00c26f4dc9ec2f9f7daa1222623da96ed58f4ba0320b3ecd"
ROUND4_MODULE_SHA256 = "075615e48fc0519bec58d41948f4078b39e4b2d6eb3fc18684f29382698ee6da"
ROUND4_INDEPENDENT_SHA256 = "fb56f5bd4e0a794b1f84742dc6c32d659dbc4b92a0b36abf740ccdf72eef3474"
ROUND3_WITNESS_SHA256 = "98a0b1df2b8a7e92c7ed312f9f08cc10dad52e6276262556b14555fa9aee9d27"
ROUND3_MODULE_SHA256 = "e7bf4e94cd63eec84dd6ae2b4eb1bf4adc1c29c5ff5e3fb9b49dec8ea2db3d3d"
ROUND3_INDEPENDENT_SHA256 = "9fecee1b639e85d72eca3d4698c5bbc630b03cd363666bb1265440d91dbb8a98"
ROUND2_WITNESS_SHA256 = "a738875733903e007e0d93621c54ef6ff32ecf04ab19dfdec77755baf2def3f1"
ROUND2_MODULE_SHA256 = "3171447137679e72bf16a7a853f61393af5b83f1f074fbeaa2fc913646f6aae9"
ROUND2_INDEPENDENT_SHA256 = "c3a070f3a0fc53967e34b85c7d5eb2fa09b58813a36c4dd608ee235588869ef8"
ROUND1_WITNESS_SHA256 = "aa4808eaaa175f407c369c7266379400edf40b4f9447801c7049a29db1b499f4"
ROUND1_MODULE_SHA256 = "22e34f348addb19524d356aca5785e9fd9f3a5664e819826b012561c15c8b518"
ROUND1_INDEPENDENT_SHA256 = "0132b12c7f074d409a2e71716f67dbb082955cae871f918a2f61892022b50f01"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round006Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_unique_witness_canonical_bytes_and_scope(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(len(self.raw), 20768)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 6))
        self.assertEqual(metadata["previous_round_commit"], branch.PREVIOUS_ROUND_COMMIT)
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "root_readme_modified",
                    "main_registry_modified", "full_repository_tests_run",
                    "cloud_operations_performed", "next_round_started",
                    "all_gap_six_cross_order_maximum_classified",
                    "arbitrary_gap_closed_form_multiplicities_classified",
                    "original_problem_solved"):
            self.assertFalse(metadata[key])
        for key in ("run_local_signature_calculus_classified",
                    "periodic_run_tile_classification_proved",
                    "whole_periodic_R_group_classified",
                    "arbitrary_rank_unrestricted_periodic_contact_only"):
            self.assertTrue(metadata[key])
        self.assertEqual([row["id"] for row in self.result["arbitrary_order_theorems"]],
                         [f"B01-T{index:03d}" for index in range(34, 38)])

    def test_02_run_local_signature_decomposition(self) -> None:
        rows = [branch.run_decomposition_census(n) for n in range(1, 9)]
        self.assertEqual(rows, self.result["finite_run_decomposition_census"])
        self.assertEqual(sum(row["actual_path_count"] for row in rows), 17576)
        self.assertEqual(sum(row["positive_loss_run_count"] for row in rows), 22254)
        self.assertEqual(sum(row["even_or_zero_row_mismatches"] for row in rows), 0)
        record = branch.run_signature_decomposition("NNEE")
        self.assertEqual(record["loss_vector"], [1, 0])
        self.assertEqual(record["even_rows"], [0])
        self.assertEqual(record["zero_rows"], [0, 1])
        self.assertEqual(record["runs"][0]["local_word"], "NNEE")
        self.assertEqual(sum(record["loss_vector"]) - len(record["even_rows"]), 0)

    def test_03_finite_bounds_and_fourteen_nine_five_tile_counts(self) -> None:
        table = branch.periodic_tile_table()
        self.assertEqual(table, self.result["periodic_tile_classification"])
        self.assertEqual(table["tested_candidate_count"], 613)
        self.assertEqual(table["fitted_local_candidate_count"], 217)
        self.assertEqual(len(table["all_even_preserving_tiles"]), 14)
        self.assertEqual(table["start_legal_tile_count"], 9)
        self.assertEqual(table["exact_target_tile_count"], 5)
        self.assertEqual(table["proved_bounds"],
                         {"maximum_even_rows_per_run": 4,
                          "maximum_non_even_positive_rows_per_run": 6,
                          "maximum_positive_run_length": 10,
                          "maximum_loss_value": 7})
        self.assertEqual(table["mass_six_assemblies_with_at_most_one_terminal_tau"],
                         [[3, 3], [1, 5], [6]])

    def test_04_phase_exclusion_target_tiles_and_mass_four_near_miss(self) -> None:
        table = branch.periodic_tile_table()
        tiles = table["all_even_preserving_tiles"]
        phase_one = [row for row in tiles if row["phase"] == 1]
        self.assertEqual(len(phase_one), 5)
        self.assertTrue(all(not row["start_legal"] for row in phase_one))
        legal = [row for row in tiles if row["start_legal"]]
        self.assertEqual(table["positive_tile_masses"], [1, 3, 4, 5, 6])
        exact = [row for row in legal if row["exact_target_tile"]]
        self.assertTrue(all(not row["external_zero_rows"] for row in exact))
        near = [row for row in legal if row["mass"] == 4]
        self.assertEqual([(row["run"], row["external_zero_rows"]) for row in near],
                         [([1, 3, 1], [2])])
        self.assertNotIn(2, table["positive_tile_masses"])
        merged = [row for row in exact if row["mass"] == 6]
        self.assertEqual({tuple(row["run"]) for row in merged},
                         {(1, 2, 1, 1, 2, 1), (1, 2, 1, 1, 2, 1, 1)})

    def test_05_all_H_pairs_have_target_signature_and_contact_skeletons(self) -> None:
        checked = 0
        for rank in range(3, 9):
            n, rows, closure = branch.periodic_parameters(rank)
            words = set()
            for pair in itertools.combinations(range(1, n, 3), 2):
                member = branch.periodic_member(rank, "H", pair, rank == 3)
                self.assertEqual(member["even_rows"], list(rows))
                self.assertEqual(member["zero_rows"], sorted(closure))
                self.assertEqual(member["area"], rank + 6)
                self.assertIn(member["skeleton"], previous.CONTACT_LABELS)
                self.assertEqual(sum(member["residual_losses"]), 6)
                words.add(member["word"])
                checked += 1
            self.assertEqual(len(words), math.comb(rank, 2))
        self.assertEqual(checked, sum(math.comb(rank, 2) for rank in range(3, 9)))

    def test_06_Q_words_preserve_R_but_have_extra_zero_rows(self) -> None:
        checked = 0
        for rank in range(3, 11):
            n, rows, closure = branch.periodic_parameters(rank)
            signatures = set()
            target = branch.periodic_member(rank, "H", (1, 4))
            for heavy in range(2, n - 2, 3):
                member = branch.periodic_member(rank, "Q", heavy)
                expected = set(closure) | {heavy, heavy + 3, n - 1}
                self.assertEqual(member["even_rows"], list(rows))
                self.assertEqual(set(member["zero_rows"]), expected)
                self.assertNotEqual(member["signature"], target["signature"])
                self.assertEqual(member["skeleton"],
                                 "T(3,2,1,1)" if heavy == n - 4 else "N(3,2,1)+tau")
                self.assertEqual(sum(member["residual_losses"]), 6)
                signatures.add(tuple(member["signature"]))
                checked += 1
            self.assertEqual(len(signatures), rank - 1)
        self.assertEqual(checked, sum(range(2, 10)))

    def test_07_complete_periodic_group_formulas(self) -> None:
        for rank in range(3, 11):
            group = branch.periodic_r_group(rank)
            self.assertEqual(group["predicted_and_constructed_word_count"],
                             math.comb(rank, 2) + rank - 1)
            self.assertEqual(group["complete_actual_key_count"], rank)
            self.assertEqual(group["target_complete_unrestricted_fiber_size"],
                             math.comb(rank, 2))
            self.assertEqual(group["exceptional_Q_singleton_key_count"], rank - 1)
            self.assertTrue(group["all_exceptional_Q_keys_avoid_target"])
            target_rows = [row for row in group["key_rows"] if row["is_periodic_target_key"]]
            self.assertEqual(len(target_rows), 1)
            self.assertEqual(target_rows[0]["kind_histogram"], [["H", math.comb(rank, 2)]])
            self.assertTrue(all(row["fiber_size"] == 1 for row in group["key_rows"]
                                if not row["is_periodic_target_key"]))

    def test_08_full_residual_audits_match_predicted_groups(self) -> None:
        saved = {row["rank"]: row for row in self.result["finite_complete_periodic_R_group_audits"]}
        for rank in (3, 4, 6):
            audit = branch.actual_periodic_group_audit(rank)
            self.assertEqual(audit, saved[rank])
            self.assertEqual(audit["unexpected_or_missing_residual_members"], 0)
            self.assertTrue(audit["whole_periodic_R_group_matched"])
            self.assertTrue(audit["finite_audit_not_used_as_arbitrary_rank_proof"])
        self.assertEqual([saved[rank]["target_complete_unrestricted_fiber_size"]
                          for rank in range(3, 11)], [3, 6, 10, 15, 21, 28, 36, 45])
        self.assertEqual(sum(row["fitted_residual_candidate_count"] for row in saved.values()),
                         321438)

    def test_09_new_target_group_equals_old_contact_family(self) -> None:
        for rank in (3, 6, 7):
            old = previous.periodic_contact_fiber(rank, False, True)
            new = branch.periodic_r_group(rank, True)
            target = next(row for row in new["key_rows"] if row["is_periodic_target_key"])
            self.assertEqual(set(target["words"]),
                             {member["word"] for member in old["members"]})
            self.assertEqual(len(target["words"]), math.comb(rank, 2))
            self.assertEqual(set(target["skeletons"]) <= previous.CONTACT_LABELS, True)

    def test_10_high_rank_formula_replays_are_not_finite_audits(self) -> None:
        saved = {row["rank"]: row for row in self.result["periodic_formula_replays"]}
        for rank in (25, 100, 1000):
            row = branch.periodic_formula_replay(rank)
            self.assertEqual(row, saved[rank])
            self.assertFalse(row["complete_group_readings_enumerated"])
            self.assertEqual(row["representative_check_level"],
                             "linear_loss_area_signature_skeleton_checked")
            self.assertEqual(row["whole_R_group_word_count"], math.comb(rank, 2) + rank - 1)
            self.assertEqual(row["target_complete_unrestricted_fiber_size"], math.comb(rank, 2))
            self.assertTrue(row["arbitrary_rank_unrestricted_target_uniqueness"])
        self.assertEqual(saved[1000]["whole_R_group_word_count"], 500499)
        self.assertEqual(saved[1000]["target_complete_unrestricted_fiber_size"], 499500)

    def test_11_selected_rank_three_group_and_rank_six_summary(self) -> None:
        selected = branch.selected_examples()
        self.assertEqual(selected, self.result["selected_examples"])
        rank3 = selected["rank_three_complete_R_group_with_words"]
        self.assertEqual(rank3["predicted_and_constructed_word_count"], 5)
        self.assertEqual(rank3["complete_actual_key_count"], 3)
        self.assertEqual(len({word for row in rank3["key_rows"] for word in row["words"]}), 5)
        self.assertEqual(selected["rank_six_complete_R_group_summary"]
                         ["target_complete_unrestricted_fiber_size"], 15)
        self.assertTrue(selected["rank_three_is_smallest_nontrivial_periodic_group"])

    def test_12_four_end_byte_identity(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH="src")
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_periodic_run_tiles"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_periodic_run_tiles"],
            [sys.executable, str(INDEPENDENT)],
            [sys.executable, "-O", str(INDEPENDENT)],
        ]
        for command in commands:
            with self.subTest(command=command):
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True)
                self.assertEqual(completed.stderr, b"")
                self.assertEqual(completed.stdout, self.raw)

    def test_13_no_overwrite_tamper_rejection_and_cumulative_registry(self) -> None:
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
        self.assertTrue(registry["snapshot"]["run_local_signature_calculus_classified"])
        self.assertTrue(registry["snapshot"]["periodic_run_tile_classification_proved"])
        self.assertTrue(registry["snapshot"]["whole_periodic_R_group_classified"])
        self.assertTrue(registry["snapshot"]["arbitrary_rank_unrestricted_periodic_contact_only"])
        self.assertTrue(registry["snapshot"]["all_gap_six_cross_order_maximum_classified"])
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
                        EXPECTED_WITNESS_SHA256 if index <= 37 else
                        "cc451b2615e98a94ece797ba909dba0731a860948b13e1789732145f672f3b74" if index <= 41 else
                        "57547763c4e851ea9b16b2af4eaaa81a04d5df56c104374d6286bdf73b9e2592" if index <= 45 else
                        "0b37dea99688162f0f03f8748f49a3f29287e86b5719d41d20ab5c53610dd22c" if index <= 49 else
                        "f741bdfb8df928773fbfb643da94634def39e61ce517816d9e09e3713b46c2a6")
            self.assertEqual(claim["witnesses"][0]["sha256"], expected)

    def test_14_frozen_identities_documents_and_no_target_solver(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), EXPECTED_ROOT_README_SHA256)
        for path, expected in [
            (ROOT / "src" / "typeb" / "transport" / "branch01_residual_fixed_gap_fibers.py", ROUND5_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第005轮剩余损失纤维验证.py", ROUND5_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-residual-fixed-gap-fibers.json", ROUND5_WITNESS_SHA256),
            (ROOT / "src" / "typeb" / "transport" / "branch01_multi_h_signature_fibers.py", ROUND4_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第004轮多H签名纤维验证.py", ROUND4_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-multi-h-signature-fibers.json", ROUND4_WITNESS_SHA256),
            (ROOT / "src" / "typeb" / "transport" / "branch01_gap_five_token_fibers.py", ROUND3_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第003轮gap五令牌纤维验证.py", ROUND3_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-gap-five-token-fibers.json", ROUND3_WITNESS_SHA256),
            (ROOT / "src" / "typeb" / "transport" / "branch01_fixed_gap_cores.py", ROUND2_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第002轮固定gap核心验证.py", ROUND2_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-fixed-gap-cores.json", ROUND2_WITNESS_SHA256),
            (ROOT / "src" / "typeb" / "transport" / "branch01_gap_three_h_fibers.py", ROUND1_MODULE_SHA256),
            (ROOT / "测试" / "只读分支01第001轮gap三H纤维验证.py", ROUND1_INDEPENDENT_SHA256),
            (ROOT / "见证" / "运输" / "branch01-gap-three-h-fibers.json", ROUND1_WITNESS_SHA256),
        ]:
            self.assertEqual(sha256(path), expected, str(path))
        theorem = ROOT / "文档" / "分支01" / "定理" / "周期run瓦片与任意秩unrestricted唯一性.md"
        thought = ROOT / "思维过程" / "分支01" / "第006轮-2026-12-11.md"
        self.assertTrue(theorem.is_file())
        self.assertTrue(thought.is_file())
        combined = MODULE.read_text(encoding="utf-8") + INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("ortools", combined)
        self.assertNotIn("data/polynomials", combined)
        self.assertNotIn("saved_target_compared\": True", combined)
        independent = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertNotIn("Path(", independent)
        self.assertNotIn("open(", independent)


if __name__ == "__main__":
    unittest.main(verbosity=2)
