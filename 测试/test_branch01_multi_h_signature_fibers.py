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

from typeb.transport import branch01_multi_h_signature_fibers as branch
from typeb.transport import branch01_gap_five_token_fibers as previous

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-multi-h-signature-fibers.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第004轮多H签名纤维验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_multi_h_signature_fibers.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
EXPECTED_WITNESS_SHA256 = "25d60b402c7d50bb00c26f4dc9ec2f9f7daa1222623da96ed58f4ba0320b3ecd"
EXPECTED_MODULE_SHA256 = "075615e48fc0519bec58d41948f4078b39e4b2d6eb3fc18684f29382698ee6da"
EXPECTED_INDEPENDENT_SHA256 = "fb56f5bd4e0a794b1f84742dc6c32d659dbc4b92a0b36abf740ccdf72eef3474"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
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


def even_descent_count(word: str) -> int:
    return sum((index + 1) % 2 == 0 and word[index:index + 2] == "NE"
               for index in range(len(word) - 1))


class Branch01Round004Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_unique_witness_canonical_bytes_and_scope(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(len(self.raw), 74417)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 4))
        self.assertEqual(metadata["previous_round_commit"], branch.PREVIOUS_ROUND_COMMIT)
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "root_readme_modified",
                    "main_registry_modified", "full_repository_tests_run",
                    "cloud_operations_performed", "next_round_started",
                    "all_gap_six_unrestricted_actual_fibers_classified",
                    "original_problem_solved"):
            self.assertFalse(metadata[key])
        self.assertTrue(metadata["multi_h_signature_calculus_classified"])
        self.assertTrue(metadata["double_h_subfamily_full_descent_fibers_classified"])
        self.assertTrue(metadata["cross_skeleton_collisions_explicitly_retained"])

    def test_02_gap_six_core_table_and_evidence_totals(self) -> None:
        rows = self.result["finite_complete_actual_gap_six_census"]
        labels = set(dict(rows[-1]["gap_six_skeleton_histogram"]))
        self.assertEqual(labels, {
            "T(3,3,1)", "T(2,3,1)", "T(3,2,1,1)", "T(2,2,1,1)",
            "N(2,1,2,1)", "T(2,1,2,1)", "N(3,2,1)+tau", "N(2,2,1)+tau",
            "N(2,1)+N(2,1)", "N(2,1)+T(2,1)"})
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["full_ballot_path_count"], 250952)
        self.assertEqual(summary["gap_six_path_count"], 3840)
        self.assertEqual(summary["double_h_actual_path_count"], 1023)
        self.assertEqual(summary["double_h_actual_key_count"], 979)
        self.assertEqual(summary["cross_skeleton_key_count"], 191)
        self.assertEqual(summary["double_h_reading_count"], 274431)
        self.assertEqual(summary["double_h_model_key_count"], 237212)
        self.assertEqual(summary["unexpected_or_missing_double_h_words"], 0)

    def test_03_multi_h_strict_inverse_and_illegal_readings(self) -> None:
        rows = self.result["finite_multi_h_strict_inverse_replays"]
        self.assertEqual(sum(row["strict_inverse_checked_reading_count"] for row in rows), 3386)
        example = self.result["selected_examples"]["three_h_core_example"]
        member = branch.multi_h_member(8, (0, 3, 6), (), True)
        self.assertEqual(member["word"], example["word"])
        self.assertEqual(branch.decode_multi_h(member["word"], 3, True), ((0, 3, 6), ()))
        self.assertEqual((member["area"], member["area"] - even_descent_count(member["word"])), (9, 9))
        for arguments in ((8, (0, 2), ()), (8, (0, 3), (2,)), (8, (0, 3), (0,))):
            with self.subTest(arguments=arguments), self.assertRaises(branch.VerificationError):
                branch.multi_h_record(*arguments)

    def test_04_actual_double_h_decoding_and_key_inverse(self) -> None:
        expected_paths = [1, 6, 24, 80, 240, 672]
        expected_keys = [1, 6, 24, 79, 232, 637]
        rows = self.result["finite_complete_actual_gap_six_census"][4:]
        self.assertEqual([row["double_h_path_count"] for row in rows], expected_paths)
        self.assertEqual([row["double_h_key_count"] for row in rows], expected_keys)
        for n in range(5, 9):
            replay = branch.actual_gap6_census(n)
            self.assertEqual(replay, self.result["finite_complete_actual_gap_six_census"][n - 1])
        self.assertEqual(sum(row["unexpected_or_missing_double_h_words"] for row in rows), 0)

    def test_05_model_fibers_inverse_and_rank_histograms(self) -> None:
        expected_max = [1, 1, 1, 2, 2, 3]
        for index, n in enumerate(range(5, 11)):
            row = branch.double_h_reading_census(n, True)
            self.assertEqual(row, self.result["finite_all_double_h_readings"][index])
            self.assertEqual(row["maximum_double_h_subfamily_fiber_size"], expected_max[index])
            self.assertTrue(row["all_complete_double_h_subfamily_fibers_matched"])
            self.assertTrue(row["all_internal_external_and_eventual_bounds_checked"])
        ten = self.result["finite_all_double_h_readings"][5]
        rank_two = next(row for row in ten["rank_rows"] if row["rank"] == 2)
        self.assertEqual(rank_two["maximum_fiber_size"], 3)

    def test_06_cross_skeleton_keys_are_not_erased(self) -> None:
        rows = self.result["finite_complete_actual_gap_six_census"]
        self.assertEqual([row["cross_skeleton_key_count"] for row in rows],
                         [0, 0, 0, 0, 0, 1, 4, 14, 45, 127])
        example = self.result["selected_examples"]["smallest_cross_skeleton_actual_key"]
        self.assertEqual((example["area"], example["signature"]), (6, [3, 7, 11]))
        self.assertEqual(example["other_skeleton_labels"], ["N(2,1,2,1)"])
        actual = branch.unrestricted_actual_gap6_fiber(6, 6, (3, 7, 11))
        self.assertEqual(actual, {"NNNEEENENNNE", "NNNEENNEEENE"})
        self.assertEqual(len(actual), example["unrestricted_actual_fiber_size"])

    def test_07_rank_two_single_core_bound_fails_and_actual_key_has_four(self) -> None:
        fiber = branch.complete_double_h_fiber(10, (1, 6), (0, 5), True, True)
        self.assertEqual(fiber["rank"], 2)
        self.assertEqual(fiber["complete_double_h_subfamily_fiber_size"], 3)
        self.assertEqual(previous.token_maximum_multiplicity(2), 2)
        self.assertEqual(fiber["heavy_start_pairs"], [[1, 6], [1, 8], [3, 8]])
        actual = branch.unrestricted_actual_gap6_fiber(10, fiber["area"], fiber["signature"])
        double_words = {member["word"] for member in fiber["members"]}
        self.assertEqual(len(actual), 4)
        self.assertTrue(double_words < actual)

    def test_08_quadruple_and_periodic_rank_six_ten(self) -> None:
        four = branch.complete_double_h_fiber(12, (1, 8), (0, 5, 7), True, True)
        self.assertEqual(four["complete_double_h_subfamily_fiber_size"], 4)
        self.assertEqual(four["heavy_start_pairs"], [[1, 8], [1, 10], [3, 8], [3, 10]])
        ten = branch.periodic_internal_fiber(6, True, True)
        self.assertEqual((ten["order"], ten["rank"], ten["area"]), (18, 6, 12))
        self.assertEqual(ten["candidate_starts"], [1, 4, 7, 10, 13, 16])
        self.assertEqual(ten["complete_double_h_subfamily_fiber_size"], 10)
        self.assertEqual(len({member["word"] for member in ten["members"]}), 10)
        for member in ten["members"]:
            self.assertEqual(member["area"] - even_descent_count(member["word"]), 6)

    def test_09_internal_saturation_and_eventual_sharp_law(self) -> None:
        for rank in range(3, 11):
            fiber = branch.periodic_internal_fiber(rank, rank <= 6, False)
            expected = (rank - 1) * (rank - 2) // 2
            self.assertEqual(fiber["complete_double_h_subfamily_fiber_size"], expected)
            self.assertEqual(fiber["candidate_starts"], [3 * index + 1 for index in range(rank)])
            self.assertEqual(fiber["external_size"], 0)
            if rank >= 7:
                self.assertEqual(expected, branch.eventual_sharp_maximum(rank))
        for rank in (7, 8, 20, 100):
            sharp = branch.eventual_sharp_maximum(rank)
            self.assertLessEqual(2 * rank + 1, sharp)
            self.assertLessEqual(rank + 6, sharp)
            self.assertLessEqual(9, sharp)

    def test_10_all_four_external_classes_and_bounds(self) -> None:
        row = branch.double_h_reading_census(8, True)
        self.assertEqual(set(dict(row["class_histogram"])),
                         {"internal", "external_d1", "external_d2", "external_d3", "external_d4"})
        for rank in range(0, 15):
            expected = {1: 2 * rank + 1, 2: rank + 6, 3: 9, 4: 3}
            for external_size in range(1, 5):
                self.assertEqual(branch.external_rank_bound(rank, external_size), expected[external_size])
        with self.assertRaises(branch.VerificationError):
            branch.external_rank_bound(3, 0)

    def test_11_high_rank_formula_replay_has_honest_check_levels(self) -> None:
        rows = self.result["periodic_internal_formula_replays"]
        self.assertEqual([row["rank"] for row in rows], list(branch.SHARP_RANKS))
        self.assertEqual(rows[-1]["complete_double_h_subfamily_fiber_size"], 498501)
        self.assertEqual(rows[-2]["complete_double_h_subfamily_fiber_size"], 4851)
        for row in rows[-2:]:
            self.assertEqual(row["representative_check_level"], "linear_area_signature_loss_checked")
            self.assertFalse(row["enumerated_complete_fiber"])
            self.assertTrue(row["equals_eventual_sharp_maximum"])
        replay = branch.periodic_formula_replay(1000)
        self.assertEqual(replay, rows[-1])

    def test_12_four_end_byte_identity(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH="src")
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_multi_h_signature_fibers"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_multi_h_signature_fibers"],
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
        self.assertTrue(registry["snapshot"]["gap_six_unrestricted_full_fibers_classified"])
        for index, claim in enumerate(registry["claims"], 1):
            self.assertEqual(claim["id"], f"B01-T{index:03d}")
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["solver_used"])
            expected = (ROUND1_WITNESS_SHA256 if index <= 8 else
                        ROUND2_WITNESS_SHA256 if index <= 15 else
                        ROUND3_WITNESS_SHA256 if index <= 21 else
                        EXPECTED_WITNESS_SHA256 if index <= 27 else
                        "d8b893afcc4e3e278be5068ee9c337d10b47566368c84bd917211d120924420d" if index <= 33 else
                        "ce051c0b8fcd75c2a442dc9d7defb02c88dafd6c22704aad57492366ae9ecab1" if index <= 37 else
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
        self.assertTrue((ROOT / "文档" / "分支01" / "定理" /
                         "多H核心签名与二次完整纤维.md").is_file())
        self.assertTrue((ROOT / "思维过程" / "分支01" /
                         "第004轮-2026-12-11.md").is_file())
        combined = MODULE.read_text(encoding="utf-8") + INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("ortools", combined)
        self.assertNotIn("data/polynomials", combined)
        self.assertNotIn("saved_target_compared\": True", combined)
        independent = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertNotIn("Path(", independent)


if __name__ == "__main__":
    unittest.main(verbosity=2)
