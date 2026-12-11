#!/usr/bin/env python3
from __future__ import annotations

import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import branch01_gap_five_token_fibers as branch
from typeb.transport import branch01_fixed_gap_cores as cores
from typeb.transport import branch01_gap_three_h_fibers as gap3

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-gap-five-token-fibers.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第003轮gap五令牌纤维验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_gap_five_token_fibers.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
EXPECTED_WITNESS_SHA256 = "98a0b1df2b8a7e92c7ed312f9f08cc10dad52e6276262556b14555fa9aee9d27"
EXPECTED_MODULE_SHA256 = "e7bf4e94cd63eec84dd6ae2b4eb1bf4adc1c29c5ff5e3fb9b49dec8ea2db3d3d"
EXPECTED_INDEPENDENT_SHA256 = "9fecee1b639e85d72eca3d4698c5bbc630b03cd363666bb1265440d91dbb8a98"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND2_WITNESS_SHA256 = "a738875733903e007e0d93621c54ef6ff32ecf04ab19dfdec77755baf2def3f1"
ROUND2_MODULE_SHA256 = "3171447137679e72bf16a7a853f61393af5b83f1f074fbeaa2fc913646f6aae9"
ROUND2_INDEPENDENT_SHA256 = "c3a070f3a0fc53967e34b85c7d5eb2fa09b58813a36c4dd608ee235588869ef8"
ROUND1_WITNESS_SHA256 = "aa4808eaaa175f407c369c7266379400edf40b4f9447801c7049a29db1b499f4"
ROUND1_MODULE_SHA256 = "22e34f348addb19524d356aca5785e9fd9f3a5664e819826b012561c15c8b518"
ROUND1_INDEPENDENT_SHA256 = "0132b12c7f074d409a2e71716f67dbb082955cae871f918a2f61892022b50f01"
ROUND4_WITNESS_SHA256 = "25d60b402c7d50bb00c26f4dc9ec2f9f7daa1222623da96ed58f4ba0320b3ecd"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def even_descent_count(word: str) -> int:
    return sum((index + 1) % 2 == 0 and word[index:index + 2] == "NE"
               for index in range(len(word) - 1))


def actual_fiber(n: int, area: int, signature, gap: int = 5) -> set[str]:
    signature = tuple(signature)
    result = set()
    for word in branch.ballot_words(n):
        actual = branch.path_record(word)
        if actual["area"] == area and tuple(actual["descent_positions"]) == signature:
            if actual["area"] - even_descent_count(word) == gap:
                result.add(word)
    return result


class Branch01Round003Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_unique_witness_canonical_bytes_and_scope(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(len(self.raw), 359409)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 3))
        self.assertEqual(metadata["public_base_commit"], branch.PUBLIC_BASE_COMMIT)
        self.assertEqual(metadata["previous_round_commit"], branch.PREVIOUS_ROUND_COMMIT)
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "root_readme_modified",
                    "main_registry_modified", "full_repository_tests_run",
                    "next_round_started", "original_problem_solved"):
            self.assertFalse(metadata[key])
        self.assertTrue(metadata["gap_five_full_descent_fibers_classified"])
        self.assertTrue(metadata["arbitrary_distance_model_is_abstract_not_a_path_classification"])

    def test_02_heavy_split_bijection_and_signature_action(self) -> None:
        count = 0
        for n in range(2, 9):
            for heavy, ordinary in gap3.h_readings(n):
                old_word = gap3.h_word(n, heavy, ordinary)
                old = branch.path_record(old_word)
                marker = 2 * heavy + 3
                self.assertIn(marker, old["descent_positions"])
                for split_c in (2, 3):
                    lifted = branch.gap_three_to_gap_five(old_word, split_c)
                    new = branch.path_record(lifted)
                    self.assertEqual(len(lifted), 2 * (n + 1))
                    self.assertEqual(new["area"], old["area"] + split_c)
                    self.assertEqual(tuple(new["descent_positions"]),
                                     branch.split_signature(n, heavy,
                                                           old["descent_positions"], split_c))
                    self.assertEqual(new["area"] - even_descent_count(lifted), 5)
                    self.assertEqual(branch.gap_five_to_gap_three(lifted), old_word)
                    decoded_heavy, rows = branch.decode_gap_five(lifted, True)
                    self.assertEqual(decoded_heavy, heavy)
                    self.assertEqual(branch.gap5_parameters(n + 1, heavy, rows)[0], split_c)
                    count += 1
        self.assertEqual(count, 896)

    def test_03_area_polynomials_and_terminal_count_exception(self) -> None:
        for n in branch.FORMULA_REPLAY_ORDERS:
            row = branch.formula_replay(n)
            self.assertTrue(row["equals_q_squared_plus_q_cubed_times_previous_gap_three"])
            self.assertTrue(row["equals_q_plus_q_squared_times_previous_gap_four"])
            self.assertEqual(row["gap_five_total"], (n - 1) * 2 ** (n - 3))
        for n in range(3, 15):
            for area in range(n + 5):
                rank = area - 5
                expected = ((n - 3) * branch.safe_binomial(n - 3, rank) +
                            branch.safe_binomial(n - 2, rank))
                self.assertEqual(branch.gap5_area_count(n, area), expected)
            terminal = sum(len(rows) == 2 for heavy, rows in branch.gap5_readings(n)
                           if heavy == n - 3)
            nonterminal = sum(len(rows) == 2 for heavy, rows in branch.gap5_readings(n)
                              if heavy < n - 3)
            self.assertEqual(terminal, branch.safe_binomial(n - 2, 2))
            self.assertEqual(nonterminal, (n - 3) * branch.safe_binomial(n - 3, 2))

    def test_04_unified_even_row_readings_and_actual_words(self) -> None:
        core_table = set()
        for length in range(2, 8):
            for core in itertools.product(range(1, 5), repeat=length):
                if sum(value - 1 for value in core) > 3:
                    continue
                for terminal in (False, True):
                    try:
                        record = cores.core_component(core, terminal)
                    except branch.VerificationError:
                        continue
                    if record["gap"] <= 5:
                        core_table.add((core, terminal, record["gap"]))
        self.assertEqual(core_table, {
            ((2, 1), False, 3), ((2, 1), True, 3), ((2, 1, 1), True, 4),
            ((3, 1), True, 4), ((2, 2, 1), False, 5), ((2, 2, 1), True, 5),
            ((3, 2, 1), False, 5), ((3, 2, 1), True, 5)})
        count = 0
        for n in range(3, 11):
            words = set()
            for heavy, rows in branch.gap5_readings(n):
                self.assertNotIn(heavy, rows)
                if heavy + 2 <= n - 2:
                    self.assertNotIn(heavy + 2, rows)
                member = branch.gap5_member(n, heavy, rows, n <= 5)
                self.assertEqual(member["area"], len(rows) + 5)
                self.assertEqual(member["area"] - even_descent_count(member["word"]), 5)
                self.assertEqual(member["split_c"], 2 + int(heavy + 1 in rows))
                self.assertEqual(member["even_rows"], list(rows))
                self.assertNotIn(member["word"], words)
                words.add(member["word"])
                count += 1
            self.assertEqual(len(words), branch.gap5_total_count(n))
        self.assertEqual(count, 2048)

    def test_05_complete_actual_census_and_token_inverse(self) -> None:
        expected_paths = [0, 0, 2, 6, 16, 40, 96, 224, 512, 1152]
        expected_keys = [0, 0, 2, 6, 16, 39, 90, 208, 470, 1048]
        rows = self.result["finite_complete_actual_census"]
        self.assertEqual([row["gap_five_path_count"] for row in rows], expected_paths)
        self.assertEqual([row["gap_five_key_count"] for row in rows], expected_keys)
        self.assertEqual(sum(row["actual_path_count"] for row in rows), 250952)
        for n in range(1, 9):
            replay = branch.actual_gap5_census(n)
            self.assertEqual(replay, rows[n - 1])
        self.assertEqual(sum(row["gap_five_path_count"] for row in rows), 2048)
        self.assertEqual(sum(row["gap_five_key_count"] for row in rows), 1879)

    def test_06_distance_d_charge_injections_and_external_binary_bound(self) -> None:
        checked = 0
        saw_internal = saw_external = False
        for d in branch.TOKEN_DISTANCES:
            for n in range(d, 9):
                row = branch.token_model_census(n, d)
                self.assertTrue(row["all_internal_charge_injections_checked"])
                self.assertTrue(row["all_external_fibers_have_size_at_most_two"])
                self.assertTrue(row["all_sharp_size_bounds_checked"])
                saw_internal |= any(kind == "internal" for kind, _ in row["fiber_class_histogram"])
                saw_external |= any(kind == "external" for kind, _ in row["fiber_class_histogram"])
                checked += row["reading_count"]
        self.assertEqual(checked, 1600)
        self.assertTrue(saw_internal)
        self.assertTrue(saw_external)

    def test_07_arbitrary_distance_sharp_rank_constructions(self) -> None:
        for d in range(2, 9):
            for rank in (0, 1, 2, 3, 5):
                fiber = branch.sharp_token_fiber(d, rank)
                self.assertEqual(fiber["complete_model_fiber_size"],
                                 branch.token_maximum_multiplicity(rank))
                self.assertLessEqual(fiber["complete_model_fiber_size"],
                                     max(2, rank))
                if rank == 1:
                    self.assertEqual((fiber["order"], fiber["heavy_starts"]),
                                     (2 * d + 1, [1, d + 1]))
                if rank >= 2:
                    self.assertEqual(fiber["order"], (d + 1) * rank)
                    self.assertEqual(fiber["heavy_starts"],
                                     [j * (d + 1) + 1 for j in range(rank)])

    def test_08_gap_five_sharp_area_maximum_through_area_103(self) -> None:
        for area in branch.SHARP_AREAS:
            fiber = branch.sharp_area_fiber(area, area <= 14)
            self.assertEqual(fiber["complete_actual_fiber_size"],
                             branch.maximum_gap5_fiber_size(area))
            self.assertEqual(actual_fiber(fiber["order"], area, fiber["signature"])
                             if area <= 7 else {member["word"] for member in fiber["members"]},
                             {member["word"] for member in fiber["members"]})
        self.assertEqual(branch.maximum_gap5_fiber_size(4), 0)
        self.assertEqual(branch.maximum_gap5_fiber_size(5), 1)
        self.assertEqual(branch.maximum_gap5_fiber_size(6), 2)
        self.assertEqual(branch.maximum_gap5_fiber_size(103), 98)
        high = branch.sharp_area_fiber(103)
        self.assertEqual((high["order"], len(high["even_rows"]),
                          high["complete_actual_fiber_size"]), (392, 98, 98))

    def test_09_external_c_two_c_three_and_mixed_complete_fibers(self) -> None:
        examples = self.result["selected_examples"]
        external = examples["smallest_external_pair"]
        self.assertEqual((external["order"], external["area"], external["heavy_starts"],
                          external["split_c_values"]), (7, 6, [1, 4], [2, 2]))
        self.assertEqual(actual_fiber(7, 6, external["signature"]), set(external["words"]))
        mixed = examples["smallest_internal_mixed_fiber"]
        self.assertEqual((mixed["order"], mixed["area"], mixed["heavy_starts"],
                          mixed["split_c_values"]), (8, 8, [1, 5], [2, 3]))
        self.assertEqual(actual_fiber(8, 8, mixed["signature"]), set(mixed["words"]))
        c_three = branch.complete_gap5_fiber(8, 1, (0, 2, 4, 6), True)
        self.assertEqual((c_three["complete_actual_fiber_size"], c_three["split_c_values"]),
                         (3, [3, 3, 3]))
        self.assertEqual(actual_fiber(8, 9, c_three["signature"]),
                         {member["word"] for member in c_three["members"]})
        c_two = branch.complete_gap5_fiber(12, 1, (0, 4, 8), True)
        self.assertEqual((c_two["complete_actual_fiber_size"], c_two["split_c_values"]),
                         (3, [2, 2, 2]))
        self.assertEqual(c_two["heavy_starts"], [1, 5, 9])

    def test_10_illegal_parameters_boundaries_and_unrealized_keys(self) -> None:
        for call in (
                lambda: branch.token_parameters(5, 3, 1, (1,)),
                lambda: branch.token_parameters(5, 3, 1, (3,)),
                lambda: branch.gap5_member(3, 1, ()),
                lambda: branch.gap_three_to_gap_five("NN", 4),
                lambda: branch.gap_five_to_gap_three("NN"),
                lambda: branch.sharp_area_fiber(4),
                lambda: branch.sharp_token_fiber(1, 2),
                lambda: branch.gap5_fiber_from_key(5, 6, (2, 4))):
            with self.assertRaises(branch.VerificationError):
                call()
        self.assertEqual(branch.gap_five_to_gap_three("NNNNEE"), "NNNE")
        empty = branch.gap5_fiber_from_key(5, 6, (2, 5, 7, 9))
        self.assertEqual(empty["complete_actual_fiber_size"], 0)
        self.assertEqual(empty["class_kind"], "unrealized")
        self.assertEqual(branch.gap5_total_count(2), 0)

    def test_11_four_endpoints_emit_identical_bytes(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                           PYTHONPATH=str(ROOT / "src"))
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_gap_five_token_fibers"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gap_five_token_fibers"],
            [sys.executable, str(INDEPENDENT)],
            [sys.executable, "-O", str(INDEPENDENT)],
        ]
        for command in commands:
            with self.subTest(command=command):
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True)
                self.assertEqual(completed.stderr, b"")
                self.assertEqual(completed.stdout, self.raw)

    def test_12_no_overwrite_tamper_rejection_and_cumulative_registry(self) -> None:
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
        self.assertFalse(registry["snapshot"]["original_problem_solved"])
        self.assertFalse(registry["snapshot"]["natural_area_partner_constructed"])
        self.assertFalse(registry["snapshot"]["arbitrary_gap_classified"])
        self.assertTrue(registry["snapshot"]["gap_four_full_fibers_classified"])
        self.assertTrue(registry["snapshot"]["gap_five_full_fibers_classified"])
        for index, claim in enumerate(registry["claims"], 1):
            self.assertEqual(claim["id"], f"B01-T{index:03d}")
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["solver_used"])
            expected = (ROUND1_WITNESS_SHA256 if index <= 8 else
                        ROUND2_WITNESS_SHA256 if index <= 15 else
                        EXPECTED_WITNESS_SHA256 if index <= 21 else
                        ROUND4_WITNESS_SHA256 if index <= 27 else
                        "d8b893afcc4e3e278be5068ee9c337d10b47566368c84bd917211d120924420d" if index <= 33 else
                        "ce051c0b8fcd75c2a442dc9d7defb02c88dafd6c22704aad57492366ae9ecab1" if index <= 37 else
                        "cc451b2615e98a94ece797ba909dba0731a860948b13e1789732145f672f3b74" if index <= 41 else
                        "57547763c4e851ea9b16b2af4eaaa81a04d5df56c104374d6286bdf73b9e2592" if index <= 45 else
                        "0b37dea99688162f0f03f8748f49a3f29287e86b5719d41d20ab5c53610dd22c" if index <= 49 else
                        "f741bdfb8df928773fbfb643da94634def39e61ce517816d9e09e3713b46c2a6")
            self.assertEqual(claim["witnesses"][0]["sha256"], expected)

    def test_13_frozen_identities_documents_and_no_target_solver(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), EXPECTED_ROOT_README_SHA256)
        self.assertEqual(sha256(ROOT / "src" / "typeb" / "transport" /
                                "branch01_fixed_gap_cores.py"), ROUND2_MODULE_SHA256)
        self.assertEqual(sha256(ROOT / "测试" / "只读分支01第002轮固定gap核心验证.py"),
                         ROUND2_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "见证" / "运输" / "branch01-fixed-gap-cores.json"),
                         ROUND2_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src" / "typeb" / "transport" /
                                "branch01_gap_three_h_fibers.py"), ROUND1_MODULE_SHA256)
        self.assertEqual(sha256(ROOT / "测试" / "只读分支01第001轮gap三H纤维验证.py"),
                         ROUND1_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "见证" / "运输" / "branch01-gap-three-h-fibers.json"),
                         ROUND1_WITNESS_SHA256)
        self.assertTrue((ROOT / "文档" / "分支01" / "定理" /
                         "gap五重块分裂与任意距离令牌纤维.md").is_file())
        self.assertTrue((ROOT / "思维过程" / "分支01" /
                         "第003轮-2026-12-11.md").is_file())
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
