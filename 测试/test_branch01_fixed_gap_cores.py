#!/usr/bin/env python3
from __future__ import annotations

import collections
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import branch01_fixed_gap_cores as branch
from typeb.transport import branch01_gap_three_h_fibers as gap3

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-fixed-gap-cores.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第002轮固定gap核心验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_fixed_gap_cores.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
EXPECTED_WITNESS_SHA256 = "a738875733903e007e0d93621c54ef6ff32ecf04ab19dfdec77755baf2def3f1"
EXPECTED_MODULE_SHA256 = "3171447137679e72bf16a7a853f61393af5b83f1f074fbeaa2fc913646f6aae9"
EXPECTED_INDEPENDENT_SHA256 = "c3a070f3a0fc53967e34b85c7d5eb2fa09b58813a36c4dd608ee235588869ef8"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
NEWER_WITNESS_SHA256 = "98a0b1df2b8a7e92c7ed312f9f08cc10dad52e6276262556b14555fa9aee9d27"
ROUND4_WITNESS_SHA256 = "25d60b402c7d50bb00c26f4dc9ec2f9f7daa1222623da96ed58f4ba0320b3ecd"
OLD_WITNESS_SHA256 = "aa4808eaaa175f407c369c7266379400edf40b4f9447801c7049a29db1b499f4"
OLD_MODULE_SHA256 = "22e34f348addb19524d356aca5785e9fd9f3a5664e819826b012561c15c8b518"
OLD_INDEPENDENT_SHA256 = "0132b12c7f074d409a2e71716f67dbb082955cae871f918a2f61892022b50f01"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def even_descent_count(word: str) -> int:
    return sum((index + 1) % 2 == 0 and word[index:index + 2] == "NE"
               for index in range(len(word) - 1))


def actual_fiber(n: int, area: int, signature, gap: int = 4) -> set[str]:
    signature = tuple(signature)
    result = set()
    for word in branch.ballot_words(n):
        actual = branch.path_record(word)
        if actual["area"] == area and tuple(actual["descent_positions"]) == signature:
            if actual["area"] - even_descent_count(word) == gap:
                result.add(word)
    return result


class Branch01Round002Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_unique_witness_canonical_bytes_and_scope(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(len(self.raw), 489781)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 2))
        self.assertEqual(metadata["public_base_commit"], branch.PUBLIC_BASE_COMMIT)
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "root_readme_modified",
                    "main_registry_modified", "full_repository_tests_run",
                    "next_round_started", "arbitrary_gap_full_descent_fibers_classified",
                    "original_problem_solved"):
            self.assertFalse(metadata[key])
        self.assertTrue(metadata["gap_four_full_descent_fibers_classified"])

    def test_02_exact_local_budget_and_fixed_gap_core_bounds(self) -> None:
        checked = 0
        saw_multiple_cores = saw_large_extra_loss = False
        for n in range(1, 9):
            for word in branch.ballot_words(n):
                decomposition = branch.base.component_decomposition(word, False)
                for component in decomposition["components"]:
                    local_gap = component["area"] - component["even_descents"]
                    if component["ordinary"]:
                        self.assertEqual(local_gap, int(component["terminal"]))
                    else:
                        extra = component["area"] - component["m"]
                        slack = component["m"] - 2 - component["even_descents"]
                        self.assertGreaterEqual(extra, 1)
                        self.assertGreaterEqual(slack, 0)
                        self.assertEqual(local_gap, extra + 2 + slack)
                skeleton = branch.gap_skeleton(word)
                cores = skeleton["nonordinary_cores"]
                gap = skeleton["actual_gap"]
                self.assertEqual(skeleton["actual_area"],
                                 skeleton["core_area"] + skeleton["free_ordinary_rows"])
                self.assertEqual(gap, skeleton["core_gap"])
                self.assertLessEqual(len(cores), gap // 3)
                self.assertLessEqual(sum(len(row["losses"]) for row in cores),
                                     2 * gap - 3 * len(cores))
                for row in cores:
                    local_gap = row["gap"]
                    self.assertLessEqual(row["heavy_count"], row["extra_loss"])
                    self.assertLessEqual(row["extra_loss"], local_gap - 2)
                    self.assertLessEqual(max(row["losses"]), local_gap - 1)
                    self.assertLessEqual(len(row["losses"]), 2 * local_gap - 3)
                saw_multiple_cores |= len(cores) >= 2
                saw_large_extra_loss |= any(row["extra_loss"] >= 2 for row in cores)
                checked += 1
        self.assertEqual(checked, 17576)
        self.assertTrue(saw_multiple_cores)
        self.assertTrue(saw_large_extra_loss)

    def test_03_admissible_and_strictly_inadmissible_insertions(self) -> None:
        rows = self.result["finite_admissible_insertion_census"]
        self.assertEqual(sum(row["admissible_insertions"] for row in rows), 14587)
        self.assertEqual(sum(row["gap_critical_insertions"] for row in rows), 3354)
        self.assertEqual(sum(row["gap_neutral_insertions"] for row in rows), 11233)
        self.assertEqual(sum(row["strictly_inadmissible_loss_insertions_rejected"]
                             for row in rows), 12514)
        for row in rows[:5]:
            self.assertEqual(branch.insertion_census(row["order"]), row)
        word = "NNNNEE"  # loss vector (3,2,1)
        with self.assertRaises(branch.VerificationError):
            branch.one_insertion(word, 0, 1)
        with self.assertRaises(branch.VerificationError):
            branch.partition_from_losses(4, {0: 3, 1: 1, 2: 2, 3: 1})
        literal = word[:4] + "EN" + word[4:]
        self.assertEqual(literal, "NNNNENEE")
        self.assertEqual(branch.path_record(literal)["word"], literal)
        neutral = branch.one_insertion(word, 0, 0)
        critical = branch.one_insertion(word, 0, 2)
        self.assertEqual((neutral["gap_delta"], neutral["cut_before"], neutral["cut_after"]),
                         (0, "N", "N"))
        self.assertEqual((critical["gap_delta"], critical["cut_before"], critical["cut_after"]),
                         (1, "E", "end"))

    def test_04_exact_counts_area_formulas_and_polynomial_shift(self) -> None:
        for n in branch.FORMULA_REPLAY_ORDERS:
            row = branch.formula_replay(n)
            self.assertTrue(row["area_polynomial_is_exactly_q_times_gap_three"])
            self.assertEqual(row["gap_four_total"], row["gap_three_total"])
            if n >= 3:
                self.assertEqual(row["gap_four_total"], n * 2 ** (n - 3))
        self.assertEqual(branch.gap4_total_count(1), 0)
        self.assertEqual(branch.gap4_total_count(2), 1)
        self.assertEqual(branch.gap4_area_count(4, 4, "B_terminal_211"), 1)
        census = branch.gap4_reading_census(4)
        for area, count in census["area_counts"]:
            self.assertEqual(count, branch.gap4_area_count(4, area))
        replayed = self.result["exact_formula_replays"]
        self.assertEqual([row["order"] for row in replayed],
                         list(branch.FORMULA_REPLAY_ORDERS))
        self.assertTrue(all(row["area_polynomial_is_exactly_q_times_gap_three"]
                            for row in replayed))

    def test_05_complete_actual_census_and_double_preimage_histogram(self) -> None:
        rows = self.result["finite_complete_actual_census"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 11)))
        self.assertEqual(sum(row["actual_path_count"] for row in rows), 250952)
        self.assertEqual(sum(row["gap_three_path_count"] for row in rows), 2304)
        self.assertEqual(sum(row["gap_four_path_count"] for row in rows), 2304)
        self.assertEqual(sum(row["gap_four_key_count"] for row in rows), 2031)
        self.assertEqual([row["gap_four_fibers_with_two_gap_three_preimages"]
                          for row in rows], [0, 0, 0, 0, 0, 1, 3, 7, 16, 35])
        for row in rows:
            self.assertEqual(row["unexpected_or_missing_gap_four_words"], 0)
            self.assertTrue(row["all_gap_four_strict_inverses_checked"])
            self.assertTrue(row["all_complete_gap_four_fibers_matched_by_last_letter_bijection"])
        self.assertEqual(sum(row["gap_four_fibers_with_two_gap_three_preimages"]
                             for row in rows), 62)

    def test_06_last_letter_bijection_on_every_h_reading(self) -> None:
        count = removed_last = 0
        kinds = collections.Counter()
        for n in range(2, 14):
            for heavy, ordinary in gap3.h_readings(n):
                word = gap3.h_word(n, heavy, ordinary)
                old = branch.path_record(word)
                image = branch.gap_three_to_gap_four(word)
                new = branch.path_record(image)
                expected = branch.reduced_signature(n, old["descent_positions"])
                self.assertEqual(image, word[:-1] + "N")
                self.assertEqual(new["area"], old["area"] + 1)
                self.assertEqual(tuple(new["descent_positions"]), expected)
                self.assertEqual({p for p in old["descent_positions"] if p % 2 == 0},
                                 {p for p in new["descent_positions"] if p % 2 == 0})
                self.assertNotIn(2 * n - 1, new["descent_positions"])
                kind = branch.decode_gap_four(image)
                kinds[kind] += 1
                if heavy == n - 2:
                    self.assertEqual(kind, "A_terminal_31")
                else:
                    self.assertIn(kind, ("B_terminal_211", "C_H_plus_ordinary_terminal"))
                if n <= 8:
                    self.assertEqual(branch.gap_four_to_gap_three(image), word)
                removed_last += 2 * n - 1 in old["descent_positions"]
                count += 1
        self.assertEqual(count, 24576)
        self.assertEqual(removed_last, 13312)
        expected = collections.Counter()
        for row in self.result["finite_all_gap_four_readings"]:
            expected.update(row["kind_counts"])
        self.assertEqual(kinds, expected)

    def test_07_all_three_reading_families_and_area_censuses(self) -> None:
        rows = self.result["finite_all_gap_four_readings"]
        self.assertEqual([row["order"] for row in rows], list(range(2, 14)))
        self.assertEqual(sum(row["reading_count"] for row in rows), 24576)
        self.assertEqual(sum(row["distinct_full_key_count"] for row in rows), 21138)
        for row in rows:
            n = row["order"]
            self.assertEqual(row["reading_count"], row["distinct_word_count"])
            self.assertEqual(row["reading_count"], branch.gap4_total_count(n))
            self.assertEqual(row["kind_counts"],
                             {key: value for key, value in branch.gap4_kind_counts(n).items()
                              if value})
            for area, count in row["area_counts"]:
                self.assertEqual(count, branch.gap4_area_count(n, area))
            self.assertTrue(row["closed_form_counts_matched"])

    def test_08_mixed_pairs_and_one_or_two_preimage_fibers(self) -> None:
        examples = self.result["selected_examples"]["finite_complete_fiber_examples"]
        ac = examples["minimal_mixed_A_terminal_31_C_H_plus_ordinary_terminal"]
        self.assertEqual((ac["order"], ac["area"], ac["signature"]), (5, 5, [2, 5]))
        self.assertEqual(ac["words"], ["NNENNEEENN", "NNEENENNNN"])
        self.assertEqual(len(ac["gap_three_preimage_fibers"]), 1)
        self.assertEqual(ac["gap_three_preimage_fibers"][0]["gap_three_fiber_size"], 2)
        self.assertEqual(actual_fiber(5, 5, (2, 5)), set(ac["words"]))
        bc = examples["minimal_mixed_B_terminal_211_C_H_plus_ordinary_terminal"]
        self.assertEqual((bc["order"], bc["area"], bc["signature"]), (6, 5, [2, 5, 9]))
        self.assertEqual(bc["words"], ["NNENNEEENENN", "NNEENENNNEEN"])
        self.assertEqual([row["gap_three_fiber_size"]
                          for row in bc["gap_three_preimage_fibers"]], [1, 1])
        self.assertEqual(actual_fiber(6, 5, (2, 5, 9)), set(bc["words"]))
        restored = [branch.gap_four_to_gap_three(word) for word in bc["words"]]
        keys = {(branch.path_record(word)["area"],
                 tuple(branch.path_record(word)["descent_positions"])) for word in restored}
        self.assertEqual(keys, {(4, (2, 5, 9)), (4, (2, 5, 9, 11))})

    def test_09_internal_triple_maps_to_complete_cca_fiber(self) -> None:
        old = gap3.complete_h_fiber(9, 1, (0, 3, 6), True)
        self.assertEqual(old["class_kind"], "internal")
        self.assertEqual(old["complete_actual_fiber_size"], 3)
        images = [branch.gap_three_to_gap_four(row["word"]) for row in old["members"]]
        self.assertEqual(images, ["NNENNEENEENENNEENN", "NNEENENNENNEENEENN",
                                  "NNEENENNEENENNENNN"])
        self.assertEqual([branch.decode_gap_four(word) for word in images],
                         ["C_H_plus_ordinary_terminal", "C_H_plus_ordinary_terminal",
                          "A_terminal_31"])
        self.assertEqual(actual_fiber(9, 7, (2, 5, 8, 11, 14)), set(images))

    def test_10_illegal_parameters_and_boundaries(self) -> None:
        for call in (
                lambda: branch.validate_canonical_core((1, 2, 1), False),
                lambda: branch.gap4_losses(5, "A_terminal_31", {"prefix_rows": (4,)}),
                lambda: branch.gap4_losses(5, "B_terminal_211",
                                           {"heavy": 4, "prefix_rows": ()}),
                lambda: branch.gap4_losses(5, "C_H_plus_ordinary_terminal",
                                           {"heavy": 1, "terminal_start": 3,
                                            "variable_rows": ()}),
                lambda: branch.gap_three_to_gap_four("NN"),
                lambda: branch.gap_four_to_gap_three("NNNNEE"),
                lambda: branch.reduced_signature(9, (17, 17))):
            with self.assertRaises(branch.VerificationError):
                call()
        self.assertEqual(branch.reduce_run((1, 1, 2, 1, 1, 3, 1, 1, 1), True),
                         (2, 1, 3, 1, 1))
        self.assertEqual(branch.reduce_run((1, 1, 1), False), (1,))

    def test_11_four_endpoints_emit_identical_bytes(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                           PYTHONPATH=str(ROOT / "src"))
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_fixed_gap_cores"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_fixed_gap_cores"],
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
        for index, claim in enumerate(registry["claims"], 1):
            self.assertEqual(claim["id"], f"B01-T{index:03d}")
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["solver_used"])
            expected = (OLD_WITNESS_SHA256 if index <= 8 else
                        EXPECTED_WITNESS_SHA256 if index <= 15 else
                        NEWER_WITNESS_SHA256 if index <= 21 else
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
                                "branch01_gap_three_h_fibers.py"), OLD_MODULE_SHA256)
        self.assertEqual(sha256(ROOT / "测试" / "只读分支01第001轮gap三H纤维验证.py"),
                         OLD_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "见证" / "运输" / "branch01-gap-three-h-fibers.json"),
                         OLD_WITNESS_SHA256)
        self.assertTrue((ROOT / "文档" / "分支01" / "定理" /
                         "固定gap规范核心与gap四完整纤维.md").is_file())
        self.assertTrue((ROOT / "思维过程" / "分支01" /
                         "第002轮-2026-12-11.md").is_file())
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
