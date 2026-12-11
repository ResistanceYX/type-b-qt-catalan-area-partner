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

from typeb.transport import branch01_gap_three_h_fibers as branch
from typeb.transport import terminal_gap_five_complete_fibers as previous

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-gap-three-h-fibers.json"
INDEPENDENT = ROOT / "测试" / "只读分支01第001轮gap三H纤维验证.py"
MODULE = ROOT / "src" / "typeb" / "transport" / "branch01_gap_three_h_fibers.py"
REGISTRY = ROOT / "分支01" / "主张登记.yaml"
EXPECTED_WITNESS_SHA256 = "aa4808eaaa175f407c369c7266379400edf40b4f9447801c7049a29db1b499f4"
EXPECTED_MODULE_SHA256 = "22e34f348addb19524d356aca5785e9fd9f3a5664e819826b012561c15c8b518"
EXPECTED_INDEPENDENT_SHA256 = "0132b12c7f074d409a2e71716f67dbb082955cae871f918a2f61892022b50f01"
EXPECTED_ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round001Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = branch.build_analysis()

    def test_01_unique_witness_canonical_rebuild_and_scope(self) -> None:
        self.assertEqual(self.raw, branch.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 20961)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["branch"], metadata["round"]), ("01", 1))
        self.assertEqual(metadata["public_base_commit"], branch.BASE_COMMIT)
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "root_readme_modified",
                    "main_registry_modified", "full_repository_tests_run",
                    "next_round_started", "original_problem_solved"):
            self.assertFalse(metadata[key])

    def test_02_refined_ledger_and_equality_on_all_low_order_paths(self) -> None:
        saw_positive_slack = saw_multiple_nonordinary = saw_ordinary_terminal = False
        for n in range(1, 9):
            for word in branch.ballot_words(n):
                row = branch.ledger_certificate(word, False)
                self.assertGreaterEqual(row["gap"], row["ledger_lower_bound"])
                self.assertEqual(row["ledger_slack"] == 0,
                                 row["all_nonordinary_components_peak_saturated"])
                saw_positive_slack |= row["ledger_slack"] > 0
                saw_multiple_nonordinary |= row["nonordinary_component_count_r"] >= 2
                saw_ordinary_terminal |= row["ordinary_terminal_tau"] == 1
        self.assertTrue(saw_positive_slack)
        self.assertTrue(saw_multiple_nonordinary)
        self.assertTrue(saw_ordinary_terminal)

    def test_03_loss_threshold_formula_and_run_inverse(self) -> None:
        checked = 0
        for n in range(1, 8):
            for word in branch.ballot_words(n):
                decomposition = branch.base.component_decomposition(word, True)
                beta = decomposition["loss_vector"]
                checked += branch.threshold_north_replay(word, beta)
                partition = branch.root_filter_partition(n, word)
                self.assertEqual(branch.path_from_partition(n, partition), word)
        self.assertGreater(checked, 10000)

    def test_04_complete_actual_gap_three_census_totals(self) -> None:
        rows = self.result["finite_complete_actual_gap_three_census"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 11)))
        self.assertEqual(sum(row["actual_path_count"] for row in rows), 250952)
        self.assertEqual(sum(row["gap_three_key_count"] for row in rows), 2093)
        self.assertEqual(sum(row["gap_three_path_count"] for row in rows), 2304)
        self.assertEqual(sum(row["gap_three_threshold_north_step_count"] for row in rows),
                         21758)
        for row in rows:
            self.assertTrue(row["refined_ledger_checked_on_every_path"])
            self.assertEqual(row["refined_ledger_or_equality_violations"], 0)
            self.assertEqual(row["unexpected_or_missing_actual_members"], 0)
        self.assertEqual(rows[-1]["fiber_multiplicity_histogram"],
                         [[1, 1032], [2, 118], [3, 4]])

    def test_05_all_h_reading_closed_form_classification(self) -> None:
        rows = self.result["finite_all_h_reading_classification"]
        self.assertEqual([row["order"] for row in rows], list(range(2, 14)))
        self.assertEqual(sum(row["legal_gap_three_h_reading_count"] for row in rows),
                         24576)
        self.assertEqual(sum(row["distinct_h_key_count"] for row in rows), 21786)
        for row in rows:
            self.assertTrue(row["all_h_classes_match_closed_form"])
        self.assertEqual(rows[7]["fiber_multiplicity_histogram"],
                         [[1, 473], [2, 50], [3, 1]])
        self.assertEqual(rows[-1]["fiber_multiplicity_histogram"][-1], [4, 5])

    def test_06_minimal_internal_triple_is_complete(self) -> None:
        fiber = branch.complete_h_fiber(9, 1, (0, 3, 6), True)
        self.assertEqual(fiber["class_kind"], "internal")
        self.assertEqual(fiber["heavy_starts"], [1, 4, 7])
        self.assertEqual(fiber["complete_actual_fiber_size"], 3)
        self.assertEqual(fiber["area"], 6)
        self.assertEqual(fiber["signature"], [2, 5, 8, 11, 14, 17])
        self.assertEqual({row["word"] for row in fiber["members"]}, {
            "NNENNEENEENENNEENE", "NNEENENNENNEENEENE",
            "NNEENENNEENENNENNE"})
        self.assertTrue(all(row["strict_inverse_checked"] for row in fiber["members"]))

    def test_07_two_external_bridges_and_round222_specialization(self) -> None:
        nonterminal = branch.complete_h_fiber(7, 1, (0, 5), True)
        self.assertEqual(nonterminal["class_kind"], "external_nonterminal_bridge")
        self.assertEqual(nonterminal["heavy_starts"], [1, 3])
        self.assertEqual({row["word"] for row in nonterminal["members"]},
                         {"NNENNEEENENNEE", "NNEENENNNEENEE"})
        terminal = branch.complete_h_fiber(5, 3, (0,), True)
        self.assertEqual(terminal["class_kind"], "external_terminal_bridge")
        self.assertEqual(terminal["heavy_starts"], [1, 3])
        old = previous.terminal_pair(5, (0,), True)
        self.assertEqual({row["word"] for row in terminal["members"]},
                         {row["word"] for row in old["members"]})
        self.assertEqual(terminal["signature"], old["signature"])

    def test_08_sharp_area_maximum_unbounded_and_area_eight_example(self) -> None:
        expected = {3: 1, 4: 2}
        expected.update({area: area - 3 for area in range(5, 40)})
        for area, maximum in expected.items():
            self.assertEqual(branch.maximum_gap_three_fiber_size(area), maximum)
        for area in (3, 4, 5, 6, 7, 8, 14, 33, 103):
            row = branch.sharp_area_fiber(area, area <= 14)
            self.assertEqual(row["sharp_maximum_fiber_size"],
                             branch.maximum_gap_three_fiber_size(area))
            self.assertTrue(row["complete_actual_fiber"])
        area8 = branch.complete_h_fiber(15, 1, (0, 3, 6, 9, 12), True)
        self.assertEqual(area8["complete_actual_fiber_size"], 5)
        self.assertEqual(area8["heavy_starts"], [1, 4, 7, 10, 13])
        self.assertEqual(area8["area"], 8)

    def test_09_illegal_parameters_and_terminal_ordinary_boundary(self) -> None:
        for call in (
                lambda: branch.h_word(1, 0, ()),
                lambda: branch.h_word(5, 4, ()),
                lambda: branch.h_word(5, 1, (1,)),
                lambda: branch.h_word(5, 1, (4,)),
                lambda: branch.complete_h_fiber(5, 1, (0, 4)),
                lambda: branch.sharp_area_fiber(2)):
            with self.assertRaises(branch.VerificationError):
                call()
        self.assertEqual(branch.internal_starts(9, (0, 3, 6)), (1, 4, 7))
        self.assertEqual(branch.nonterminal_bridge(7, (0, 5), 3), (1, 3))
        self.assertEqual(branch.terminal_bridge(5, (0,), 3), (1, 3))

    def test_10_four_endpoints_emit_identical_bytes(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                           PYTHONPATH=str(ROOT / "src"))
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_gap_three_h_fibers"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gap_three_h_fibers"],
            [sys.executable, str(INDEPENDENT)],
            [sys.executable, "-O", str(INDEPENDENT)],
        ]
        for command in commands:
            with self.subTest(command=command):
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True)
                self.assertEqual(completed.stderr, b"")
                self.assertEqual(completed.stdout, self.raw)

    def test_11_no_overwrite_tamper_rejection_and_registry(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            branch.write_new(self.result, path)
            with self.assertRaises(branch.VerificationError):
                branch.write_new(self.result, path)
            path.write_bytes(path.read_bytes() + b" ")
            with self.assertRaises(branch.VerificationError):
                branch.verify_witness(path)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.assertGreaterEqual(registry["snapshot"]["through_round"], 1)
        self.assertGreaterEqual(registry["snapshot"]["claim_count"], 8)
        self.assertEqual(registry["snapshot"]["claim_count"], len(registry["claims"]))
        self.assertFalse(registry["snapshot"]["original_problem_solved"])
        historical = registry["claims"][:8]
        self.assertEqual([claim["id"] for claim in historical],
                         [f"B01-T{index:03d}" for index in range(1, 9)])
        for claim in historical:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["solver_used"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)

    def test_12_frozen_identities_documents_and_no_target_solver(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), EXPECTED_ROOT_README_SHA256)
        self.assertTrue((ROOT / "文档" / "分支01" / "定理" /
                         "gap三完整H纤维与无界重数.md").is_file())
        self.assertTrue((ROOT / "思维过程" / "分支01" /
                         "第001轮-2026-12-11.md").is_file())
        combined = MODULE.read_text(encoding="utf-8") + INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("ortools", combined)
        self.assertNotIn("data/polynomials", combined)
        self.assertNotIn("saved_target_compared\": True", combined)


if __name__ == "__main__":
    unittest.main(verbosity=2)
