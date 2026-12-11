#!/usr/bin/env python3
from __future__ import annotations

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

from typeb.transport import terminal_gap_five_complete_fibers as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "terminal-gap-five-complete-fibers.json"
INDEPENDENT = ROOT / "测试" / "只读终端gap五完整纤维验证.py"
EXPECTED_WITNESS_SHA256 = "22812a9e4fee5299c2eb488e08be2e65d5dea897db654a8f77f7a203da3970ba"
EXPECTED_MODULE_SHA256 = "e870fd72d30ccbb26f80d6e20658ea1ae874635eaf423982c0b5073d0ae86c8f"
EXPECTED_INDEPENDENT_SHA256 = "b3267899a3e236d0bccac3c2c022e707ea3e7289bacd585b488c4e468ac69f04"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round222Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 165898)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (222, 228))
        for key in ("target_file_read", "saved_target_compared", "solver_used",
                    "old_formal_witnesses_modified", "github_uploaded",
                    "update_package_created", "full_repository_tests_run",
                    "next_round_started"):
            self.assertFalse(metadata[key])

    def test_02_minimal_fiber_exact_words_and_general_signature(self) -> None:
        pair = transport.terminal_pair(5, (0,), True)
        self.assertEqual(pair["area"], 4)
        self.assertEqual(pair["signature"], [2, 5, 9])
        self.assertEqual(pair["zero_rows"], [0, 1, 3])
        self.assertEqual(pair["even_descents"], [2])
        self.assertEqual({row["word"] for row in pair["members"]},
                         {"NNENNEEENE", "NNEENENNNE"})
        self.assertTrue(all(row["strict_inverse_checked"] for row in pair["members"]))
        for n, ordinary in ((8, (0, 2, 3)), (12, (0, 1, 7)),
                            (20, (0, 2, 4, 15))):
            with self.subTest(n=n, ordinary=ordinary):
                row = transport.terminal_pair(n, ordinary, True)
                self.assertEqual(row["area"], len(ordinary) + 3)
                self.assertEqual(row["even_descents"], [2 * o + 2 for o in ordinary])
                self.assertEqual(row["zero_rows"],
                                 sorted(transport.ordinary_base(n, ordinary) | {n - 2}))
                self.assertEqual(row["complete_actual_fiber_size"], 2)

    def test_03_illegal_parameters_are_not_silently_extrapolated(self) -> None:
        bad_calls = [(4, ()), (5, ()), (5, (1,)), (8, (0, 2, 4)),
                     (8, (0, 0, 3)), (8, (-1, 3))]
        for n, ordinary in bad_calls:
            with self.subTest(n=n, ordinary=ordinary):
                with self.assertRaises(transport.VerificationError):
                    transport.terminal_pair(n, ordinary)
        with self.assertRaises(transport.VerificationError):
            transport.member_record(8, 2, (0, 3), True)
        for n in range(1, 30):
            for area in range(0, 15):
                self.assertEqual(transport.key_count(n, area),
                                 math.comb(n - 5, area - 4)
                                 if 0 <= area - 4 <= n - 5 else 0)

    def test_04_primitive_component_gap_and_all_low_order_paths(self) -> None:
        rows = self.result["finite_primitive_component_census"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 9)))
        self.assertEqual(sum(row["actual_path_count"] for row in rows), 17576)
        self.assertEqual(sum(row["primitive_component_count"] for row in rows), 22254)
        self.assertEqual(rows[-1]["maximum_terminal_height"], 16)
        for row in rows:
            self.assertTrue(row["all_strict_partition_inverses_checked"])
            self.assertEqual(row["component_area_and_peak_lemma_violations"], 0)
            self.assertEqual(row["loss_run_correspondence_violations"], 0)
            self.assertNotIn(2, dict(row["area_minus_even_descent_histogram"]))
        for word in ("NNNN", "NNNNNN", "NNEN", "NNNE", "NNEENENNNE"):
            certificate = transport.even_gap_certificate(word)
            self.assertGreaterEqual(certificate["deficit"], 0)
            self.assertNotEqual(certificate["deficit"], 2)

    def test_05_complete_fixed_area_censuses_have_no_third_member(self) -> None:
        rows = self.result["finite_complete_fixed_area_fiber_census"]
        self.assertEqual(len(rows), 27)
        self.assertEqual(sum(row["complete_fixed_area_actual_path_count"] for row in rows),
                         22899)
        self.assertEqual(sum(row["terminal_gap_five_complete_binary_fibers"]
                             for row in rows), 126)
        self.assertEqual(sum(row["actual_words_in_these_fibers"] for row in rows), 252)
        for row in rows:
            self.assertTrue(row["complete_fixed_area_path_census_performed"])
            self.assertTrue(row["all_pair_strict_inverses_checked"])
            self.assertEqual(row["third_or_additional_actual_members"], 0)
            self.assertEqual(row["actual_words_in_these_fibers"],
                             2 * row["terminal_gap_five_complete_binary_fibers"])
            self.assertEqual(row["terminal_gap_five_complete_binary_fibers"],
                             transport.key_count(row["order"], row["area"]))

    def test_06_count_generating_function_and_area_seven_residual(self) -> None:
        for n in transport.FORMULA_REPLAY_ORDERS:
            with self.subTest(n=n):
                row = transport.formula_replay(n)
                total = 2 ** (n - 5) if n >= 5 else 0
                self.assertEqual(row["total_complete_binary_key_count"], total)
                self.assertEqual(row["total_actual_path_count_in_these_fibers"], 2 * total)
                self.assertEqual(row["total_actual_key_deficit"], total)
                self.assertEqual(row["area_seven_terminal_gap_five_count"],
                                 math.comb(n - 5, 3) if n >= 8 else 0)
                if n >= 8:
                    self.assertEqual(row["area_seven_untouched_terminal_gap_five_residual"],
                                     (3 * n * n - 45 * n + 170) // 2)
        row = transport.formula_replay(8)
        self.assertEqual([row["key_counts_by_area"][str(a)] for a in range(4, 8)],
                         [1, 3, 3, 1])

    def test_07_round220_interface_is_exact_not_merely_a_pair(self) -> None:
        transport.validate_against_round220()
        for n in range(8, 17):
            expected = [row for row in transport.area7.expected_binary_specs(n)
                        if row["kind"].startswith("HH_terminal_gap5_")]
            self.assertEqual(len(expected), transport.key_count(n, 7))
            for row in expected:
                self.assertEqual(len(row["members"]), 2)

    def test_08_high_order_representatives_and_strict_inverse_boundary(self) -> None:
        rows = self.result["higher_order_representatives"]
        self.assertEqual([row["order"] for row in rows], [12, 20, 50, 1000])
        self.assertEqual([row["strict_inverse_checked_for_every_member"] for row in rows],
                         [True, True, True, False])
        for row in rows:
            self.assertEqual(row["selected_fiber_count"], 4)
            self.assertFalse(row["complete_finite_census_performed"])
            self.assertEqual([record["area"] for record in row["records"]], [4, 5, 6, 7])
            for record in row["records"]:
                self.assertEqual(record["complete_actual_fiber_size"], 2)
                self.assertTrue(record["third_actual_member_excluded"])

    def test_09_four_endpoints_emit_identical_bytes(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                           PYTHONPATH=str(ROOT / "src"))
        commands = [
            [sys.executable, "-m", "typeb.transport.terminal_gap_five_complete_fibers"],
            [sys.executable, "-O", "-m", "typeb.transport.terminal_gap_five_complete_fibers"],
            [sys.executable, str(INDEPENDENT)],
            [sys.executable, "-O", str(INDEPENDENT)],
        ]
        for command in commands:
            with self.subTest(command=command):
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True)
                self.assertEqual(completed.stderr, b"")
                self.assertEqual(completed.stdout, self.raw)

    def test_10_no_overwrite_tamper_rejection_and_registry_navigation(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            transport.write_new(self.result, path)
            with self.assertRaises(transport.VerificationError):
                transport.write_new(self.result, path)
            path.write_bytes(path.read_bytes() + b" ")
            with self.assertRaises(transport.VerificationError):
                transport.verify_witness(path)
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 224)
        self.assertFalse(registry["snapshot"]["original_problem_solved"])
        self.assertEqual(len(registry["claims"]), 138)
        own_claims = [row for row in registry["claims"] if row["id"] in
                      {"T412", "T413", "T414", "T415"}]
        self.assertEqual([row["id"] for row in own_claims],
                         ["T412", "T413", "T414", "T415"])
        for claim in own_claims:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src" / "typeb" / "transport" /
                                "terminal_gap_five_complete_fibers.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "src" / "typeb" / "transport" /
                                "area_seven_constructive_residual.py"),
                         "89ecf6fa20720c54172e6dd2d7f940cc2621e672c3abbb084557c2d7ac94dd12")
        self.assertEqual(sha256(ROOT / "见证" / "运输" /
                                "area-seven-constructive-residual.json"),
                         "fc77f1a1ac077254007101b0c6f19a007e1a608bc5b6d89d6339e971cfd452f0")
        for path in (ROOT / "文档" / "定理" / "终端gap五任意面积完整纤维.md",
                     ROOT / "思维过程" / "第222轮-2026-12-10.md"):
            self.assertTrue(path.is_file())


if __name__ == "__main__":
    unittest.main(verbosity=2)
