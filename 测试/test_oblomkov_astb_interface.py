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

from typeb.transport import oblomkov_astb_interface as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-astb-interface.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov_ASTB接口验证.py"
EXPECTED_WITNESS_SHA256 = "1f6da30cd28e605ef17148654a32960c590f4162840d87796236e452eea5b5cd"
EXPECTED_MODULE_SHA256 = "2a93f4d11351408a61596c4b7d020fe864da471190b4fd0fad34c5416c1e64cd"
EXPECTED_INDEPENDENT_SHA256 = "e7cbdfdf797a55f88d0fb8c4d7fafbf1569aad6abff9767dbb522ba8fd414b93"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def triples(rows):
    return {(row[0], row[1]): row[2] for row in rows}


class Round223Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 592042)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (223, 229))
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used", "old_formal_witnesses_modified",
                    "github_uploaded", "update_package_created", "full_repository_tests_run",
                    "next_round_started", "natural_area_partner_constructed",
                    "original_problem_solved"):
            self.assertFalse(metadata[key])

    def test_02_direct_statistics_hook_form_and_reverse_complement(self) -> None:
        row = transport.statistics("1001")
        self.assertEqual(row["east_before_north"], [0, 2])
        self.assertEqual(row["heights_b"], [1, 0])
        self.assertEqual((row["dinv1"], row["U"], row["V"]), (1, 2, 2))
        self.assertEqual(transport.hook_partition_statistics("1001"),
                         {"H_1": 2, "c_1_n": 0, "U": 2, "V": 2})
        for word in ("0011", "0110", "0101", "1010", "1100"):
            direct = transport.statistics(word)
            reverse = transport.statistics(word[::-1])
            self.assertEqual((reverse["U"], reverse["V"]), (direct["V"], direct["U"]))
            self.assertEqual(reverse["dinv1"], direct["dinv1"])
            self.assertEqual(direct["U"] - direct["V"],
                             2 * direct["partition_size"] - direct["order"] ** 2)

    def test_03_arbitrary_order_endpoint_obstruction(self) -> None:
        rows = self.result["endpoint_formula_replays"]
        self.assertEqual([row["order"] for row in rows], list(transport.ENDPOINT_ORDERS))
        self.assertEqual(len(rows), 27)
        for row in rows:
            n = row["order"]
            self.assertEqual((row["zero"]["area"], row["zero"]["U"], row["zero"]["V"]),
                             (0, n * n, 0))
            self.assertEqual((row["full"]["area"], row["full"]["U"], row["full"]["V"]),
                             (n * n, (n - 1) ** 2, 1))
            self.assertFalse(row["area_equals_U_for_both_endpoints"])
            self.assertEqual(row["area_equals_V_for_both_endpoints"], n == 1)
            self.assertFalse(row["astb_images_directly_checked"])
        for n in (1, 2, 5, 20):
            self.assertTrue(transport.endpoint_certificate(n, True)["astb_images_directly_checked"])

    def test_04_constant_term_excludes_U_area_orientation_for_every_order(self) -> None:
        for n in range(1, 6):
            for ones in itertools.combinations(range(2 * n), n):
                selected = set(ones)
                word = "".join("1" if i in selected else "0" for i in range(2 * n))
                stat = transport.statistics(word)
                self.assertGreaterEqual(stat["U"] + stat["V"], n)
        obstruction = self.result["arbitrary_order_obstruction"]
        self.assertFalse(obstruction["fixed_ASTB_interface_accepted"])
        self.assertFalse(obstruction["Oblomkov_shuffle_conjecture_disproved"])
        self.assertFalse(obstruction["other_bijections_or_preprocessing_excluded"])

    def test_05_order_two_exact_joint_polynomial_counterexamples(self) -> None:
        row = self.result["finite_complete_censuses"][1]
        self.assertEqual(triples(row["oblomkov_UV"]),
                         {(0, 4): 1, (1, 1): 1, (1, 3): 1,
                          (2, 2): 1, (3, 1): 1, (4, 0): 1})
        self.assertEqual(triples(row["area_V_if_U_is_area"]),
                         {(0, 0): 1, (1, 1): 1, (1, 3): 1,
                          (2, 2): 1, (3, 4): 1, (4, 1): 1})
        self.assertEqual(triples(row["area_U_if_V_is_area"]),
                         {(0, 4): 1, (1, 1): 1, (1, 3): 1,
                          (2, 2): 1, (3, 0): 1, (4, 1): 1})
        self.assertEqual(len(self.result["order_two_complete_records"]), 6)

    def test_06_complete_census_counts_and_marginal_boundary(self) -> None:
        rows = self.result["finite_complete_censuses"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 9)))
        self.assertEqual(sum(row["paths_checked"] for row in rows), 17576)
        self.assertEqual([row["area_equals_U_pointwise_count"] for row in rows],
                         [0, 2, 2, 4, 8, 24, 90, 270])
        self.assertEqual([row["area_equals_V_pointwise_count"] for row in rows],
                         [2, 3, 5, 13, 23, 67, 182, 533])
        self.assertEqual([row["area_equals_neither_U_nor_V_count"] for row in rows],
                         [0, 2, 13, 54, 221, 838, 3160, 12082])
        self.assertTrue(all(row["area_marginal_equals_U_marginal"] and
                            row["area_marginal_equals_V_marginal"] for row in rows))
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["joint_match_if_U_is_area_orders"], [])
        self.assertEqual(summary["joint_match_if_V_is_area_orders"], [1])
        self.assertTrue(summary["finite_census_is_not_arbitrary_order_proof"])

    def test_07_astb_and_internal_identity_replay(self) -> None:
        for row in self.result["finite_complete_censuses"]:
            n = row["paths_checked"]
            self.assertEqual(row["distinct_astb_images"], n)
            self.assertEqual(row["hook_partition_identity_checks"], n)
            self.assertEqual(row["reverse_complement_symmetry_checks"], n)
            self.assertEqual(row["U_minus_V_partition_identity_checks"], n)
            self.assertTrue(row["balanced_word_set_exact_by_cardinality"])
            self.assertEqual(len(row["rows_sha256"]), 64)

    def test_08_four_endpoints_emit_identical_bytes(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                           PYTHONPATH=str(ROOT / "src"))
        commands = [
            [sys.executable, "-m", "typeb.transport.oblomkov_astb_interface"],
            [sys.executable, "-O", "-m", "typeb.transport.oblomkov_astb_interface"],
            [sys.executable, str(INDEPENDENT)],
            [sys.executable, "-O", str(INDEPENDENT)],
        ]
        for command in commands:
            with self.subTest(command=command):
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True)
                self.assertEqual(completed.stderr, b"")
                self.assertEqual(completed.stdout, self.raw)

    def test_09_no_overwrite_tamper_rejection_and_frozen_identities(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            transport.write_new(self.result, path)
            with self.assertRaises(transport.VerificationError):
                transport.write_new(self.result, path)
            path.write_bytes(path.read_bytes() + b" ")
            with self.assertRaises(transport.VerificationError):
                transport.verify_witness(path)
        self.assertEqual(sha256(ROOT / "src" / "typeb" / "transport" /
                                "oblomkov_astb_interface.py"), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)

    def test_10_registry_navigation_and_previous_witnesses_unchanged(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 224)
        self.assertFalse(registry["snapshot"]["original_problem_solved"])
        self.assertEqual(len(registry["claims"]), 138)
        historical = [row for row in registry["claims"] if row["id"] in
                      {"T416", "T417", "T418", "T419"}]
        self.assertEqual([row["id"] for row in historical],
                         ["T416", "T417", "T418", "T419"])
        for claim in historical:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "见证" / "运输" /
                                "terminal-gap-five-complete-fibers.json"),
                         "22812a9e4fee5299c2eb488e08be2e65d5dea897db654a8f77f7a203da3970ba")
        self.assertEqual(sha256(ROOT / "见证" / "运输" /
                                "area-seven-constructive-residual.json"),
                         "fc77f1a1ac077254007101b0c6f19a007e1a608bc5b6d89d6339e971cfd452f0")
        for path in (ROOT / "文档" / "定理" / "Oblomkov平衡路径ASTB接口.md",
                     ROOT / "思维过程" / "第223轮-2026-12-10.md"):
            self.assertTrue(path.is_file())


if __name__ == "__main__":
    unittest.main(verbosity=2)
