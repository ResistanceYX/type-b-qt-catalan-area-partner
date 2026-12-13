#!/usr/bin/env python3
from __future__ import annotations

import json
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import oblomkov_astb_interface as ob
from typeb.transport import oblomkov_depth_marginal as depth_transport
from typeb.transport import oblomkov_valley_lowest_terms as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-valley-lowest-terms.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov最低谷删除与最低两项验证.py"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-min-coordinate-insertion.json"
EXPECTED_WITNESS_SHA256 = "c343a5e5e848b429aa80417be3fdc4184580f9394039daa140d3a051763f7850"
EXPECTED_MODULE_SHA256 = "4b51c9da70d43d59bad19f282c2c5162eb2101c13db88e10ea20d36150640879"
EXPECTED_INDEPENDENT_SHA256 = "390e3ccc784aff37e5ab7090d128486a20394cf8c520ff5dc196a94ba7a3e0ba"
EXPECTED_OLD_WITNESS_SHA256 = "624e69447bb3d601ad01aa014e839ca121d0686378bcf4f661acb5530d76192c"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round226Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_metadata_hashes_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 41918)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/oblomkov_valley_lowest_terms.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (226, 232))
        self.assertTrue(metadata["depth_layer_lowest_two_terms_proved"])
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used", "old_formal_witnesses_modified",
                    "github_uploaded", "update_package_created", "full_repository_tests_run",
                    "next_round_started", "natural_area_partner_constructed",
                    "original_problem_solved", "general_marginal_theorem_proved",
                    "U_depth_recurrence_proved", "area_target_individual_second_exponent_identified"):
            self.assertFalse(metadata[key])

    def test_02_first_valley_deletion_exact_examples(self) -> None:
        expected = {
            "01": ("", 0, 0, 1),
            "0110": ("10", 0, 0, 1),
            "1001": ("10", 1, 0, 2),
            "0011": ("01", 0, 1, 3),
            "0101": ("01", 1, 1, 2),
        }
        for word, (parent, crossings, parent_depth, delta) in expected.items():
            row = transport.first_valley_deletion_certificate(word)
            self.assertEqual((row["parent"], row["crossings"],
                              row["parent_depth"], row["U_delta"]),
                             (parent, crossings, parent_depth, delta))
            self.assertEqual(row["U_delta"], 2 * row["depth"] - 1 + row["crossings"])
            self.assertEqual(row["zero_crossing_F_round_trip"], crossings == 0)
        same = transport.first_valley_deletion_certificate("0101")
        self.assertGreaterEqual(same["U_delta"], 2 * same["depth"])

    def test_03_dyck_valley_bound_and_low_basis(self) -> None:
        for n in range(1, 9):
            self.assertEqual(transport.dyck_low_dinv_certificate(transport.base_zero(n))["U"], 0)
            for j in range(1, n):
                word = transport.base_second(n, j)
                row = transport.dyck_low_dinv_certificate(word)
                self.assertEqual((row["U"], row["valleys"]), (1, 1))
        self.assertEqual(transport.base_second(4, 2), "11011000")
        self.assertEqual(ob.statistics("11011000")["U"], 1)

    def test_04_finite_census_totals_and_all_layer_prefixes(self) -> None:
        rows = self.result["finite_censuses"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 11)))
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["balanced_words"], 250952)
        self.assertEqual(summary["depth_layers"], 65)
        self.assertEqual(summary["first_valley_deletions"], 227239)
        self.assertEqual(summary["zero_crossing_F_round_trips"], 66197)
        self.assertEqual(summary["lowest_F_orbit_images_checked"], 615)
        for row in rows:
            n = row["order"]
            self.assertEqual(row["parent_depth_r"] + row["parent_depth_r_minus_1"],
                             row["first_valley_deletions"])
            for layer in row["layers"]:
                r = layer["depth"]
                self.assertEqual(layer["minimum_exponent"], r * r)
                self.assertEqual(layer["minimum_coefficient"], 1)
                self.assertEqual(layer["minimum_word"], transport.minimum_word(n, r))
                self.assertEqual(layer["second_words"],
                                 sorted(transport.expected_second_words(n, r)))

    def test_05_unique_minimum_and_f_orbit(self) -> None:
        for n in range(1, 9):
            for r in range(n + 1):
                word = transport.minimum_word(n, r)
                self.assertEqual(depth_transport.depth(word), r)
                self.assertEqual(ob.statistics(word)["U"], r * r)
                transport.check_lowest_f_orbits(n, r)
        self.assertEqual(transport.minimum_word(4, 2), "00111100")

    def test_06_second_term_explicit_classification_and_coefficients(self) -> None:
        for n in range(2, 9):
            for r in range(1, n):
                words = transport.expected_second_words(n, r)
                self.assertEqual(len(words), n - r)
                self.assertIn(transport.exceptional_second_word(n, r), words)
                for word in words:
                    self.assertEqual(depth_transport.depth(word), r)
                    self.assertEqual(ob.statistics(word)["U"], r * r + 1)
            self.assertEqual(transport.expected_second_words(n, n), set())
        self.assertEqual(transport.exceptional_second_word(4, 2), "11000011")
        self.assertEqual(transport.ordinary_second_word(4, 2, 1), "00111010")

    def test_07_exact_examples_and_unsolved_recurrence_boundary(self) -> None:
        examples = self.result["exact_examples"]
        self.assertEqual([[row["word"] for row in entry["words"]] for entry in examples],
                         [["00111100", "00111010", "11000011"],
                          ["011100", "011010", "110001"]])
        self.assertTrue(self.result["evidence_summary"]["general_U_depth_recurrence_remains_unproved"])
        self.assertTrue(self.result["evidence_summary"]["general_marginal_remains_unresolved"])
        self.assertIn("Only the lowest two exponents", self.result["scope_boundary"])

    def test_08_independent_ordinary_optimized_and_readonly_replay(self) -> None:
        env = dict(os.environ, PYTHONPATH="src", PYTHONDONTWRITEBYTECODE="1")
        outputs = []
        for optimized in (False, True):
            command = [sys.executable] + (["-O"] if optimized else []) + [str(INDEPENDENT)]
            outputs.append(subprocess.check_output(command, cwd=ROOT, env=env))
        self.assertEqual(outputs, [self.raw, self.raw])
        for optimized in (False, True):
            command = [sys.executable] + (["-O"] if optimized else []) + [str(INDEPENDENT), "--verify"]
            subprocess.check_call(command, cwd=ROOT, env=env,
                                  stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def test_09_overwrite_tamper_source_and_document_boundaries(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "witness.json"
            transport.write_new(self.result, target)
            self.assertEqual(target.read_bytes(), self.raw)
            with self.assertRaises(transport.VerificationError):
                transport.write_new(self.result, target)
            changed = json.loads(self.raw)
            changed["metadata"]["U_depth_recurrence_proved"] = True
            target.write_bytes(transport.canonical_bytes(changed))
            with self.assertRaises(transport.VerificationError):
                transport.verify_witness(target)
        main_source = (ROOT / "src/typeb/transport/oblomkov_valley_lowest_terms.py").read_text()
        independent_source = INDEPENDENT.read_text()
        self.assertNotIn("load_targets", main_source)
        self.assertNotIn("milp", main_source)
        self.assertNotIn("from typeb", independent_source)
        document = (ROOT / "文档/定理/Oblomkov最低谷删除与深度层最低两项.md").read_text()
        for phrase in ("定理232.4", "最低两项及等号字完全闭合", "完整实际递归和一般阶边际仍未解决",
                       "不自动开始第227轮", "不集中执行全仓测试"):
            self.assertIn(phrase, document)

    def test_10_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 228)
        self.assertEqual(len(registry["claims"]), 159)
        self.assertEqual([row["id"] for row in registry["claims"][-5:]],
                         ["T441", "T442", "T443", "T444", "T445"])
        historical = [row for row in registry["claims"]
                      if row["id"] in {"T430", "T431", "T432", "T433", "T434"}]
        self.assertEqual(len(historical), 5)
        for claim in historical:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        old = next(row for row in registry["claims"] if row["id"] == "T429")
        self.assertEqual(old["witnesses"][0]["sha256"], EXPECTED_OLD_WITNESS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计459条", readme)
        self.assertIn("第228轮", readme)


if __name__ == "__main__":
    unittest.main()
