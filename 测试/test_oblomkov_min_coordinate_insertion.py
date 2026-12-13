#!/usr/bin/env python3
from __future__ import annotations

from collections import Counter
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

from typeb.transport import oblomkov_depth_marginal as previous
from typeb.transport import oblomkov_min_coordinate_insertion as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-min-coordinate-insertion.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov最低坐标插入验证.py"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-marginal.json"
EXPECTED_WITNESS_SHA256 = "624e69447bb3d601ad01aa014e839ca121d0686378bcf4f661acb5530d76192c"
EXPECTED_MODULE_SHA256 = "388edc737f1a076b896bb8d9b7dd04d4c4cc11b40617ec2f97468ab3e0816f8e"
EXPECTED_INDEPENDENT_SHA256 = "c6622b70995f9c6cea5984dd71d9d6da85a98d90851861c862599ae3fc07183c"
EXPECTED_OLD_WITNESS_SHA256 = "47ef84d7a329e1f400897f401cb7fbdae6e5bc7ab691d453d526c5c440d441bd"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round225Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_metadata_hashes_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 12484)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/oblomkov_min_coordinate_insertion.py"),
                         EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_WITNESS_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (225, 231))
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used", "old_formal_witnesses_modified",
                    "github_uploaded", "update_package_created", "full_repository_tests_run",
                    "next_round_started", "natural_area_partner_constructed",
                    "original_problem_solved", "general_marginal_theorem_proved",
                    "U_depth_recurrence_proved"):
            self.assertFalse(metadata[key])

    def test_02_depth_is_one_minus_minimum_b(self) -> None:
        for word in ("10", "01", "1001", "0101", "0011", "110001", "010011", "000111"):
            row = transport.depth_coordinate_certificate(word)
            self.assertEqual(row["depth"], 1 - min(row["b"]))
        self.assertEqual(transport.depth_coordinate_certificate("1001")["minimum_b"], 0)
        self.assertEqual(transport.depth_coordinate_certificate("0011")["minimum_b"], -1)
        rows = self.result["finite_first_minimum_censuses"]
        self.assertEqual([row["order"] for row in rows], list(range(1, 11)))
        self.assertEqual(sum(row["words"] for row in rows), 250952)
        self.assertEqual(sum(row["injective_01_images"] for row in rows), 250952)

    def test_03_general_pair_insertion_coordinate_and_crossing_formula(self) -> None:
        row = transport.pair_insertion_certificate("1001", 3, "01")
        self.assertEqual((row["new_b"], row["crossings"], row["U_delta"]), (-1, 0, 3))
        reverse = transport.pair_insertion_certificate("1001", 3, "10")
        self.assertEqual((reverse["new_b"], reverse["crossings"], reverse["U_delta"]), (0, 2, 3))
        start = transport.pair_insertion_certificate("1001", 0, "01")
        self.assertEqual(start["new_b"], 0)
        self.assertGreaterEqual(start["image_depth"], start["depth"])
        rows = self.result["finite_general_pair_insertion_censuses"]
        self.assertEqual(sum(row["operations"] for row in rows), 134140)
        self.assertTrue(all(row["all_coordinate_and_U_formulas_pass"] for row in rows))
        self.assertTrue(all(row["all_depths_nondecreasing"] for row in rows))

    def test_04_first_minimum_01_is_injective_and_realizes_down_branch(self) -> None:
        row = transport.first_minimum_01_certificate("1001")
        self.assertEqual(row["image"], "100011")
        self.assertEqual((row["depth"], row["image_depth"], row["U_delta"]), (1, 2, 3))
        self.assertTrue(row["unique_image_minimum"])
        for n in range(2, 7):
            images = set()
            for word in previous.balanced_words(n - 1):
                image = transport.first_minimum_01_certificate(word)["image"]
                self.assertNotIn(image, images)
                images.add(image)
            for r in range(1, n + 1):
                expected = Counter({(key[0] + 2 * r - 1,): value
                                    for key, value in previous.actual_depth_distribution(n - 1, r - 1).items()})
                actual = Counter()
                for word in previous.balanced_words(n - 1):
                    if previous.depth(word) == r - 1:
                        actual[(transport.first_minimum_01_certificate(word)["image_U"],)] += 1
                self.assertEqual(actual, expected)

    def test_05_minimum_coordinate_insertions_never_have_zero_crossings(self) -> None:
        rows = self.result["finite_minimum_coordinate_censuses"]
        self.assertEqual(sum(row["minimum_coordinate_insertions"] for row in rows), 94846)
        self.assertEqual(sum(row["zero_crossing_cases"] for row in rows), 0)
        self.assertTrue(all(row["all_U_deltas_at_least_2r"] for row in rows))
        word = "0101"
        r = previous.depth(word)
        m = 1 - r
        h = previous.heights(word)
        tested = 0
        for cut in range(len(word) + 1):
            for pair in ("01", "10"):
                if h[cut] + (pair == "10") == m:
                    row = transport.pair_insertion_certificate(word, cut, pair)
                    self.assertGreaterEqual(row["crossings"], 1)
                    self.assertGreaterEqual(row["U_delta"], 2 * r)
                    tested += 1
        self.assertEqual(tested, 5)

    def test_06_first_minimum_10_exact_formula_and_equality_condition(self) -> None:
        expected = {"1001": 3, "101001": 4, "0011": 4, "0101": 3}
        for word, delta in expected.items():
            row = transport.first_minimum_10_certificate(word)
            self.assertEqual(row["U_delta"], delta)
            self.assertEqual(row["U_delta"],
                             2 * row["depth"] - 1 + row["old_minimum_count"]
                             + row["next_minimum_before_count"])
        self.assertFalse(transport.first_minimum_10_certificate("1001")["exactly_target_even_shift"])
        self.assertTrue(transport.first_minimum_10_certificate("0011")["exactly_target_even_shift"])
        examples = self.result["exact_examples"]
        self.assertEqual([(row["word"], row["01_delta"], row["10_delta"]) for row in examples],
                         [("1001", 3, 3), ("101001", 3, 4),
                          ("0011", 5, 4), ("0101", 3, 3)])

    def test_07_even_shift_sources_are_exactly_previous_01_images(self) -> None:
        rows = self.result["finite_first_minimum_censuses"]
        self.assertTrue(all(row["even_shift_sources_equal_previous_01_images"] for row in rows))
        self.assertEqual([row["reverse_10_exactly_even_shift_words"] for row in rows],
                         [math.comb(2 * (n - 1), n - 1) for n in range(1, 11)])
        for word in ("01", "0110", "0011", "100011"):
            inverse = transport.even_shift_source_inverse_certificate(word)
            self.assertTrue(inverse["round_trip"])
            if inverse["previous"]:
                self.assertEqual(transport.first_minimum_01_certificate(inverse["previous"])["image"], word)
            else:
                self.assertEqual(word, "01")
        with self.assertRaises(transport.VerificationError):
            transport.even_shift_source_inverse_certificate("1001")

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
        main_source = (ROOT / "src/typeb/transport/oblomkov_min_coordinate_insertion.py").read_text()
        independent_source = INDEPENDENT.read_text()
        self.assertNotIn("load_targets", main_source)
        self.assertNotIn("milp", main_source)
        self.assertNotIn("from typeb", independent_source)
        document = (ROOT / "文档/定理/Oblomkov最低坐标插入与递归障碍.md").read_text()
        for phrase in ("定理231.6", "完整递归仍未闭合", "一般阶 \\(U\\)=面积边际",
                       "不自动开始第226轮", "不集中执行全仓测试"):
            self.assertIn(phrase, document)
        self.assertTrue(self.result["evidence_summary"]["general_marginal_remains_unresolved"])

    def test_10_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 228)
        self.assertEqual(len(registry["claims"]), 159)
        self.assertEqual([row["id"] for row in registry["claims"][-5:]],
                         ["T441", "T442", "T443", "T444", "T445"])
        historical = [row for row in registry["claims"]
                      if row["id"] in {"T425", "T426", "T427", "T428", "T429"}]
        self.assertEqual([row["id"] for row in historical],
                         ["T425", "T426", "T427", "T428", "T429"])
        for claim in historical:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        old = next(row for row in registry["claims"] if row["id"] == "T424")
        self.assertEqual(old["witnesses"][0]["sha256"], EXPECTED_OLD_WITNESS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计459条", readme)
        self.assertIn("第228轮", readme)


if __name__ == "__main__":
    unittest.main()
