#!/usr/bin/env python3
"""Round 206 focused acceptance for generalized low-row padding and 2N/4N bounds."""
from __future__ import annotations

import ast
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

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from typeb.transport import low_row_generalized_padding as transport
from typeb.transport import other_target_fiber_transport as previous
from typeb.transport import sk17_block_pair_fiber as block

WITNESS = ROOT / "见证/运输/low-row-generalized-padding.json"
INDEPENDENT = ROOT / "测试/只读低行广义填充验证.py"
EXPECTED_SIZE = 274935
EXPECTED_SHA256 = "2cc39736bc0d09aa3372c6b89fc5c65435f85fe795f64a64e9695f22b7c41b24"
ROUND205_SHA256 = "8f922c829e2214b554d8caf3a815878a1d30a03607a54fec70a8d7633444f750"
ROUND204_SHA256 = "eec0c4cc48f8544979220724c1592c15339ba9431b7e3a3982394b70d05b6b96"
ROUND203_SHA256 = "1d086975edd2a1aad7d5475fbeb540359641c779988bb405fcec2f271367c90c"
ROUND202_SHA256 = "ad17beaa5b6c546912eb906a546477535c3ea7e9501fd46fa9341204ec1c73b7"


def run_python(*arguments: str, optimized: bool = False) -> subprocess.CompletedProcess:
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(SRC) + (
        os.pathsep + environment["PYTHONPATH"] if environment.get("PYTHONPATH") else "")
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    command = [sys.executable, "-W", "error"]
    if optimized:
        command.append("-O")
    command.extend(arguments)
    return subprocess.run(command, cwd=ROOT, env=environment, capture_output=True, check=False)


class Round206LowRowGeneralizedPaddingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_canonical_round_trip_and_complete_rebuild(self) -> None:
        self.assertEqual((len(self.raw), hashlib.sha256(self.raw).hexdigest()),
                         (EXPECTED_SIZE, EXPECTED_SHA256))
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        rebuilt = transport.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(transport.canonical_bytes(rebuilt), self.raw)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (206, 212))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)

    def test_02_independent_standard_library_normal_optimized_and_read_only(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读低行广义填充验证.py", optimized=optimized)
                self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
                self.assertEqual(done.stdout, self.raw)
                self.assertEqual(done.stderr, b"")
                self.assertEqual(hashlib.sha256(done.stdout).hexdigest(), EXPECTED_SHA256)
        source = INDEPENDENT.read_text(encoding="utf-8")
        imported = set()
        for node in ast.walk(ast.parse(source)):
            if isinstance(node, ast.Import):
                imported.update(alias.name.split(".")[0] for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported.add(node.module.split(".")[0])
        self.assertNotIn("typeb", imported)
        self.assertNotIn("pathlib", imported)
        for forbidden in ("open(", "Path(", "read_bytes(", "read_text(",
                          "write_bytes(", "write_text("):
            self.assertNotIn(forbidden, source)
        self.assertIn("sys.stdout.buffer.write", source)

    def test_03_base_sources_match_round204_and_extra_three_boundary(self) -> None:
        base = self.result["base_seven_source_system"]
        old = block.base_block_system()
        self.assertEqual([(x["member_code"], x["key_code"], x["word"])
                          for x in base["members"]],
                         [(x["member_code"], x["key_code"], x["word"])
                          for x in old["members"]])
        self.assertEqual(base["source_word_count"], 7)
        self.assertEqual({x["key_code"]: x["constructed_word_count"]
                          for x in base["key_groups"]}, {"sk15": 2, "sk17": 4,
                                                        "satellite_singleton": 1})
        extra = self.result["order_thirteen_extra_actual_word_boundary"]
        self.assertEqual(extra["extra_actual_word_count"], 3)
        self.assertEqual(extra["seven_source_low_row_edge_count_at_order_thirteen"], 0)
        self.assertFalse(extra["all_actual_incoming_sources_classified"])
        self.assertEqual({x["word"] for x in extra["extra_actual_words"]},
                         set(previous.EXPECTED_UNHIT_ACTUAL_WORDS))

    def test_04_local_swap_partition_signature_and_permutation_commutation(self) -> None:
        for n in range(14, 21):
            k = n - 13
            for m in range(k + 1):
                for unit in transport.reachable_units(k, m):
                    G = unit["G"]
                    for member in transport.base_source_system()["members"]:
                        word = transport.generalized_word(n, member["word"], G)
                        partition = transport.generalized_partition(
                            n, tuple(member["strict_partition"]), G)
                        self.assertEqual(transport.root_filter_partition(n, word), partition)
                        self.assertEqual(transport.path_from_partition(n, partition), word)
                        actual = transport.path_record(word)
                        self.assertEqual(actual["area"], 10 + m)
                        self.assertEqual(tuple(actual["descent_positions"]),
                                         transport.generalized_signature(
                                             k, tuple(member["descent_positions"]), G))
        for n, G in ((16, (0, 1)), (17, (1, 2)), (18, (0, 1, 2)),
                     (18, (0, 2, 3)), (19, (0, 2, 3, 5))):
            for member in transport.base_source_system()["members"]:
                expected = transport.generalized_word(n, member["word"], G)
                for permutation in itertools.permutations(G):
                    word = "NE" * (n - 13) + member["word"]
                    for row in permutation:
                        word, reason = transport.augmented_loss_word(n, word, row)
                        self.assertIsNotNone(word, (n, G, permutation, reason))
                    self.assertEqual(word, expected)

    def test_05_complete_old_A_B_C_classification_and_representation_identity(self) -> None:
        rows = self.result["signature_classification_replays"]
        self.assertEqual(len(rows), 48)
        self.assertEqual(sum(row["reachable_G_count"] for row in rows), 2648)
        self.assertEqual(sum(row["ordered_representation_count"] for row in rows), 4660)
        self.assertEqual(sum(row["N"] for row in rows), 2052)
        self.assertEqual(sum(row["w"] for row in rows), 596)
        for k in range(0, 16):
            for m in range(k + 2):
                units = transport.reachable_units(k, m)
                formula = transport.class_formula(k, m)
                counts = {name: sum(row["category"] == name for row in units)
                          for name in ("old", "A", "B", "C")}
                self.assertEqual(counts, {"old": formula["w"], "A": formula["A"],
                                          "B": formula["B"], "C": formula["C"]}, (k, m))
                self.assertEqual(sum(row["representation_count"] for row in units),
                                 formula["d"] * formula["v"])
                self.assertEqual(formula["d"] * formula["v"],
                                 (m + 1) * formula["w"] + 2 * formula["A"] +
                                 formula["B"] + formula["C"])
                if not formula["v"]:
                    self.assertEqual(formula["N"], 0)
        example = transport.class_formula(3, 1)
        self.assertEqual((example["v"], example["A"], example["B"],
                          example["C"], example["N"]), (2, 1, 0, 2, 3))
        adjacent = [row for row in transport.reachable_units(3, 1)
                    if row["G"] == (0, 1)][0]
        self.assertEqual(adjacent["category"], "A")
        self.assertEqual(len(adjacent["representations"]), 2)

    def test_06_signature_recovery_three_tails_and_symbolic_old_family_gate(self) -> None:
        for row in self.result["signature_classification_replays"]:
            k, m = row["shift_k"], row["target_padding_size"]
            for unit in transport.reachable_units(k, m):
                G = unit["G"]
                signatures = []
                for key in transport.base_source_system()["key_groups"]:
                    signature = transport.generalized_signature(
                        k, tuple(key["descent_positions"]), G)
                    self.assertEqual(transport.low_even_rows(k, signature), G)
                    invariant = transport.normalized_new_invariants(k, m, signature)
                    self.assertEqual((invariant["even_constant_C"],
                                      invariant["high_tail_above_14"]), (2, []))
                    signatures.append(signature)
                self.assertEqual(len(set(signatures)), 3)
                self.assertEqual(len({tuple(p - 2 * k for p in sig if p > 2 * k + 3)
                                      for sig in signatures}), 3)
        old_c2 = self.result["arbitrary_order_theorem"]["old_c2_family_table"]
        self.assertEqual(len(old_c2), 3)
        self.assertTrue(all(row["high_tail_above_14"] == [22] for row in old_c2))

    def test_07_word_level_replays_actual_counts_and_nonclosure(self) -> None:
        rows = self.result["word_level_low_row_replays"]
        self.assertEqual(len(rows), 19)
        summary = self.result["summary"]
        self.assertEqual((summary["word_level_reachable_G_count"],
                          summary["word_level_ordered_representation_count"],
                          summary["word_level_new_cell_count"],
                          summary["word_level_old_cell_count"]), (155, 223, 109, 46))
        self.assertEqual(summary["strict_inverse_target_word_count"], 1085)
        self.assertEqual(summary["actual_low_row_edge_replay_count"], 1561)
        self.assertEqual((summary["new_actual_keys_in_word_replays"],
                          summary["new_actual_words_in_word_replays"],
                          summary["new_collision_keys_in_word_replays"],
                          summary["new_actual_deficit_in_word_replays"]), (327, 763, 218, 436))
        self.assertEqual(summary["round205_target_keys_compared_in_word_replays"], 1749)
        self.assertEqual(summary["extra_205_actual_words_compared"], 159)
        for row in rows:
            self.assertTrue(row["all_low_row_signatures_disjoint_from_round205_targets"])
            self.assertEqual(row["new_actual_key_count"], 3 * row["N"])
            self.assertEqual(row["new_actual_word_count"], 7 * row["N"])
            self.assertEqual(row["new_collision_key_count"], 2 * row["N"])
            self.assertEqual(row["new_actual_key_deficit"], 4 * row["N"])
            self.assertTrue(row["extra_205_words_are_not_low_row_images"])
        self.assertFalse(summary["round205_57_word_system_closed_under_all_low_row_images"])
        self.assertFalse(summary["extra_three_actual_words_are_seven_source_low_row_images"])
        self.assertFalse(summary["extra_three_all_actual_incoming_sources_classified"])

    def test_08_all_41_old_source_keys_nonempty_finite_cross_check(self) -> None:
        for k, m in ((4, 0), (5, 1), (6, 2)):
            n = k + 13
            low = set()
            new = set()
            old = set()
            base = transport.base_source_system()
            for unit in transport.reachable_units(k, m):
                signatures = {transport.generalized_signature(
                    k, tuple(key["descent_positions"]), unit["G"])
                    for key in base["key_groups"]}
                low.update(signatures)
                (old if unit["category"] == "old" else new).update(signatures)
            old_sources = set()
            for H in transport.target_padding_choices(k, m + 1):
                for source in previous.other_source_keys_41():
                    old_sources.add(previous.lift_signature(
                        n, tuple(source["descent_positions"]), H))
            self.assertTrue(old <= old_sources)
            self.assertTrue(new.isdisjoint(old_sources))
            targets_205 = {previous.lift_signature(n, tuple(sig), F)
                           for F in transport.target_padding_choices(k, m)
                           for sig in previous.EXPECTED_TARGET_KEY_SIGNATURES}
            self.assertTrue(low.isdisjoint(targets_205))

    def test_09_two_N_four_N_bounds_and_corrected_examples(self) -> None:
        for n in range(1, 41):
            for area in range(9, 25):
                row = transport.improved_lower_bound(n, area)
                old = previous.improved_lower_bound(n, area)
                N = row["N"]
                self.assertEqual(row["round205_collision_key_lower_bound"],
                                 old["improved_collision_key_lower_bound"])
                self.assertEqual(row["round205_cardinality_weighted_deficit_lower_bound"],
                                 old["improved_cardinality_weighted_deficit_lower_bound"])
                self.assertEqual(row["improved_collision_key_lower_bound"],
                                 old["improved_collision_key_lower_bound"] + 2 * N)
                self.assertEqual(row["improved_cardinality_weighted_deficit_lower_bound"],
                                 old["improved_cardinality_weighted_deficit_lower_bound"] + 4 * N)
                self.assertEqual((row["new_actual_key_count_lower_bound"],
                                  row["new_actual_path_count_lower_bound"]), (3 * N, 7 * N))
        self.assertEqual((transport.improved_lower_bound(13, 10)["improved_collision_key_lower_bound"],
                          transport.improved_lower_bound(13, 10)["improved_cardinality_weighted_deficit_lower_bound"]),
                         (18, 43))
        self.assertEqual((transport.improved_lower_bound(14, 10)["improved_collision_key_lower_bound"],
                          transport.improved_lower_bound(14, 10)["improved_cardinality_weighted_deficit_lower_bound"]),
                         (22, 54))
        self.assertEqual((transport.improved_lower_bound(13, 9)["improved_collision_key_lower_bound"],
                          transport.improved_lower_bound(13, 9)["improved_cardinality_weighted_deficit_lower_bound"]),
                         (32, 64))

    def test_10_write_new_refuses_overwrite_and_tamper_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            transport.write_new(self.result, path)
            self.assertEqual(path.read_bytes(), self.raw)
            with self.assertRaises(transport.VerificationError):
                transport.write_new(self.result, path)
            path.write_bytes(b"{}")
            with self.assertRaises(transport.VerificationError):
                transport.verify_witness(path)
        with self.assertRaises(transport.VerificationError):
            transport.write_new(self.result, WITNESS)

    def test_11_registry_navigation_theorem_log_and_reproduction(self) -> None:
        done = run_python("测试/检查登记02.py")
        self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
        report = json.loads(done.stdout)
        self.assertEqual((report["base_claims_checked"], report["segment_claims_checked"],
                          report["combined_claims"], report["through_round"]),
                         (300, 68, 368, 207))
        raw = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(raw["snapshot"]["through_round"], 207)
        claims = {claim["id"]: claim for claim in raw["claims"]}
        self.assertEqual([claim["id"] for claim in raw["claims"][-8:-4]],
                         ["T347", "T348", "T349", "T350"])
        for identifier in ("T347", "T348", "T349", "T350"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertFalse(claims[identifier]["conditional_target"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "成果02.md").read_text(encoding="utf-8")
        roadmap = (ROOT / "文档/路线图02.md").read_text(encoding="utf-8")
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "文档/复现02.md").read_text(encoding="utf-8")
        theorem = (ROOT / "文档/定理/低行广义填充闭包.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程/第206轮-2026-12-09.md").read_text(encoding="utf-8")
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn("当前正式成果到第207轮", readme)
        self.assertIn("low-row-generalized-padding.json", readme)
        self.assertIn(EXPECTED_SHA256, readme)
        self.assertIn("T347—T350", outcomes)
        self.assertIn("两卷合计364条", outcomes)
        self.assertIn("当前全局路线裁决（第207轮）", roadmap)
        self.assertIn("不自动开始第207轮", roadmap)
        self.assertIn("| 212 |", index)
        self.assertIn("第206轮-2026-12-09.md", index)
        self.assertIn("第206轮聚焦验收记录", reproduction)
        self.assertIn(EXPECTED_SHA256, reproduction)
        self.assertIn("test_low_row_generalized_padding.py", quick)
        self.assertIn("只读低行广义填充验证.py", quick)
        for text in ("212.5", "2N_a", "4N_a", "22", "54", "不自动开始第207轮"):
            self.assertIn(text, theorem)
        self.assertIn("按你的想法开始第206轮", log)
        self.assertIn(EXPECTED_SHA256, log)

    def test_12_summary_boundaries_and_old_fixed_hashes(self) -> None:
        summary = self.result["summary"]
        for field in ("general_actual_target_saturation_claimed",
                      "area_nine_arbitrary_order_classification_claimed",
                      "area_ten_arbitrary_order_classification_claimed",
                      "extra_three_all_actual_incoming_sources_classified",
                      "saved_target_coefficients_used", "solver_used",
                      "natural_area_partner_constructed", "natural_area_partner_excluded",
                      "actual_individual_second_exponent_identified",
                      "arbitrary_order_saved_target_proved",
                      "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(summary[field], field)
        expected = {
            "见证/运输/other-target-fiber-transport.json": ROUND205_SHA256,
            "见证/运输/sk17-block-pair-fiber.json": ROUND204_SHA256,
            "见证/运输/sextuple-incoming-graph-transport.json": ROUND203_SHA256,
            "见证/运输/residual-sextuple-core-confluence.json": ROUND202_SHA256,
            "见证/运输/multikey-even-gate-confluence.json": "ed3a272f31851f762c57437409b23743b7a955841294d9ca253dd985d784bc22",
            "主张登记.yaml": "7749a207ea2932e451196b3f84129224e599d7379cb0f77efa16a290489f641b",
            "成果.md": "4c0fa68f7cb61d203c89eb2431b55d6e035c6f22351033cd1d655919a02dd503",
        }
        for path, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / path).read_bytes()).hexdigest(), digest, path)


if __name__ == "__main__":
    unittest.main(verbosity=2)
