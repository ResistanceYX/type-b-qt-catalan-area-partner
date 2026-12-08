#!/usr/bin/env python3
"""Round 204 focused acceptance for the sk17 block-pair fiber system."""
from __future__ import annotations

import ast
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

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from typeb.transport import sk17_block_pair_fiber as transport

WITNESS = ROOT / "见证/运输/sk17-block-pair-fiber.json"
INDEPENDENT = ROOT / "测试/只读sk17块对纤维验证.py"
EXPECTED_SIZE = 1267741
EXPECTED_SHA256 = "eec0c4cc48f8544979220724c1592c15339ba9431b7e3a3982394b70d05b6b96"
ROUND203_SHA256 = "1d086975edd2a1aad7d5475fbeb540359641c779988bb405fcec2f271367c90c"
ROUND202_SHA256 = "ad17beaa5b6c546912eb906a546477535c3ea7e9501fd46fa9341204ec1c73b7"
ROUND201_SHA256 = "ed3a272f31851f762c57437409b23743b7a955841294d9ca253dd985d784bc22"
ROUND200_SHA256 = "fdba20f6bdc3208d2abeffe99c24b11cb1ce277e2faa3d72a5bbe2697bb5057c"
ROUND199_SHA256 = "36cb42c49c6b1efc7a575df82c55d45e21faf7a9a33fc120207f054eafe25012"
ROUND198_SHA256 = "27ee559a6c6a285422ac81062355f32e06d20ff300ce9f83a9fe81002dc187e3"
ROUND197_SHA256 = "e77e0ca58edc3babfb0d89872c32880a92b1def5cbfc9b6d8c37b9b417438f25"


def run_python(*arguments: str, optimized: bool = False) -> subprocess.CompletedProcess:
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(SRC) + (
        os.pathsep + environment["PYTHONPATH"] if environment.get("PYTHONPATH") else "")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(arguments)
    return subprocess.run(command, cwd=ROOT, env=environment, capture_output=True, check=False)


class Round204Sk17BlockPairFiberTests(unittest.TestCase):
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
        self.assertEqual((metadata["round"], metadata["section"]), (204, 210))
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_formal_witnesses_modified"])
        self.assertFalse(metadata["github_uploaded"])
        self.assertTrue(metadata["packaging_deferred_until_after_round_205"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读sk17块对纤维验证.py", optimized=optimized)
                self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
                self.assertEqual(done.stdout, self.raw)
                self.assertEqual(done.stderr, b"")
                self.assertEqual(hashlib.sha256(done.stdout).hexdigest(), EXPECTED_SHA256)

    def test_03_base_seven_words_three_keys_and_exact_decorations(self) -> None:
        base = self.result["order_thirteen_seven_word_block_system"]
        self.assertEqual(base, transport.base_block_system())
        self.assertEqual((base["constructed_word_count"], base["constructed_key_count"]), (7, 3))
        self.assertEqual(base["key_cardinalities"],
                         {"sk15": 2, "sk17": 4, "satellite_singleton": 1})
        self.assertEqual((base["previous_constructed_word_count"],
                          base["extra_actual_sk17_word_count"],
                          base["new_singleton_satellite_word_count"]), (4, 2, 1))
        self.assertEqual(len({row["word"] for row in base["members"]}), 7)
        expected_signatures = {
            "sk15": [1, 3, 6, 9, 12, 15, 19, 21, 23],
            "sk17": [1, 3, 6, 9, 12, 15, 19, 23],
            "satellite_singleton": [1, 3, 6, 9, 12, 15, 17, 19, 23],
        }
        for group in base["key_groups"]:
            code = group["key_code"]
            self.assertEqual(group["descent_positions"], expected_signatures[code])
            self.assertEqual(group["constructed_word_count"], len(group["constructed_words"]))
            self.assertFalse(group["actual_global_fiber_size_claimed_for_arbitrary_order"])
        for row in base["members"]:
            self.assertEqual(row["area"], 9)
            self.assertTrue(row["strict_vector_validated"])
            self.assertTrue(row["strict_inverse_checked"])
            self.assertTrue(row["outdegree_formula_base_plus_k_minus_m_verified"])
            pair = row["pair_rows"]
            if pair is not None:
                pair = tuple(pair)
                self.assertEqual(tuple(row["support_rows"]), transport.pair_support(pair))
                self.assertEqual(tuple(row["heavy_rows"]), pair)
                expected_losses = {2: 1, 5: 1, 12: 1}
                for heavy in pair:
                    expected_losses[heavy] = 2
                    expected_losses[heavy + 1] = 1
                self.assertEqual(dict(row["losses"]), expected_losses)
            else:
                self.assertEqual(row["member_code"], "terminal_triple_08_09_10")
                self.assertEqual(row["support_rows"], [2, 5, 8, 9, 10, 11])
                self.assertEqual(row["heavy_rows"], [8, 9, 10])
        self.assertTrue(base["round203_sk15_word_set_reproduced_exactly"])
        self.assertTrue(base["round203_sk17_two_constructed_words_reproduced_exactly"])
        self.assertTrue(base["two_extra_sk17_words_are_new_actual_members_not_previous_sources"])
        certificate = base["singleton_satellite_symbolic_old_key_certificate"]
        self.assertEqual(len(certificate), 1)
        self.assertEqual(certificate[0]["initial_old_candidates_after_O_C_H14"], [])
        self.assertEqual((certificate[0]["odd_constant_O"],
                          certificate[0]["even_constant_C"],
                          certificate[0]["high_tail_above_14"]), (7, 2, []))

    def test_04_lifted_minimal_and_high_order_replay_boundaries(self) -> None:
        rows = self.result["lifted_block_replays"]
        minimal = self.result["minimal_order_source_area_replays"]
        high = self.result["high_order_selected_replays"]
        self.assertEqual((len(rows), len(minimal), len(high)), (54, 12, 12))
        self.assertEqual(transport.block_replay(
            13, (), check_strict_inverse=True, include_partition=False,
            exhaustive_outdegree=True, check_old_key_separation=True), rows[0])
        for row in rows + minimal + high:
            n, m = row["order"], len(row["padding_rows"])
            k = n - 13
            self.assertEqual((row["source_area"], row["shift_k"]), (9 + m, k))
            self.assertEqual((row["constructed_word_count"], row["constructed_key_count"]), (7, 3))
            self.assertEqual(row["total_constructed_outdegree"], 59 + 7 * (k - m))
            self.assertEqual(row["edges_into_constructed_three_sextuple_targets"], 4)
            self.assertEqual(row["edges_into_other_targets"], 59 + 7 * (k - m) - 4)
            self.assertTrue(row["only_four_previous_edges_enter_constructed_targets"])
            self.assertTrue(row["source_padding_recovered_from_each_key"])
            self.assertFalse(row["actual_global_fibers_enumerated_for_arbitrary_order"])
        self.assertTrue(all(row["strict_inverse_checked"] and
                            row["outdegree_exhaustively_replayed"] for row in rows + minimal))
        self.assertTrue(all(row["all_three_keys_disjoint_from_old_outputs_and_seeds"]
                            for row in rows))
        self.assertEqual([row["source_area"] for row in minimal], list(range(9, 21)))
        for row in minimal:
            self.assertEqual(row["order"], 2 * row["source_area"] - 5)
            self.assertTrue(row["minimal_order_for_source_area"])
        self.assertEqual([row["order"] for row in high], [50] * 6 + [1000] * 6)
        self.assertTrue(all(not row["strict_inverse_checked"] and
                            not row["outdegree_exhaustively_replayed"] and
                            not row["full_area_fiber_enumerated"] for row in high))

    def test_05_symbolic_components_padding_recovery_and_old_key_separation(self) -> None:
        rows = self.result["lifted_block_replays"]
        self.assertEqual(sum(row["old_output_and_seed_batch_count"] for row in rows), 5369)
        for row in rows:
            n = row["order"]
            padding = tuple(row["padding_rows"])
            for group in row["key_groups"]:
                zero, even = transport.expected_components(group["key_code"], n, padding)
                self.assertEqual(group["descent_positions"],
                                 transport.base.signature_from_components(n, zero, even))
                self.assertEqual(transport.incoming.source_padding_from_signature(
                    n, tuple(group["descent_positions"])), padding)
            self.assertEqual(len({tuple(group["descent_positions"])
                                  for group in row["key_groups"]}), 3)
            self.assertIsNotNone(row["old_output_and_seed_batch_count"])
            self.assertTrue(row["all_three_keys_disjoint_from_old_outputs_and_seeds"])
        theorem = self.result["arbitrary_order_theorem"]
        certificate = theorem["singleton_symbolic_certificate"]
        self.assertEqual(certificate,
                         self.result["order_thirteen_seven_word_block_system"]
                         ["singleton_satellite_symbolic_old_key_certificate"])
        self.assertFalse(theorem["general_actual_sk15_sk17_or_satellite_saturation_claimed"])
        self.assertFalse(theorem["other_target_keys_classified"])

    def test_06_twenty_nine_and_fifty_four_arbitrary_order_lower_bounds(self) -> None:
        for area in range(9, 31):
            for n in range(1, 70):
                expected_w = (math.comb(n - area - 4, area - 9)
                              if n >= 2 * area - 5 else 0)
                row = transport.improved_lower_bound(n, area)
                old_c = row["b"] + row["t"] + row["q"] + row["u"] + 3 * row["v"]
                old_d = row["b"] + 2 * row["t"] + 3 * row["q"] + 4 * row["u"] + 15 * row["v"]
                self.assertEqual(row["w"], expected_w)
                self.assertEqual(row["collision_key_lower_bound_unchanged_from_round203"],
                                 old_c + 29 * expected_w)
                self.assertEqual(row["round203_deficit_lower_bound"], old_d + 52 * expected_w)
                self.assertEqual(row["extra_sk17_actual_deficit_increment"], 2 * expected_w)
                self.assertEqual(row["improved_deficit_lower_bound"], old_d + 54 * expected_w)
                self.assertEqual(row["singleton_satellite_net_deficit_increment"], 0)
        rows = self.result["improved_lower_bound_replays"]
        self.assertEqual(len(rows), 52)
        base = rows[0]
        self.assertEqual((base["order"], base["area"], base["w"]), (13, 9, 1))
        self.assertEqual(base["collision_key_lower_bound_unchanged_from_round203"], 32)
        self.assertEqual((base["round203_deficit_lower_bound"],
                          base["improved_deficit_lower_bound"]), (62, 64))
        self.assertEqual((base["deficit_coefficient_before"],
                          base["deficit_coefficient_after"]), (52, 54))

    def test_07_complete_order_thirteen_census_and_exact_three_fibers(self) -> None:
        census = self.result["order_thirteen_exact_block_census"]
        self.assertEqual(census["all_shifted_ballot_paths_at_order"], 10400600)
        self.assertTrue(census["complete_path_enumeration_performed"])
        self.assertEqual((census["area_nine_path_count"], census["area_nine_different_key_count"],
                          census["area_nine_key_deficit"],
                          census["area_nine_maximum_actual_fiber_size"]),
                         (17025, 14669, 2356, 5))
        histogram = [(row["fiber_size"], row["key_count"])
                     for row in census["area_nine_fiber_size_histogram"]]
        self.assertEqual(histogram, [(1, 12621), (2, 1784), (3, 226), (4, 32), (5, 6)])
        fibers = {row["key_code"]: row for row in census["three_key_actual_fibers"]}
        self.assertEqual({code: row["actual_global_fiber_size"] for code, row in fibers.items()},
                         {"sk15": 2, "sk17": 4, "satellite_singleton": 1})
        for code, row in fibers.items():
            self.assertEqual(row["actual_words"], row["constructed_words"])
            self.assertTrue(row["constructed_word_set_saturated_at_order_thirteen"])
            self.assertTrue(row["exact_for_order_thirteen_only"])
        self.assertEqual((census["actual_union_word_count"],
                          census["constructed_union_word_count"]), (7, 7))
        self.assertTrue(census["seven_constructed_words_exactly_equal_three_actual_fiber_union"])
        self.assertFalse(census["arbitrary_order_actual_saturation_claimed"])
        self.assertFalse(census["area_nine_arbitrary_order_complete_classification_claimed"])

    def test_08_uniform_outdegrees_and_only_four_constructed_target_edges(self) -> None:
        base = self.result["order_thirteen_seven_word_block_system"]
        self.assertEqual((base["base_total_outdegree"],
                          base["base_edges_into_constructed_targets"],
                          base["base_edges_into_other_targets"]), (59, 4, 55))
        for row in base["members"]:
            expected = 8 if row["key_code"] == "sk17" else 9
            self.assertEqual(row["legal_single_row_outdegree"], expected)
            self.assertEqual(len(row["legal_rows"]), expected)
            previous = row["round203_status"] == "previous_constructed"
            self.assertEqual(row["previous_incoming_edge_count"], int(previous))
            self.assertEqual(len(row["constructed_sextuple_target_hit_rows"]), int(previous))
            if not previous:
                self.assertEqual(row["constructed_sextuple_target_hit_rows"], [])
        for replay in self.result["lifted_block_replays"] + \
                self.result["minimal_order_source_area_replays"]:
            k, m = replay["shift_k"], len(replay["padding_rows"])
            for row in replay["members"]:
                expected = row["base_outdegree"] + k - m
                self.assertEqual(row["legal_single_row_outdegree"], expected)
                previous = row["round203_status"] == "previous_constructed"
                self.assertEqual(len(row["constructed_sextuple_target_hit_rows"]), int(previous))

    def test_09_write_new_refuses_overwrite_and_independent_is_read_only(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            transport.write_new(self.result, path)
            self.assertEqual(path.read_bytes(), self.raw)
            with self.assertRaises(transport.VerificationError):
                transport.write_new(self.result, path)
            path.write_bytes(b"{}")
            with self.assertRaises(transport.VerificationError):
                transport.verify_witness(path)
        source = INDEPENDENT.read_text(encoding="utf-8")
        tree = ast.parse(source)
        imported = set()
        for node in ast.walk(tree):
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

    def test_10_two_volume_registry_and_new_claims(self) -> None:
        done = run_python("测试/检查登记02.py")
        self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
        report = json.loads(done.stdout)
        self.assertEqual((report["base_claims_checked"], report["segment_claims_checked"],
                          report["combined_claims"], report["through_round"]),
                         (300, 60, 360, 205))
        raw = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(raw["snapshot"]["through_round"], 205)
        claims = {claim["id"]: claim for claim in raw["claims"]}
        self.assertEqual([claim["id"] for claim in raw["claims"][52:56]],
                         ["T339", "T340", "T341", "T342"])
        for identifier in ("T339", "T340", "T341", "T342"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertFalse(claims[identifier]["conditional_target"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_SHA256)

    def test_11_navigation_theorem_log_and_reproduction(self) -> None:
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "成果02.md").read_text(encoding="utf-8")
        roadmap = (ROOT / "文档/路线图02.md").read_text(encoding="utf-8")
        theorem_index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "文档/复现02.md").read_text(encoding="utf-8")
        theorem = (ROOT / "文档/定理/sk17块对纤维输运.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程/第204轮-2026-12-08.md").read_text(encoding="utf-8")
        self.assertIn("当前正式成果到第205轮", readme)
        self.assertIn("sk17-block-pair-fiber.json", readme)
        self.assertIn(EXPECTED_SHA256, readme)
        self.assertIn("T339—T342", outcomes)
        self.assertIn("两卷合计360条", outcomes)
        self.assertIn("当前全局路线裁决（第205轮）", roadmap)
        self.assertIn("不自动开始第205轮", roadmap)
        self.assertIn("| 210 |", theorem_index)
        self.assertIn("第204轮-2026-12-08.md", theorem_index)
        self.assertIn("第204轮聚焦验收记录", reproduction)
        self.assertIn(EXPECTED_SHA256, reproduction)
        self.assertIn("定理210.6", theorem)
        self.assertIn("29v_{a+1}", theorem)
        self.assertIn("54v_{a+1}", theorem)
        self.assertIn("不自动开始第205轮", theorem)
        self.assertIn("开始第204轮", log)
        self.assertIn(EXPECTED_SHA256, log)

    def test_12_summary_boundaries_and_old_fixed_hashes(self) -> None:
        summary = self.result["summary"]
        self.assertEqual(summary["lifted_replay_count"], 54)
        self.assertEqual(summary["minimal_order_replay_count"], 12)
        self.assertEqual(summary["high_order_replay_count"], 12)
        self.assertEqual(summary["strict_inverse_and_outdegree_replay_count"], 66)
        self.assertEqual(summary["old_key_separation_replay_count"], 54)
        self.assertEqual(summary["old_output_and_seed_batches_checked"], 5369)
        self.assertEqual(summary["lower_bound_replay_count"], 52)
        self.assertEqual(summary["collision_key_coefficient_unchanged"], 29)
        self.assertEqual((summary["deficit_coefficient_before"],
                          summary["deficit_coefficient_after"]), (52, 54))
        self.assertEqual(summary["complete_census_path_count"], 10400600)
        self.assertTrue(summary["seven_words_exactly_saturate_three_keys_at_order_thirteen"])
        for field in ("general_actual_source_saturation_claimed",
                      "general_actual_target_saturation_claimed", "other_target_keys_classified",
                      "area_nine_arbitrary_order_classification_claimed",
                      "area_ten_arbitrary_order_classification_claimed",
                      "saved_target_coefficients_used", "solver_used",
                      "natural_area_partner_constructed", "natural_area_partner_excluded",
                      "actual_individual_second_exponent_identified",
                      "arbitrary_order_saved_target_proved",
                      "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(summary[field], field)
        expected = {
            "见证/运输/sextuple-incoming-graph-transport.json": ROUND203_SHA256,
            "见证/运输/residual-sextuple-core-confluence.json": ROUND202_SHA256,
            "见证/运输/multikey-even-gate-confluence.json": ROUND201_SHA256,
            "见证/运输/mixed-cardinality-core-confluence.json": ROUND200_SHA256,
            "见证/运输/noninert-core-confluence.json": ROUND199_SHA256,
            "见证/运输/nonbinary-inert-fiber-propagation.json": ROUND198_SHA256,
            "见证/运输/inert-corner-collision-propagation.json": ROUND197_SHA256,
            "主张登记.yaml": "7749a207ea2932e451196b3f84129224e599d7379cb0f77efa16a290489f641b",
            "成果.md": "4c0fa68f7cb61d203c89eb2431b55d6e035c6f22351033cd1d655919a02dd503",
        }
        for path, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / path).read_bytes()).hexdigest(), digest, path)


if __name__ == "__main__":
    unittest.main(verbosity=2)
