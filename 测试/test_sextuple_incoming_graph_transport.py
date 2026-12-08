#!/usr/bin/env python3
"""Round 203 focused acceptance for sextuple incoming source-key transport."""
from __future__ import annotations

import ast
import collections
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

from typeb.transport import sextuple_incoming_graph_transport as transport

WITNESS = ROOT / "见证/运输/sextuple-incoming-graph-transport.json"
INDEPENDENT = ROOT / "测试/只读六元入图源键输运验证.py"
EXPECTED_SIZE = 1519933
EXPECTED_SHA256 = "1d086975edd2a1aad7d5475fbeb540359641c779988bb405fcec2f271367c90c"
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


class Round203SextupleIncomingGraphTransportTests(unittest.TestCase):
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
        self.assertEqual((metadata["round"], metadata["section"]), (203, 209))
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["old_formal_witnesses_modified"])
        self.assertFalse(metadata["github_uploaded"])
        self.assertTrue(metadata["packaging_deferred_until_after_round_205"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读六元入图源键输运验证.py", optimized=optimized)
                self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
                self.assertEqual(done.stdout, self.raw)
                self.assertEqual(done.stderr, b"")
                self.assertEqual(hashlib.sha256(done.stdout).hexdigest(), EXPECTED_SHA256)

    def test_03_base_ninety_two_edges_forty_keys_and_target_indegrees(self) -> None:
        graph = self.result["order_thirteen_base_incoming_graph"]
        self.assertEqual(graph, transport.base_incoming_graph())
        self.assertEqual((graph["incoming_edge_count"], graph["distinct_source_word_count"],
                          graph["distinct_source_key_count"]), (92, 92, 40))
        self.assertEqual((graph["ordinary_edge_count"], graph["double_edge_count"],
                          graph["triple_edge_count"]), (50, 39, 3))
        self.assertEqual((graph["cross_family_source_word_count"],
                          graph["cross_family_source_key_count"]), (0, 0))
        self.assertEqual(len(graph["edges"]), 92)
        self.assertEqual(len({edge["source_word"] for edge in graph["edges"]}), 92)
        self.assertEqual(len(graph["targets"]), 18)
        self.assertEqual(len(graph["source_keys"]), 40)
        operation_counts = collections.Counter(edge["operation"] for edge in graph["edges"])
        self.assertEqual(operation_counts, {
            "ordinary_support_0_to_1": 50, "double_loss_1_to_2": 39,
            "triple_loss_2_to_3": 3,
        })
        expected = {
            "two_heavy": (36, 18, 24, 12, 0),
            "three_heavy": (24, 7, 6, 18, 0),
            "terminal_compression": (32, 15, 20, 9, 3),
        }
        self.assertEqual([row["family"] for row in graph["family_summaries"]],
                         list(transport.FAMILIES))
        for row in graph["family_summaries"]:
            self.assertEqual((row["incoming_edge_count"], row["source_key_count"],
                              row["ordinary_edge_count"], row["double_edge_count"],
                              row["triple_edge_count"]), expected[row["family"]])
        base_indegrees = collections.defaultdict(list)
        for target in graph["targets"]:
            self.assertEqual(target["base_total_indegree"],
                             target["base_ordinary_indegree"] + target["base_double_indegree"] +
                             target["base_triple_indegree"])
            base_indegrees[target["family"]].append(target["base_total_indegree"])
        self.assertEqual(base_indegrees["two_heavy"], [6] * 6)
        self.assertEqual(base_indegrees["three_heavy"], [4] * 6)
        self.assertEqual(base_indegrees["terminal_compression"], [6, 6, 5, 4, 5, 6])
        self.assertEqual((graph["new_source_key_count"],
                          graph["previous_output_or_seed_key_count"]), (34, 6))
        self.assertEqual((graph["all_source_collision_key_count"],
                          graph["all_source_constructed_deficit"]), (29, 52))
        self.assertEqual((graph["new_source_collision_key_count"],
                          graph["new_source_constructed_word_count"],
                          graph["new_source_constructed_deficit"]), (23, 74, 40))
        self.assertEqual(graph["nonordinary_source_key_count"], 15)
        self.assertEqual(graph["nonordinary_source_constructed_word_count_including_shared_ordinary_edges"], 46)

    def test_04_lifted_minimal_and_high_order_replay_boundaries(self) -> None:
        rows = self.result["lifted_incoming_replays"]
        minimal = self.result["minimal_order_target_area_replays"]
        high = self.result["high_order_selected_replays"]
        self.assertEqual((len(rows), len(minimal), len(high)), (54, 11, 11))
        self.assertEqual(transport.incoming_replay(13, ()), rows[0])
        for row in rows + minimal + high:
            m = len(row["padding_rows"])
            self.assertEqual((row["source_area"], row["target_area"]), (9 + m, 10 + m))
            self.assertEqual((row["incoming_edge_count"], row["distinct_source_word_count"]),
                             (92 + 18 * m, 92 + 18 * m))
            self.assertEqual((row["distinct_source_key_count"], row["core_source_key_count"],
                              row["padding_deletion_source_key_count"]), (40 + 3 * m, 40, 3 * m))
            self.assertEqual((row["ordinary_edge_count"], row["double_edge_count"],
                              row["triple_edge_count"]), (50 + 18 * m, 39, 3))
            self.assertEqual((row["cross_family_source_key_count"],
                              row["cross_family_source_word_count"]), (0, 0))
            self.assertTrue(row["padding_deletion_keys_and_words_are_previous_output_keys"])
            self.assertFalse(row["actual_global_fibers_enumerated"])
            for target in row["target_indegrees"]:
                base = next(item for item in self.result["order_thirteen_base_incoming_graph"]
                            ["targets"] if item["target_id"] == target["target_id"])
                self.assertEqual(target["total_indegree"], base["base_total_indegree"] + m)
                self.assertEqual(target["ordinary_indegree"], base["base_ordinary_indegree"] + m)
                self.assertEqual(target["double_indegree"], base["base_double_indegree"])
                self.assertEqual(target["triple_indegree"], base["base_triple_indegree"])
                self.assertTrue(target["base_indegree_plus_padding_verified"])
        self.assertTrue(all(row["strict_inverse_and_exhaustiveness_checked"]
                            for row in rows + minimal))
        self.assertEqual([row["target_area"] for row in minimal], list(range(10, 21)))
        for row in minimal:
            self.assertEqual(row["order"], 2 * row["target_area"] - 7)
            self.assertTrue(row["minimal_order_for_target_area"])
        self.assertEqual([row["order"] for row in high], [50] * 5 + [1000] * 6)
        self.assertTrue(all(not row["strict_inverse_and_exhaustiveness_checked"] and
                            not row["strict_partition_inverse_replayed"] for row in high))

    def test_05_symbolic_old_key_separation_and_zero_padding_increment(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        certificates = theorem["all_40_symbolic_separation_certificates"]
        novel = theorem["novel_34_symbolic_separation_certificates"]
        self.assertEqual((len(certificates), len(novel)), (40, 34))
        old_outputs = {row["family_code"] for row in theorem["old_family_symbolic_invariants"]
                       if not row["family_code"].endswith("_seed")}
        output_candidates = set()
        for row in certificates:
            self.assertTrue(set(row["separated_from_old_family_codes"]) <= old_outputs)
            output_candidates.update(row["initial_old_candidates_after_O_C_H14"])
            self.assertTrue(all(code in old_outputs
                                for code in row["initial_old_candidates_after_O_C_H14"]))
        self.assertEqual({row["source_key_code"] for row in certificates
                          if row["initial_old_candidates_after_O_C_H14"]},
                         {"sk00", "sk01", "sk02", "sk07", "sk23", "sk25", "sk26", "sk38"})
        self.assertEqual({row["source_key_code"] for row in novel
                          if row["initial_old_candidates_after_O_C_H14"]},
                         {"sk07", "sk08", "sk18", "sk25", "sk26", "sk38"})
        rows = self.result["old_key_symbolic_and_replay_separation"]
        self.assertEqual(len(rows), 54)
        self.assertEqual(sum(row["old_output_batch_count"] for row in rows), 3797)
        self.assertEqual(sum(row["old_output_and_seed_batch_count"] for row in rows), 5369)
        for row in rows:
            self.assertEqual((row["source_key_count"], row["novel_source_key_count"]), (40, 34))
            self.assertTrue(row["all_40_disjoint_from_old_outputs"])
            self.assertTrue(row["all_34_novel_keys_disjoint_from_all_old_outputs_and_seeds"])
            self.assertTrue(row["source_padding_recovered_from_low_even_descents"])
            self.assertTrue(row["old_symbolic_invariants_replayed"])
            self.assertEqual(row["old_output_batch_count"], row["old_output_distinct_key_count"])

    def test_06_twenty_nine_and_fifty_two_arbitrary_order_lower_bounds(self) -> None:
        for area in range(9, 31):
            for n in range(1, 70):
                expected_w = (math.comb(n - area - 4, area - 9)
                              if n >= 2 * area - 5 else 0)
                self.assertEqual(transport.source_bound(n, area), expected_w, (n, area))
                row = transport.improved_lower_bound(n, area)
                old_c = row["b"] + row["t"] + row["q"] + row["u"] + 3 * row["v"]
                old_d = row["b"] + 2 * row["t"] + 3 * row["q"] + 4 * row["u"] + 15 * row["v"]
                self.assertEqual(row["w"], expected_w)
                self.assertEqual(row["new_core_source_collision_key_increment"], 29 * expected_w)
                self.assertEqual(row["new_core_source_deficit_increment"], 52 * expected_w)
                self.assertEqual(row["improved_collision_key_lower_bound"], old_c + 29 * expected_w)
                self.assertEqual(row["improved_cardinality_weighted_deficit_lower_bound"],
                                 old_d + 52 * expected_w)
                self.assertEqual(row["padding_deletion_increment"], 0)
        rows = self.result["improved_lower_bound_replays"]
        self.assertEqual(len(rows), 51)
        base = rows[0]
        self.assertEqual((base["order"], base["area"], base["w"]), (13, 9, 1))
        self.assertEqual((base["old_collision_key_lower_bound"],
                          base["improved_collision_key_lower_bound"]), (3, 32))
        self.assertEqual((base["old_cardinality_weighted_deficit_lower_bound"],
                          base["improved_cardinality_weighted_deficit_lower_bound"]), (10, 62))
        self.assertEqual((base["core_source_constructed_key_count"],
                          base["core_source_constructed_singleton_key_count"],
                          base["core_source_constructed_path_count"]), (40, 11, 92))

    def test_07_complete_area_nine_census_and_source_fiber_saturation(self) -> None:
        census = self.result["order_thirteen_exact_source_census"]
        self.assertEqual(census["all_shifted_ballot_paths_at_order"], 10400600)
        self.assertTrue(census["complete_path_enumeration_performed"])
        self.assertEqual(census["areas_fully_counted"], [9, 10])
        self.assertEqual((census["area_nine_path_count"], census["area_nine_different_key_count"],
                          census["area_nine_key_deficit"],
                          census["area_nine_maximum_actual_fiber_size"]),
                         (17025, 14669, 2356, 5))
        histogram = [(row["fiber_size"], row["key_count"])
                     for row in census["area_nine_fiber_size_histogram"]]
        self.assertEqual(histogram, [(1, 12621), (2, 1784), (3, 226), (4, 32), (5, 6)])
        self.assertEqual((census["area_ten_path_count"], census["area_ten_different_key_count"],
                          census["area_ten_maximum_actual_fiber_size"]), (24147, 19892, 6))
        histogram10 = [(row["fiber_size"], row["key_count"])
                       for row in census["area_ten_fiber_size_histogram"]]
        self.assertEqual(histogram10, [(1, 16390), (2, 2906), (3, 474),
                                       (4, 90), (5, 29), (6, 3)])
        self.assertEqual((census["actual_source_word_count"],
                          census["selected_constructed_source_word_count"],
                          census["extra_actual_source_word_count"]), (94, 92, 2))
        self.assertEqual((census["saturated_source_key_count"],
                          census["anti_saturated_source_key_count"]), (39, 1))
        self.assertTrue(census["all_15_nonordinary_source_keys_saturated_here"])
        fibers = census["source_fibers"]
        self.assertEqual(len(fibers), 40)
        saturated = [row for row in fibers if row["constructed_family_saturated_here"]]
        self.assertEqual(len(saturated), 39)
        for row in saturated:
            self.assertEqual(row["actual_words"], row["constructed_words"])
            self.assertEqual(row["extra_actual_words"], [])
            self.assertEqual(row["missing_constructed_words"], [])
        anti = census["anti_saturated_source_key"]
        self.assertEqual(anti["source_key_code"], "sk17")
        self.assertEqual(anti["family"], "terminal_compression")
        self.assertEqual(anti["descent_positions"], [1, 3, 6, 9, 12, 15, 19, 23])
        self.assertEqual((anti["constructed_word_count"], anti["actual_global_fiber_size"]), (2, 4))
        self.assertEqual(anti["operations"], ["ordinary_support_0_to_1"])
        self.assertFalse(anti["contains_nonordinary_edge"])
        self.assertEqual(len(anti["extra_actual_words"]), 2)
        self.assertFalse(census["general_source_fiber_saturation_claimed"])
        self.assertFalse(census["area_nine_complete_classification_claimed_for_arbitrary_order"])

    def test_08_complete_forward_shadow_and_extra_sixteen_edges(self) -> None:
        census = self.result["order_thirteen_exact_source_census"]
        self.assertEqual((census["all_forward_edge_count"],
                          census["forward_into_three_target_count"],
                          census["forward_into_other_key_count"]), (837, 92, 745))
        self.assertEqual((census["other_target_key_count"],
                          census["other_target_word_count"]), (421, 742))
        self.assertEqual(len(census["forward_edges"]), 837)
        self.assertTrue(census["reverse_edges_equal_source_side_forward_edges_into_three_targets"])
        self.assertEqual(census["reverse_target_edge_count"], 92)
        self.assertEqual((census["extra_actual_source_forward_edge_count"],
                          census["extra_actual_source_edges_into_three_target_count"]), (16, 0))
        extra = [edge for edge in census["forward_edges"] if edge["source_word"] in set(
            census["anti_saturated_source_key"]["extra_actual_words"])]
        self.assertEqual(len(extra), 16)
        self.assertTrue(all(edge["target_family"] is None for edge in extra))
        self.assertEqual(census["source_outdegree_histogram"],
                         {"7": 2, "8": 20, "9": 57, "10": 15})
        self.assertEqual(census["blocked_row_reason_histogram"],
                         {"empty_staircase_part": 65, "strict_decrease": 320})
        self.assertEqual(sum(census["blocked_row_reason_histogram"].values()),
                         94 * 13 - 837)
        self.assertTrue(census["fiber_uniform_outdegree_is_finite_observation_only"])
        self.assertFalse(census["general_source_outdegree_formula_claimed"])
        family_by_key = {row["source_key_code"]: row["family"]
                         for row in census["source_fibers"]}
        family_counts = collections.Counter()
        family_forward = collections.Counter()
        family_targets = collections.Counter()
        for row in census["source_path_records"]:
            family = family_by_key[row["source_key_code"]]
            family_counts[family] += 1
            family_forward[family] += row["legal_single_row_outdegree"]
        for edge in census["forward_edges"]:
            if edge["target_family"] is not None:
                family_targets[family_by_key[edge["source_key_code"]]] += 1
        self.assertEqual(family_counts, {"two_heavy": 36, "three_heavy": 24,
                                         "terminal_compression": 34})
        self.assertEqual(family_forward, {"two_heavy": 336, "three_heavy": 210,
                                          "terminal_compression": 291})
        self.assertEqual(family_targets, {"two_heavy": 36, "three_heavy": 24,
                                          "terminal_compression": 32})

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
        self.assertEqual([claim["id"] for claim in raw["claims"][47:52]],
                         ["T334", "T335", "T336", "T337", "T338"])
        for identifier in ("T334", "T335", "T336", "T337", "T338"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertFalse(claims[identifier]["conditional_target"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_SHA256)

    def test_11_navigation_theorem_log_and_reproduction(self) -> None:
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "成果02.md").read_text(encoding="utf-8")
        roadmap = (ROOT / "文档/路线图02.md").read_text(encoding="utf-8")
        theorem_index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "文档/复现02.md").read_text(encoding="utf-8")
        theorem = (ROOT / "文档/定理/六元入图源键输运.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程/第203轮-2026-12-08.md").read_text(encoding="utf-8")
        self.assertIn("当前正式成果到第205轮", readme)
        self.assertIn("sextuple-incoming-graph-transport.json", readme)
        self.assertIn(EXPECTED_SHA256, readme)
        self.assertIn("T334—T338", outcomes)
        self.assertIn("两卷合计360条", outcomes)
        self.assertIn("当前全局路线裁决（第205轮）", roadmap)
        self.assertIn("不自动开始第205轮", roadmap)
        self.assertIn("| 209 |", theorem_index)
        self.assertIn("第203轮-2026-12-08.md", theorem_index)
        self.assertIn("第203轮聚焦验收记录", reproduction)
        self.assertIn(EXPECTED_SHA256, reproduction)
        self.assertIn("定理209.6", theorem)
        self.assertIn("29v_{a+1}", theorem)
        self.assertIn("52v_{a+1}", theorem)
        self.assertIn("不自动开始第204轮", theorem)
        self.assertIn("开始第203轮", log)
        self.assertIn(EXPECTED_SHA256, log)

    def test_12_summary_boundaries_and_old_fixed_hashes(self) -> None:
        summary = self.result["summary"]
        self.assertEqual(summary["saved_incoming_cells_including_separate_sections"], 76)
        self.assertEqual(summary["strict_inverse_exhaustive_replay_count"], 65)
        self.assertEqual(summary["old_key_separation_replay_count"], 54)
        self.assertEqual(summary["lower_bound_replay_count"], 51)
        self.assertEqual(summary["arbitrary_order_core_source_collision_increment_coefficient"], 29)
        self.assertEqual(summary["arbitrary_order_core_source_deficit_increment_coefficient"], 52)
        self.assertEqual(summary["padding_deletion_global_lower_bound_increment"], 0)
        self.assertEqual(summary["actual_source_word_count"], 94)
        self.assertEqual(summary["all_forward_edge_count"], 837)
        self.assertEqual(summary["forward_into_other_key_count"], 745)
        self.assertEqual((summary["saturated_source_key_count"],
                          summary["anti_saturated_source_key_count"]), (39, 1))
        for field in ("general_source_fiber_saturation_claimed",
                      "general_target_fiber_saturation_claimed",
                      "general_source_outdegree_formula_claimed",
                      "area_nine_arbitrary_order_classification_claimed",
                      "area_ten_arbitrary_order_classification_claimed",
                      "saved_target_coefficients_used", "solver_used",
                      "natural_area_partner_constructed", "natural_area_partner_excluded",
                      "actual_individual_second_exponent_identified",
                      "arbitrary_order_saved_target_proved",
                      "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(summary[field], field)
        expected = {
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
