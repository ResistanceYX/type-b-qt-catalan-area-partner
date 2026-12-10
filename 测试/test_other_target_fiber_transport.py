#!/usr/bin/env python3
"""Round 205 focused acceptance for other-target fibers and the 17/39 bounds."""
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

from typeb.transport import other_target_fiber_transport as transport

WITNESS = ROOT / "见证/运输/other-target-fiber-transport.json"
INDEPENDENT = ROOT / "测试/只读其他目标纤维输运验证.py"
EXPECTED_SIZE = 4970079
EXPECTED_SHA256 = "8f922c829e2214b554d8caf3a815878a1d30a03607a54fec70a8d7633444f750"
ROUND204_SHA256 = "eec0c4cc48f8544979220724c1592c15339ba9431b7e3a3982394b70d05b6b96"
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
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(arguments)
    return subprocess.run(command, cwd=ROOT, env=environment, capture_output=True, check=False)


class Round205OtherTargetFiberTests(unittest.TestCase):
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
        self.assertEqual((metadata["round"], metadata["section"]), (205, 211))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created"):
            self.assertFalse(metadata[field], field)
        self.assertTrue(metadata["packaging_requires_independent_note_after_round_205"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读其他目标纤维输运验证.py", optimized=optimized)
                self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
                self.assertEqual(done.stdout, self.raw)
                self.assertEqual(done.stderr, b"")
                self.assertEqual(hashlib.sha256(done.stdout).hexdigest(), EXPECTED_SHA256)

    def test_03_all_55_edges_54_words_33_keys_and_duplicate_edge_ledger(self) -> None:
        base = self.result["order_thirteen_other_target_edge_system"]
        self.assertEqual(base, transport.base_other_target_system())
        self.assertEqual((base["source_word_count"], base["total_source_outdegree"],
                          base["edges_into_eighteen_constructed_sextuple_targets"]), (7, 59, 4))
        self.assertEqual((base["other_target_edge_count"],
                          base["previous_constructed_source_other_edge_count"],
                          base["three_new_source_other_edge_count"]), (55, 30, 25))
        self.assertEqual((base["distinct_constructed_target_word_count"],
                          base["target_key_count"]), (54, 33))
        self.assertEqual(len(base["other_target_edges"]), 55)
        self.assertEqual(len({row["edge_code"] for row in base["other_target_edges"]}), 55)
        histogram = [(row["incoming_edge_count"], row["key_count"])
                     for row in base["incoming_edges_per_key_histogram"]]
        self.assertEqual(histogram, [(1, 19), (2, 8), (3, 4), (4, 2)])
        self.assertEqual([tuple(row["descent_positions"]) for row in base["target_keys"]],
                         list(transport.EXPECTED_TARGET_KEY_SIGNATURES))
        duplicates = base["duplicate_constructed_target_word_rows"]
        self.assertEqual(len(duplicates), 1)
        self.assertEqual((duplicates[0]["target_key_code"],
                          duplicates[0]["target_word"],
                          duplicates[0]["incoming_edge_count"]),
                         ("ot14", transport.EXPECTED_DUPLICATE_TARGET_WORD, 2))
        self.assertEqual(duplicates[0]["edge_codes"],
                         ["pair_08_10:row09", "terminal_triple_08_09_10:row12"])
        ot14 = base["target_keys"][13]
        self.assertEqual((ot14["incoming_edge_count"],
                          ot14["constructed_target_word_count"]), (2, 1))
        self.assertTrue(base["edge_count_is_not_actual_fiber_size"])
        self.assertFalse(base["actual_fibers_enumerated_here"])

    def test_04_complete_order_thirteen_census_and_57_actual_words(self) -> None:
        census = self.result["order_thirteen_exact_other_target_census"]
        self.assertEqual(census, transport.exact_order_thirteen_other_target_census())
        self.assertTrue(census["complete_path_enumeration_performed"])
        self.assertEqual(census["all_shifted_ballot_paths_at_order"], 10400600)
        self.assertEqual((census["area_ten_path_count"],
                          census["area_ten_different_key_count"],
                          census["area_ten_key_deficit"],
                          census["area_ten_maximum_actual_fiber_size"]),
                         (24147, 19892, 4255, 6))
        histogram = [(row["fiber_size"], row["key_count"])
                     for row in census["area_ten_fiber_size_histogram"]]
        self.assertEqual(histogram, [(1, 16390), (2, 2906), (3, 474),
                                    (4, 90), (5, 29), (6, 3)])
        target_histogram = [(row["fiber_size"], row["key_count"])
                            for row in census["target_actual_fiber_size_histogram"]]
        self.assertEqual(target_histogram, [(1, 19), (2, 6), (3, 6), (4, 2)])
        self.assertEqual((census["target_actual_word_count"],
                          census["target_actual_collision_key_count"],
                          census["target_actual_key_deficit"]), (57, 14, 24))
        self.assertEqual((census["constructed_target_word_count"],
                          census["constructed_words_outside_actual_fibers"],
                          census["unhit_actual_word_count"]), (54, 0, 3))
        self.assertEqual(tuple(census["unhit_actual_words"]),
                         transport.EXPECTED_UNHIT_ACTUAL_WORDS)
        fibers = census["target_key_fibers"]
        self.assertEqual(len(fibers), 33)
        self.assertEqual(sum(row["actual_global_fiber_size"] for row in fibers), 57)
        self.assertEqual(sum(row["actual_key_deficit"] for row in fibers), 24)
        for row in fibers:
            self.assertLessEqual(set(row["constructed_target_words"]), set(row["actual_words"]))
            self.assertEqual(set(row["unhit_actual_words"]),
                             set(row["actual_words"]) - set(row["constructed_target_words"]))
            self.assertTrue(row["exact_for_order_thirteen_only"])
        self.assertEqual((fibers[13]["incoming_edge_count"],
                          fibers[13]["actual_global_fiber_size"]), (2, 1))
        self.assertFalse(census["arbitrary_order_actual_saturation_claimed"])
        self.assertFalse(census["area_ten_arbitrary_order_complete_classification_claimed"])

    def test_05_two_symbolic_separation_certificate_families(self) -> None:
        old = self.result["arbitrary_order_theorem"]["old_target_key_symbolic_certificates"]
        cross = self.result["arbitrary_order_theorem"]["cross_source_symbolic_certificates"]
        self.assertEqual(list(old), list(transport.old_target_key_certificates()))
        self.assertEqual(list(cross), list(transport.cross_source_key_certificates()))
        self.assertEqual(len(old), 33)
        initial = [row for row in old if row["initial_old_candidates_after_O_C_H14"]]
        self.assertEqual(len(initial), 1)
        self.assertEqual(initial[0]["target_key_code"], "ot13")
        self.assertEqual(initial[0]["initial_old_candidates_after_O_C_H14"],
                         ["quadruple_output"])
        elimination = initial[0]["candidate_eliminations"][0]
        self.assertEqual(elimination["reason"],
                         "mandatory_old_even_offset_8_absent_from_target_H2")
        self.assertEqual(elimination["old_mandatory_core_offsets_above_2"], [8, 18])
        self.assertEqual(elimination["old_maximum_variable_padding_offset"], 4)
        self.assertEqual(elimination["target_H2"], [6, 12, 18])
        self.assertTrue(all(row["all_initial_candidates_eliminated"] for row in old))
        self.assertEqual(len(transport.other_source_keys_41()), 41)
        actual = {row["target_key_code"]:
                  row["initial_source_candidates_after_padding_adjustment"]
                  for row in cross if row["initial_source_candidates_after_padding_adjustment"]}
        self.assertEqual(actual, {"ot31": ["sk15", "satellite_singleton"],
                                  "ot32": ["sk15", "satellite_singleton"],
                                  "ot33": ["sk14", "sk17"]})
        for row in cross:
            self.assertTrue(row["all_initial_candidates_eliminated"])
            for elimination in row["candidate_eliminations"]:
                self.assertTrue(elimination["target_base_contains_even_2"])
                self.assertFalse(elimination["source_base_contains_even_2"])

    def test_06_lifted_minimal_high_order_replays_and_scope(self) -> None:
        rows = self.result["lifted_other_target_replays"]
        minimal = self.result["minimal_order_target_area_replays"]
        high = self.result["high_order_selected_target_replays"]
        self.assertEqual((len(rows), len(minimal), len(high)), (54, 12, 12))
        for row in rows + minimal + high:
            self.assertEqual((row["target_key_count"],
                              row["distinct_constructed_target_word_count"],
                              row["actual_representative_word_count"],
                              row["actual_collision_key_lower_bound"],
                              row["actual_key_deficit_lower_bound"],
                              row["unhit_actual_representative_word_count"]),
                             (33, 54, 57, 14, 24, 3))
            self.assertEqual(row["target_area"], 10 + len(row["padding_rows"]))
            self.assertTrue(row["source_padding_recovered_from_every_target_key"])
            self.assertFalse(row["additional_low_row_outgoing_edges_classified"])
            self.assertFalse(row["actual_global_fibers_enumerated_for_arbitrary_order"])
            self.assertTrue(row["actual_representatives_give_lower_bounds_only"])
        self.assertTrue(all(row["strict_inverse_checked"] and
                            row["exhaustive_core_edge_replay"] and
                            row["other_core_edge_count_replayed"] == 55
                            for row in rows + minimal))
        self.assertTrue(all(row["all_33_keys_disjoint_from_old_outputs_and_seeds"] and
                            row["all_33_keys_disjoint_from_41_shifted_source_keys"]
                            for row in rows))
        self.assertEqual(sum(row["old_output_and_seed_batch_count"] for row in rows), 3319)
        self.assertEqual(sum(row["cross_source_padding_cell_count"] for row in rows), 172)
        self.assertEqual(sum(row["cross_source_lifted_signature_count"] for row in rows), 7052)
        self.assertTrue(all(not row["words_included"] for row in rows))
        self.assertTrue(all(row["words_included"] for row in minimal))
        self.assertEqual([row["target_area"] for row in minimal], list(range(10, 22)))
        for row in minimal:
            self.assertEqual(row["order"], 2 * row["target_area"] - 7)
            self.assertTrue(row["minimal_order_for_target_area"])
        self.assertEqual([row["order"] for row in high], [50] * 6 + [1000] * 6)
        self.assertTrue(all(not row["strict_inverse_checked"] and
                            not row["exhaustive_core_edge_replay"] and
                            row["other_core_edge_count_replayed"] == 0 and
                            not row["full_area_fiber_enumerated"] and
                            row["core_edges_symbolically_lifted_not_rerun"]
                            for row in high))

    def test_07_seventeen_thirty_nine_coefficients_and_corrected_cell_totals(self) -> None:
        for area in range(9, 31):
            for n in range(1, 70):
                row = transport.improved_lower_bound(n, area)
                expected_v = (math.comb(n - area - 3, area - 10)
                              if area >= 10 and n >= 2 * area - 7 else 0)
                expected_w = (math.comb(n - area - 4, area - 9)
                              if n >= 2 * area - 5 else 0)
                self.assertEqual((row["v"], row["w"]), (expected_v, expected_w))
                old_c = (row["b"] + row["t"] + row["q"] + row["u"] +
                         3 * expected_v + 29 * expected_w)
                old_d = (row["b"] + 2 * row["t"] + 3 * row["q"] + 4 * row["u"] +
                         15 * expected_v + 54 * expected_w)
                self.assertEqual(row["round204_collision_key_lower_bound"], old_c)
                self.assertEqual(row["round204_deficit_lower_bound"], old_d)
                self.assertEqual(row["other_target_new_collision_key_increment"], 14 * expected_v)
                self.assertEqual(row["other_target_new_deficit_increment"], 24 * expected_v)
                self.assertEqual(row["improved_collision_key_lower_bound"], old_c + 14 * expected_v)
                self.assertEqual(row["improved_cardinality_weighted_deficit_lower_bound"],
                                 old_d + 24 * expected_v)
        base = transport.improved_lower_bound(13, 10)
        self.assertEqual((base["u"], base["v"], base["w"]), (1, 1, 0))
        self.assertEqual((base["round204_collision_key_lower_bound"],
                          base["improved_collision_key_lower_bound"],
                          base["round204_deficit_lower_bound"],
                          base["improved_cardinality_weighted_deficit_lower_bound"]),
                         (4, 18, 19, 43))
        nine = transport.improved_lower_bound(13, 9)
        self.assertEqual((nine["improved_collision_key_lower_bound"],
                          nine["improved_cardinality_weighted_deficit_lower_bound"]), (32, 64))
        self.assertEqual(len(self.result["improved_lower_bound_replays"]), 52)

    def test_08_nonempty_cross_source_cell_and_forward_edge_replay(self) -> None:
        row = transport.target_replay(15, (), True, True, True, True, False)
        saved = next(item for item in self.result["lifted_other_target_replays"]
                     if item["order"] == 15 and item["padding_rows"] == [])
        self.assertEqual(row, saved)
        self.assertEqual((row["cross_source_padding_cell_count"],
                          row["cross_source_lifted_signature_count"]), (1, 41))
        self.assertEqual(len(row["other_core_edges"]), 55)
        self.assertEqual(len({edge["target_word_sha256"]
                              for edge in row["other_core_edges"]}), 54)
        self.assertTrue(all(edge["strict_forward_augmentation_replayed"]
                            for edge in row["other_core_edges"]))
        self.assertEqual(sum(len(key["actual_representative_word_sha256"])
                             for key in row["target_keys"]), 57)
        self.assertTrue(all(not key["actual_global_fiber_enumerated_at_this_order"] and
                            not key["arbitrary_order_saturation_claimed"]
                            for key in row["target_keys"]))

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
                         (300, 64, 364, 206))
        raw = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(raw["snapshot"]["through_round"], 206)
        claims = {claim["id"]: claim for claim in raw["claims"]}
        self.assertEqual([claim["id"] for claim in raw["claims"][-8:-4]],
                         ["T343", "T344", "T345", "T346"])
        for identifier in ("T343", "T344", "T345", "T346"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertFalse(claims[identifier]["conditional_target"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_SHA256)

    def test_11_navigation_theorem_log_and_reproduction(self) -> None:
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "成果02.md").read_text(encoding="utf-8")
        roadmap = (ROOT / "文档/路线图02.md").read_text(encoding="utf-8")
        theorem_index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "文档/复现02.md").read_text(encoding="utf-8")
        theorem = (ROOT / "文档/定理/其他目标纤维输运.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程/第205轮-2026-12-08.md").read_text(encoding="utf-8")
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn("当前正式成果到第206轮", readme)
        self.assertIn("other-target-fiber-transport.json", readme)
        self.assertIn(EXPECTED_SHA256, readme)
        self.assertIn("T343—T346", outcomes)
        self.assertIn("两卷合计360条", outcomes)
        self.assertIn("当前全局路线裁决（第206轮）", roadmap)
        self.assertIn("不自动开始第206轮", roadmap)
        self.assertIn("| 211 |", theorem_index)
        self.assertIn("第205轮-2026-12-08.md", theorem_index)
        self.assertIn("第205轮聚焦验收记录", reproduction)
        self.assertIn(EXPECTED_SHA256, reproduction)
        self.assertIn("test_other_target_fiber_transport.py", quick)
        self.assertIn("只读其他目标纤维输运验证.py", quick)
        self.assertIn("定理211.6", theorem)
        self.assertIn("17v_a", theorem)
        self.assertIn("39v_a", theorem)
        self.assertIn("18", theorem)
        self.assertIn("43", theorem)
        self.assertIn("不自动开始第206轮", theorem)
        self.assertIn("开始第205轮", log)
        self.assertIn(EXPECTED_SHA256, log)

    def test_12_summary_boundaries_and_old_fixed_hashes(self) -> None:
        summary = self.result["summary"]
        self.assertEqual((summary["other_target_edge_count"],
                          summary["distinct_constructed_target_word_count"],
                          summary["target_key_count"]), (55, 54, 33))
        self.assertEqual((summary["order_thirteen_actual_target_word_count"],
                          summary["order_thirteen_actual_collision_key_count"],
                          summary["order_thirteen_actual_key_deficit"],
                          summary["unhit_actual_word_count"]), (57, 14, 24, 3))
        self.assertEqual((summary["lifted_replay_count"],
                          summary["minimal_order_replay_count"],
                          summary["high_order_replay_count"],
                          summary["strict_inverse_target_replay_count"]), (54, 12, 12, 66))
        self.assertEqual(summary["total_strict_unit_core_edge_replays"], 3630)
        self.assertEqual(summary["total_strict_unit_actual_representatives"], 3762)
        self.assertEqual(summary["old_output_and_seed_batches_checked"], 3319)
        self.assertEqual(summary["cross_source_padding_cells_checked"], 172)
        self.assertEqual(summary["cross_source_lifted_signatures_checked"], 7052)
        self.assertEqual(summary["lower_bound_replay_count"], 52)
        self.assertEqual((summary["v_coefficient_collision_before"],
                          summary["v_coefficient_collision_after"],
                          summary["v_coefficient_deficit_before"],
                          summary["v_coefficient_deficit_after"]), (3, 17, 15, 39))
        self.assertEqual(summary["v_next_source_coefficients_unchanged"], [29, 54])
        for field in ("general_actual_target_saturation_claimed",
                      "additional_low_row_outgoing_edges_classified",
                      "area_nine_arbitrary_order_classification_claimed",
                      "area_ten_arbitrary_order_classification_claimed",
                      "saved_target_coefficients_used", "solver_used",
                      "natural_area_partner_constructed", "natural_area_partner_excluded",
                      "actual_individual_second_exponent_identified",
                      "arbitrary_order_saved_target_proved",
                      "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(summary[field], field)
        expected = {
            "见证/运输/sk17-block-pair-fiber.json": ROUND204_SHA256,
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
