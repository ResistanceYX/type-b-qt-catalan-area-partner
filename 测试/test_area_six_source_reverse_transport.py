#!/usr/bin/env python3
"""Round 210 focused acceptance for area-six reverse transport and 19/19 bounds."""
from __future__ import annotations

import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import yaml

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from typeb.transport import area_six_source_reverse_transport as transport
from typeb.transport import area_seven_source_reverse_transport as previous

WITNESS = ROOT / "见证/运输/area-six-source-reverse-transport.json"
INDEPENDENT = ROOT / "测试/只读面积六源纤维逆向输运验证.py"
EXPECTED_SIZE = 1524700
EXPECTED_SHA256 = "c7ebdc2775a6b52b8d18cacb82dcdc85c6977615fb414a7e9e9a15f5614a9b37"
ROUND209_SHA256 = "3372144ff3243385c0a91721afb2a229b914f1c2367e722a941e5e25bee08c44"
ROUND208_SHA256 = "db2e6172c533bf03daff98c91b6d5abe5da36a97c564188ee123dca13db8c976"
ROUND207_SHA256 = "ddc8a7c8e762f08da08b6a1aaad398e15cd7a32b5db29bccb5e92c1be1dcbda5"
ROUND206_SHA256 = "2cc39736bc0d09aa3372c6b89fc5c65435f85fe795f64a64e9695f22b7c41b24"
ROUND205_SHA256 = "8f922c829e2214b554d8caf3a815878a1d30a03607a54fec70a8d7633444f750"
ROUND196_SHA256 = "1f61479f28e024384e25d46364dbc8b620a6d3f9e3a012787fbb25d56d61be6b"
ROUND195_SHA256 = "d1f7b2e368d9fe7030564841cc4acb9a73e7c91fff83a0f66b034fe4a9990390"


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


class Round210AreaSixSourceReverseTransportTests(unittest.TestCase):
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
        self.assertEqual((metadata["round"], metadata["section"]), (210, 216))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        self.assertEqual(metadata["round209_witness_sha256"], ROUND209_SHA256)
        self.assertEqual(metadata["round196_witness_sha256"], ROUND196_SHA256)
        self.assertEqual(metadata["round195_witness_sha256"], ROUND195_SHA256)

    def test_02_independent_standard_library_normal_optimized_and_read_only(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积六源纤维逆向输运验证.py", optimized=optimized)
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
        self.assertIn("def decode_area_six_signature", source)
        self.assertIn("def record_from_family", source)
        self.assertIn("sys.stdout.buffer.write", source)

    def test_03_754_edges_278_words_259_keys_and_fixed_round209_input(self) -> None:
        graph = self.result["order_thirteen_complete_reverse_graph"]
        self.assertEqual((graph["incoming_edge_count"], graph["distinct_source_word_count"],
                          graph["distinct_source_key_count"]), (754, 278, 259))
        self.assertEqual(tuple(graph["incoming_edges_per_target"]),
                         transport.EXPECTED_BASE_INDEGREES)
        self.assertEqual({degree: graph["incoming_edges_per_target"].count(degree)
                          for degree in (2, 3, 4, 5, 7)},
                         {2: 1, 3: 29, 4: 30, 5: 95, 7: 10})
        self.assertEqual((graph["constructed_collision_key_count"],
                          graph["constructed_key_deficit"]), (19, 19))
        self.assertEqual(len({tuple(row["base_high_tail_above_3"])
                              for row in graph["source_keys"]}), 259)
        self.assertEqual([row["source_key_code"] for row in graph["source_keys"]],
                         [f"ws{index:03d}" for index in range(1, 260)])
        self.assertEqual(sum(row["constructed_source_word_count"] == 1
                             for row in graph["source_keys"]), 240)
        self.assertEqual(sum(row["constructed_source_word_count"] == 2
                             for row in graph["source_keys"]), 19)
        fixed209 = json.loads((ROOT / "见证/运输/area-seven-source-reverse-transport.json").read_bytes())
        fixed_fibers = [(row["source_key_code"], tuple(row["descent_positions"]),
                         tuple(sorted(row["actual_words"])))
                        for row in fixed209["order_thirteen_exact_source_census"]
                        ["source_key_fibers"]]
        self.assertEqual(list(transport.ROUND209_SOURCE_FIBERS), fixed_fibers)
        self.assertEqual((len(fixed_fibers), sum(len(row[2]) for row in fixed_fibers)), (137, 165))
        targets = {row["word"] for row in graph["targets"]}
        self.assertEqual(len(targets), 165)
        for edge in graph["incoming_edges"]:
            target, reason = transport.augmented_loss_word(13, edge["source_word"], edge["row"])
            self.assertEqual(reason, "legal")
            self.assertEqual(target, graph["targets"][edge["target_index"]]["word"])

    def test_04_complete_area_six_decoder_and_nineteen_existing_collisions(self) -> None:
        census = self.result["order_thirteen_exact_source_census"]
        self.assertEqual((census["area_six_complete_path_count_at_order"],
                          census["area_six_complete_key_count_at_order"],
                          census["area_six_complete_collision_class_count_at_order"],
                          census["area_six_complete_key_deficit_at_order"]),
                         (3928, 3813, 114, 115))
        self.assertEqual(census["area_six_complete_binary_collision_class_count_at_order"], 113)
        self.assertEqual(census["area_six_complete_unique_triple_count_at_order"], 1)
        self.assertFalse(census["complete_path_enumeration_performed"])
        self.assertTrue(census["complete_area_six_decoder_used"])
        self.assertEqual((census["source_actual_word_count"],
                          census["source_actual_collision_key_count"],
                          census["source_actual_key_deficit"],
                          census["additional_actual_source_word_count"]), (278, 19, 19, 0))
        self.assertEqual([(row["fiber_size"], row["key_count"])
                          for row in census["source_actual_fiber_size_histogram"]],
                         [(1, 240), (2, 19)])
        self.assertEqual(census["source_family_counts"],
                         transport.EXPECTED_BASE_SOURCE_FAMILY_COUNTS)
        self.assertTrue(census["constructed_sources_exactly_saturate_selected_fibers_at_order_thirteen"])
        self.assertTrue(census["nineteen_collision_keys_belong_to_round196_complete_area_six_classification"])
        self.assertFalse(census["nineteen_collision_keys_overlap_previous_propagated_lower_bound_at_base"])
        self.assertFalse(census["all_259_keys_overlap_previous_propagated_lower_bound_at_base"])
        self.assertEqual(census["previous_base_lower_bound_key_counts"],
                         {"binary": 15, "ternary": 1})
        actual_words = []
        for row in census["source_key_fibers"]:
            readings = transport.decode_area_six_signature(13, row["descent_positions"])
            decoded = [transport.record_from_family(13, reading, True)["word"]
                       for reading in readings]
            self.assertEqual(sorted(decoded), sorted(row["actual_words"]))
            self.assertEqual(sorted(row["constructed_source_words"]), sorted(row["actual_words"]))
            self.assertEqual(row["actual_global_fiber_size"], len(readings))
            self.assertEqual(row["additional_actual_source_words"], [])
            self.assertTrue(row["exact_for_order_thirteen_only"])
            actual_words.extend(decoded)
        self.assertEqual(len(actual_words), 278)
        self.assertEqual(transport.area_six_path_count(13), 3928)
        self.assertEqual(transport.area_six_binary_collision_class_count(13), 113)
        self.assertEqual(transport.area_six_collision_class_count(13), 114)
        self.assertEqual(transport.area_six_key_count(13), 3813)
        self.assertFalse(census["arbitrary_order_actual_saturation_claimed"])

    def test_05_arbitrary_order_classification_in_all_twenty_one_cells(self) -> None:
        rows = self.result["lifted_reverse_replays"]
        self.assertEqual(len(rows), 21)
        for row in rows:
            m = row["padding_size"]
            self.assertEqual(row["actual_incoming_edge_count"], 754 + 165 * m)
            self.assertEqual(row["distinct_actual_source_word_count"], 278 + 165 * m)
            self.assertEqual(row["distinct_actual_source_key_count"], 259 + 137 * m)
            self.assertEqual((row["core_source_key_count"],
                              row["padding_deletion_source_key_count"]), (259, 137 * m))
            self.assertEqual(len(row["target_ledger"]), 165)
            for ledger, base in zip(row["target_ledger"], transport.EXPECTED_BASE_INDEGREES):
                self.assertEqual((ledger["core_incoming_edge_count"],
                                  ledger["padding_deletion_incoming_edge_count"],
                                  ledger["actual_total_incoming_edge_count"]),
                                 (base, m, base + m))
            self.assertTrue(row["padding_deletion_sources_belong_to_round209_old_source_keys"])
            self.assertTrue(row["complete_actual_reverse_classification_at_this_unit"])
            self.assertTrue(row["all_actual_edges_forward_replayed"])
            self.assertTrue(row["all_seven_cross_family_separations_hold"])
            self.assertTrue(row["all_old_batch_symbolic_invariants_replayed"])
            self.assertEqual((row["new_actual_source_key_count"],
                              row["new_actual_representative_count"],
                              row["new_actual_collision_key_lower_bound"],
                              row["new_actual_key_deficit_lower_bound"]), (259, 278, 19, 19))
            self.assertEqual(row["core_actual_fibers_exact_at_this_unit"], row["order"] == 13)
            self.assertEqual(row["actual_global_fibers_enumerated_at_this_order"], row["order"] == 13)
            self.assertFalse(row["arbitrary_order_saturation_claimed"])
        extra = rows[-1]
        self.assertEqual((extra["order"], tuple(extra["padding_rows"])), (21, (0, 2, 4, 6)))
        self.assertEqual((extra["actual_incoming_edge_count"],
                          extra["distinct_actual_source_word_count"],
                          extra["distinct_actual_source_key_count"]), (1414, 938, 807))
        self.assertEqual((extra["round205_same_area_target_signatures_compared"],
                          extra["round206_same_area_low_row_signatures_compared"]), (33, 24))

    def test_06_symbolic_separation_and_base_decoder_elimination(self) -> None:
        separation = self.result["symbolic_old_family_separation"]
        self.assertEqual(separation["new_key_count"], 259)
        self.assertEqual(len(separation["certificates"]), 259)
        self.assertTrue(separation["all_259_separated_from_every_counted_old_family"])
        self.assertEqual((separation["base_old_binary_key_count"],
                          separation["base_old_ternary_key_count"],
                          separation["base_old_intersection_count"]), (15, 1, 0))
        self.assertEqual(separation["only_old_family_with_equal_padding_count"], "ternary")
        self.assertTrue(separation["ternary_base_signature_is_not_one_of_the_259"])
        self.assertEqual(separation["structured_low_even_count_minus_new_m"], {
            "round203_41_source_keys": -3,
            "round205_33_target_keys": -4,
            "round206_low_row_images": -3,
            "round207_nine_source_keys": -3,
            "round208_fifty_source_keys": -2,
            "round209_137_source_keys": -1,
        })
        offsets = separation["old_output_seed_padding_count_minus_new_m"]
        self.assertEqual(len(offsets), 17)
        self.assertEqual(offsets["binary"], 2)
        self.assertEqual(offsets["ternary"], 0)
        self.assertTrue(all(value != 0 for family, value in offsets.items() if family != "ternary"))
        for row in separation["certificates"]:
            self.assertEqual(row["new_low_even_padding_count"], "m")
            self.assertEqual(row["base_order_thirteen_old_binary_or_ternary_matches"], [])
            self.assertTrue(row["separated_at_base_by_complete_area_six_decoder"])
            self.assertTrue(row["separated_for_positive_k_by_padding_count_or_base_tail"])
        for row in transport.old_family_invariants():
            self.assertEqual(row["padding_count_minus_new_m"], 6 - row["base_area"])
            initial = {2 * j + 1 for j in range(13 - row["base_order"])}
            self.assertTrue(initial <= set(row["normalized_base_signature"]))
        self.assertEqual(transport.normalize_core_signature(10, (1, 5, 7)),
                         (1, 3, 5, 7, 11, 13))

    def test_07_seven_cross_comparisons_and_finite_replay_totals(self) -> None:
        fields = {
            "old_41_source_signatures_compared": 287,
            "round207_same_area_source_signatures_compared": 63,
            "round208_same_area_source_signatures_compared": 950,
            "round209_same_area_source_signatures_compared": 4795,
            "round205_same_area_target_signatures_compared": 33,
            "round206_same_area_low_row_signatures_compared": 24,
            "old_output_and_seed_signatures_compared": 2305,
            "round199_200_seed_signatures_compared": 250,
        }
        summary_fields = {
            "old_41_source_signatures_compared": "old_41_source_signatures_compared",
            "round207_same_area_source_signatures_compared": "round207_source_signatures_compared",
            "round208_same_area_source_signatures_compared": "round208_source_signatures_compared",
            "round209_same_area_source_signatures_compared": "round209_source_signatures_compared",
            "round205_same_area_target_signatures_compared": "round205_target_signatures_compared",
            "round206_same_area_low_row_signatures_compared": "round206_low_row_signatures_compared",
            "old_output_and_seed_signatures_compared": "old_output_and_seed_signatures_compared",
            "round199_200_seed_signatures_compared": "round199_200_seed_signatures_compared",
        }
        for field, expected_total in fields.items():
            self.assertEqual(sum(row[field] for row in self.result["lifted_reverse_replays"]),
                             expected_total)
            self.assertEqual(self.result["summary"][summary_fields[field]], expected_total)
        for field, expected in (("lifted_actual_incoming_edge_count", 19464),
                                ("lifted_distinct_source_word_count", 9468),
                                ("lifted_explicit_source_key_count", 8453),
                                ("lifted_new_actual_representative_count", 5838)):
            self.assertEqual(self.result["summary"][field], expected)

    def test_08_all_bound_replays_previous_chain_and_strengthened_samples(self) -> None:
        self.assertEqual(len(self.result["improved_lower_bound_replays"]), 81)
        for n in range(1, 41):
            for area in range(1, 25):
                old = previous.improved_lower_bound(n, area)
                old_collision = old["improved_collision_key_lower_bound"]
                old_deficit = old["improved_cardinality_weighted_deficit_lower_bound"]
                current = transport.improved_lower_bound(n, area)
                collision = current["improved_collision_key_lower_bound"]
                deficit = current["improved_cardinality_weighted_deficit_lower_bound"]
                cells = transport.terminal_source_cell_count(n, area)
                self.assertEqual((collision, deficit),
                                 (old_collision + 19 * cells, old_deficit + 19 * cells))
                expected_cells = (transport.safe_binomial(n - area - 7, area - 6)
                                  if area >= 6 and n >= 2 * area + 1 else 0)
                self.assertEqual(cells, expected_cells)
                self.assertEqual(cells, transport.round209_cell_count(n, area + 1))
                self.assertEqual(current["new_actual_source_key_count_lower_bound"], 259 * cells)
                self.assertEqual(current["new_actual_source_path_count_lower_bound"], 278 * cells)
        for row in self.result["lifted_reverse_replays"]:
            self.assertEqual(transport.terminal_source_cell_count(row["order"], row["source_area"]),
                             len(transport.target_padding_choices(row["order"] - 13,
                                                                  row["padding_size"])))
        def pair(n: int, area: int) -> tuple[int, int]:
            row = transport.improved_lower_bound(n, area)
            return (row["improved_collision_key_lower_bound"],
                    row["improved_cardinality_weighted_deficit_lower_bound"])
        for arguments, expected in (((13, 6), (35, 36)), ((14, 6), (41, 42)),
                                    ((15, 6), (48, 49)), ((15, 7), (87, 92)),
                                    ((16, 7), (128, 134)), ((17, 8), (204, 222)),
                                    ((13, 7), (41, 44)), ((14, 7), (52, 56)),
                                    ((15, 8), (65, 74)), ((13, 9), (38, 70)),
                                    ((13, 10), (18, 43)), ((14, 10), (22, 54))):
            self.assertEqual(pair(*arguments), expected)
        self.assertEqual(pair(13, 6), (35, 36))
        self.assertNotEqual(pair(13, 6), (114, 115))

    def test_09_twenty_high_order_formulas_and_invalid_padding(self) -> None:
        high = self.result["high_order_formula_replays"]
        self.assertEqual(len(high), 20)
        for row in high:
            n, area = row["order"], row["area"]
            cells = transport.terminal_source_cell_count(n, area)
            self.assertEqual(row["terminal_source_padding_cell_count"], cells)
            self.assertEqual(row["new_source_collision_key_increment"], 19 * cells)
            self.assertEqual(row["new_source_deficit_increment"], 19 * cells)
            self.assertEqual(row["improved_collision_key_lower_bound"],
                             row["round209_collision_key_lower_bound"] + 19 * cells)
            self.assertEqual(row["improved_cardinality_weighted_deficit_lower_bound"],
                             row["round209_cardinality_weighted_deficit_lower_bound"] + 19 * cells)
            self.assertTrue(row["terminal_source_cell_equals_s_at_next_area"])
            self.assertTrue(row["actual_fibers_are_lower_bounds_not_saturation_above_the_base"])
        self.assertEqual({row["order"] for row in high}, {50, 1000})
        for bad in ((15, (1,)), (16, (0, 1)), (18, (0, 2, 4, 6))):
            with self.subTest(bad_padding=bad), self.assertRaises(Exception):
                transport.lifted_reverse_replay(*bad)
        with self.assertRaises(Exception):
            transport.generalized_word(15, transport.ROUND209_SOURCE_FIBERS[0][2][0], (0, 2))
        with self.assertRaises(Exception):
            transport.terminal_source_cell_count(True, 6)
        self.assertEqual(transport.terminal_source_cell_count(13, 5), 0)

    def test_10_overwrite_tamper_verify_and_fresh_write(self) -> None:
        before = hashlib.sha256(WITNESS.read_bytes()).hexdigest()
        done = run_python("-m", "typeb.transport.area_six_source_reverse_transport", "--verify")
        self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
        self.assertEqual(done.stderr, b"")
        report = json.loads(done.stdout)
        self.assertEqual((report["bytes"], report["sha256"], report["verified"]),
                         (EXPECTED_SIZE, EXPECTED_SHA256, True))
        with mock.patch.object(transport, "build_analysis", return_value=self.result):
            with self.assertRaises(Exception):
                transport.main(["--write-new"])
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)
        with tempfile.TemporaryDirectory(prefix="round210-test-") as temporary:
            root = Path(temporary)
            same = root / "same.json"
            same.write_bytes(self.raw)
            with self.assertRaises(Exception):
                transport.write_new(self.result, same)
            self.assertEqual(same.read_bytes(), self.raw)
            fresh = root / "fresh.json"
            transport.write_new(self.result, fresh)
            self.assertEqual(fresh.read_bytes(), self.raw)
            tampered = json.loads(self.raw)
            tampered["order_thirteen_exact_source_census"]["source_actual_key_deficit"] += 1
            broken = root / "broken.json"
            broken.write_bytes(transport.canonical_bytes(tampered))
            with mock.patch.object(transport, "build_analysis", return_value=self.result):
                with self.assertRaises(Exception):
                    transport.verify_witness(broken)
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)

    def test_11_registry_navigation_log_and_reproduction(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 211)
        self.assertEqual(len(registry["claims"]), 84)
        claims = {row["id"]: row for row in registry["claims"]}
        for number in range(363, 367):
            claim = claims[f"T{number}"]
            self.assertIn("第216", claim["proof"])
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
        self.assertEqual(registry["claims"][-1]["id"], "T370")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        for text in ("第211轮", "300", "384", "35", "36", "87", "92", "204", "222"):
            self.assertIn(text, readme)
        for relative in ("成果02.md", "文档/路线图02.md", "文档/定理/README02.md",
                         "文档/复现02.md", "文档/定理/面积六源纤维逆向输运.md",
                         "思维过程/第210轮-2026-12-09.md"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("210", text)
        for relative in ("成果02.md", "文档/复现02.md", "文档/定理/面积六源纤维逆向输运.md",
                         "思维过程/第210轮-2026-12-09.md"):
            self.assertIn("area-six-source-reverse-transport.json",
                          (ROOT / relative).read_text(encoding="utf-8"))
        theorem = (ROOT / "文档/定理/面积六源纤维逆向输运.md").read_text(encoding="utf-8")
        for text in ("754", "278", "259", "19", "既有面积6碰撞", EXPECTED_SHA256):
            self.assertIn(text, theorem)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("T363", index)
        self.assertIn("T366", index)

    def test_12_stop_boundary_and_fixed_old_witness_hashes(self) -> None:
        summary = self.result["summary"]
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["natural_area_partner_excluded"])
        self.assertFalse(summary["actual_individual_second_exponent_identified"])
        self.assertFalse(summary["arbitrary_order_saved_target_proved"])
        self.assertFalse(summary["complete_target_decomposition_constructed"])
        self.assertFalse(summary["original_problem_solved"])
        self.assertFalse(summary["arbitrary_order_259_source_fibers_saturated"])
        self.assertFalse(summary["general_actual_target_saturation_claimed"])
        self.assertFalse(summary["area_six_arbitrary_order_classification_newly_claimed"])
        self.assertFalse(summary["saved_target_coefficients_used"])
        self.assertFalse(summary["solver_used"])
        metadata = self.result["metadata"]
        self.assertFalse(metadata["github_uploaded"])
        self.assertFalse(metadata["update_package_created"])
        self.assertFalse(metadata["next_round_started"])
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        expected = {
            "见证/运输/area-seven-source-reverse-transport.json": ROUND209_SHA256,
            "见证/运输/area-eight-source-reverse-transport.json": ROUND208_SHA256,
            "见证/运输/extra-target-reverse-transport.json": ROUND207_SHA256,
            "见证/运输/low-row-generalized-padding.json": ROUND206_SHA256,
            "见证/运输/other-target-fiber-transport.json": ROUND205_SHA256,
            "见证/运输/area-six-descent-set-collisions.json": ROUND196_SHA256,
            "见证/运输/area-six-descent-set-nonbinary.json": ROUND195_SHA256,
            "见证/运输/sk17-block-pair-fiber.json":
                "eec0c4cc48f8544979220724c1592c15339ba9431b7e3a3982394b70d05b6b96",
            "见证/运输/sextuple-incoming-graph-transport.json":
                "1d086975edd2a1aad7d5475fbeb540359641c779988bb405fcec2f271367c90c",
            "见证/运输/residual-sextuple-core-confluence.json":
                "ad17beaa5b6c546912eb906a546477535c3ea7e9501fd46fa9341204ec1c73b7",
            "主张登记.yaml": "7749a207ea2932e451196b3f84129224e599d7379cb0f77efa16a290489f641b",
            "成果.md": "4c0fa68f7cb61d203c89eb2431b55d6e035c6f22351033cd1d655919a02dd503",
        }
        for relative, digest in expected.items():
            with self.subTest(witness=relative):
                self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), digest)
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), EXPECTED_SHA256)


if __name__ == "__main__":
    unittest.main(verbosity=2)
