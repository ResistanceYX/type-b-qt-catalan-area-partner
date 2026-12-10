#!/usr/bin/env python3
"""Round 212 focused acceptance for terminal reverse transport and zero increment."""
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

from typeb.transport import area_four_source_reverse_transport as transport
from typeb.transport import area_five_source_reverse_transport as previous

WITNESS = ROOT / "见证/运输/area-four-source-reverse-transport.json"
INDEPENDENT = ROOT / "测试/只读面积四源纤维逆向输运验证.py"
EXPECTED_SIZE = 2644012
EXPECTED_SHA256 = "7c9ea70bbc0820803543de3a0983ccfab0384cc098f98d6c45cb46ee57090e4b"
ROUND211_SHA256 = "ed98411b6deb88f9848b82942506b20556b348c70abc64c8cc968870f8cbd391"
ROUND210_SHA256 = "c7ebdc2775a6b52b8d18cacb82dcdc85c6977615fb414a7e9e9a15f5614a9b37"
ROUND209_SHA256 = "3372144ff3243385c0a91721afb2a229b914f1c2367e722a941e5e25bee08c44"
ROUND208_SHA256 = "db2e6172c533bf03daff98c91b6d5abe5da36a97c564188ee123dca13db8c976"
ROUND207_SHA256 = "ddc8a7c8e762f08da08b6a1aaad398e15cd7a32b5db29bccb5e92c1be1dcbda5"
ROUND193_SHA256 = "5d6e63a8859535fc282c4791ef86839507ec107b4ae8154f2064bf462f341a46"
ROUND194_SHA256 = "7f1e660783fe247841c09dc166429549786678d50b871f0d2f950c05ea1519bd"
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


class Round212AreaFourSourceReverseTransportTests(unittest.TestCase):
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
        self.assertEqual((metadata["round"], metadata["section"]), (212, 218))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        self.assertEqual(metadata["round211_witness_sha256"], ROUND211_SHA256)
        self.assertEqual(metadata["round193_witness_sha256"], ROUND193_SHA256)

    def test_02_independent_standard_library_normal_optimized_and_read_only(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积四源纤维逆向输运验证.py", optimized=optimized)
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
        self.assertIn("def decode_area_four_signature", source)
        self.assertIn("def record_from_family", source)
        self.assertIn("sys.stdout.buffer.write", source)

    def test_03_1304_edges_271_words_271_keys_and_fixed_round211_input(self) -> None:
        graph = self.result["order_thirteen_complete_reverse_graph"]
        self.assertEqual((graph["incoming_edge_count"], graph["distinct_source_word_count"],
                          graph["distinct_source_key_count"]), (1304, 271, 271))
        self.assertEqual(tuple(graph["incoming_edges_per_target"]),
                         transport.EXPECTED_BASE_INDEGREES)
        self.assertEqual(len(transport.EXPECTED_BASE_INDEGREES), 325)
        self.assertEqual({degree: graph["incoming_edges_per_target"].count(degree)
                          for degree in (2, 3, 5)},
                         {2: 9, 3: 147, 5: 169})
        self.assertEqual((graph["constructed_collision_key_count"],
                          graph["constructed_key_deficit"]), (0, 0))
        self.assertEqual(len({tuple(row["base_high_tail_above_3"])
                              for row in graph["source_keys"]}), 271)
        self.assertEqual([row["source_key_code"] for row in graph["source_keys"]],
                         [f"fs{index:03d}" for index in range(1, 272)])
        self.assertTrue(all(row["constructed_source_word_count"] == 1
                            for row in graph["source_keys"]))
        fixed211 = json.loads((ROOT / "见证/运输/area-five-source-reverse-transport.json").read_bytes())
        fixed_fibers = [(row["source_key_code"], tuple(row["descent_positions"]),
                         tuple(sorted(row["actual_words"])))
                        for row in fixed211["order_thirteen_exact_source_census"]
                        ["source_key_fibers"]]
        self.assertEqual(list(transport.ROUND211_SOURCE_FIBERS), fixed_fibers)
        self.assertEqual((len(fixed_fibers), sum(len(row[2]) for row in fixed_fibers)), (320, 325))
        targets = {row["word"] for row in graph["targets"]}
        self.assertEqual(len(targets), 325)
        self.assertTrue(graph["complete_actual_one_step_incoming_graph_at_order_thirteen"])
        self.assertTrue(graph["all_edges_forward_replayed"])
        for edge in graph["incoming_edges"]:
            target, reason = transport.augmented_loss_word(13, edge["source_word"], edge["row"])
            self.assertEqual(reason, "legal")
            self.assertEqual(target, graph["targets"][edge["target_index"]]["word"])

    def test_04_complete_area_four_decoder_and_unique_old_collision_absent(self) -> None:
        census = self.result["order_thirteen_exact_source_census"]
        self.assertEqual((census["area_four_complete_path_count_at_order"],
                          census["area_four_complete_key_count_at_order"],
                          census["area_four_complete_collision_class_count_at_order"],
                          census["area_four_complete_key_deficit_at_order"]),
                         (848, 847, 1, 1))
        self.assertFalse(census["complete_path_enumeration_performed"])
        self.assertTrue(census["complete_area_four_decoder_used"])
        self.assertEqual((census["source_actual_word_count"],
                          census["source_actual_collision_key_count"],
                          census["source_actual_key_deficit"],
                          census["additional_actual_source_word_count"]), (271, 0, 0, 0))
        self.assertEqual([(row["fiber_size"], row["key_count"])
                          for row in census["source_actual_fiber_size_histogram"]], [(1, 271)])
        self.assertEqual(census["source_family_counts"],
                         transport.EXPECTED_BASE_SOURCE_FAMILY_COUNTS)
        self.assertEqual(census["source_family_counts"],
                         {"four_corners": 216, "two_one_one": 27,
                          "one_two_one": 27, "terminal_three_one": 1})
        self.assertTrue(census["constructed_sources_exactly_saturate_selected_fibers_at_order_thirteen"])
        self.assertTrue(census["unique_area_four_collision_is_absent_from_the_271_keys"])
        self.assertTrue(census["unique_area_four_collision_is_the_previous_binary_key"])
        self.assertEqual(census["previous_base_lower_bound_key_counts"], {"binary": 1})
        actual_words = []
        for row in census["source_key_fibers"]:
            readings = transport.decode_area_four_signature(13, row["descent_positions"])
            decoded = [transport.record_from_family(13, reading, True)["word"]
                       for reading in readings]
            self.assertEqual(len(readings), 1)
            self.assertEqual(sorted(decoded), sorted(row["actual_words"]))
            self.assertEqual(sorted(row["constructed_source_words"]), sorted(row["actual_words"]))
            self.assertEqual(row["actual_global_fiber_size"], 1)
            self.assertEqual(row["additional_actual_source_words"], [])
            self.assertTrue(row["exact_for_order_thirteen_only"])
            actual_words.extend(decoded)
        self.assertEqual(len(actual_words), 271)
        self.assertEqual(transport.area_four_path_count(13), 848)
        self.assertEqual(transport.area_four_collision_class_count(13), 1)
        self.assertEqual(transport.area_four_key_count(13), 847)
        self.assertFalse(census["arbitrary_order_actual_saturation_claimed"])

    def test_05_arbitrary_order_classification_in_all_twenty_one_cells(self) -> None:
        rows = self.result["lifted_reverse_replays"]
        self.assertEqual(len(rows), 21)
        for row in rows:
            m = row["padding_size"]
            self.assertEqual(row["actual_incoming_edge_count"], 1304 + 325 * m)
            self.assertEqual(row["distinct_actual_source_word_count"], 271 + 325 * m)
            self.assertEqual(row["distinct_actual_source_key_count"], 271 + 320 * m)
            self.assertEqual((row["core_source_key_count"],
                              row["padding_deletion_source_key_count"]), (271, 320 * m))
            self.assertEqual(len(row["target_ledger"]), 325)
            for ledger, base in zip(row["target_ledger"], transport.EXPECTED_BASE_INDEGREES):
                self.assertEqual((ledger["core_incoming_edge_count"],
                                  ledger["padding_deletion_incoming_edge_count"],
                                  ledger["actual_total_incoming_edge_count"]),
                                 (base, m, base + m))
            self.assertTrue(row["padding_deletion_sources_belong_to_round211_old_source_keys"])
            self.assertTrue(row["complete_actual_reverse_classification_at_this_unit"])
            self.assertTrue(row["all_actual_edges_forward_replayed"])
            self.assertTrue(row["all_nine_cross_family_separations_hold"])
            self.assertTrue(row["all_old_batch_symbolic_invariants_replayed"])
            self.assertEqual((row["new_actual_source_key_count"],
                              row["new_actual_representative_count"],
                              row["new_actual_collision_key_lower_bound"],
                              row["new_actual_key_deficit_lower_bound"]), (271, 271, 0, 0))
            self.assertEqual(row["core_actual_fibers_exact_at_this_unit"], row["order"] == 13)
            self.assertFalse(row["arbitrary_order_saturation_claimed"])
        extra = rows[-1]
        self.assertEqual((extra["order"], tuple(extra["padding_rows"])), (25, (0, 2, 4, 6, 8, 10)))
        self.assertEqual((extra["actual_incoming_edge_count"],
                          extra["distinct_actual_source_word_count"],
                          extra["distinct_actual_source_key_count"]), (3254, 2221, 2191))
        self.assertEqual((extra["round205_same_area_target_signatures_compared"],
                          extra["round206_same_area_low_row_signatures_compared"]), (33, 36))

    def test_06_symbolic_separation_and_four_normalized_invariants(self) -> None:
        separation = self.result["symbolic_old_family_separation"]
        self.assertEqual(separation["new_key_count"], 271)
        self.assertEqual(len(separation["certificates"]), 271)
        self.assertTrue(separation["all_271_separated_from_every_counted_old_family"])
        self.assertEqual((separation["base_old_binary_key_count"],
                          separation["base_old_intersection_count"]), (1, 0))
        self.assertEqual(separation["only_old_family_with_equal_padding_count"], "binary")
        self.assertEqual(separation["structured_low_even_count_minus_new_m"], {
            "round203_41_source_keys": -5,
            "round205_33_target_keys": -6,
            "round206_low_row_images": -5,
            "round207_nine_source_keys": -5,
            "round208_fifty_source_keys": -4,
            "round209_137_source_keys": -3,
            "round210_259_source_keys": -2,
            "round211_320_source_keys": -1,
        })
        offsets = separation["old_output_seed_padding_count_minus_new_m"]
        self.assertEqual(len(offsets), 17)
        self.assertEqual(offsets["binary"], 0)
        self.assertEqual(sum(value == 0 for value in offsets.values()), 1)
        self.assertEqual(separation["binary_normalized_invariants"],
                         {"O": 10, "C": 1, "even_tail_above_14": [18],
                          "full_tail_above_15": [18, 21, 25]})
        self.assertEqual(separation["new_keys_sharing_binary_first_three_invariants"], ["fs050"])
        self.assertEqual(separation["new_keys_sharing_all_four_binary_invariants"], [])
        for row in separation["certificates"]:
            self.assertEqual(row["new_low_even_padding_count"], "m")
            self.assertEqual(row["base_order_thirteen_old_binary_matches"], [])
            self.assertTrue(row["separated_at_base_by_complete_area_four_decoder"])
            self.assertTrue(row["separated_for_positive_k_by_padding_count_or_normalized_invariants"])
            self.assertFalse(row["binary_full_invariant_match"])
        critical = separation["certificates"][49]
        self.assertEqual(critical["source_key_code"], "fs050")
        self.assertEqual(critical["normalized_base_invariants"]["full_tail_above_15"],
                         [18, 21, 23, 25])
        for row in transport.old_family_invariants():
            self.assertEqual(row["padding_count_minus_new_m"], 4 - row["base_area"])

    def test_07_nine_cross_comparisons_and_finite_replay_totals(self) -> None:
        fields = {
            "old_41_source_signatures_compared": 451,
            "round207_same_area_source_signatures_compared": 99,
            "round208_same_area_source_signatures_compared": 2250,
            "round209_same_area_source_signatures_compared": 11508,
            "round210_same_area_source_signatures_compared": 19166,
            "round211_same_area_source_signatures_compared": 14720,
            "round205_same_area_target_signatures_compared": 33,
            "round206_same_area_low_row_signatures_compared": 36,
            "old_output_and_seed_signatures_compared": 4560,
            "round199_200_seed_signatures_compared": 572,
        }
        summary_fields = {
            "old_41_source_signatures_compared": "old_41_source_signatures_compared",
            "round207_same_area_source_signatures_compared": "round207_source_signatures_compared",
            "round208_same_area_source_signatures_compared": "round208_source_signatures_compared",
            "round209_same_area_source_signatures_compared": "round209_source_signatures_compared",
            "round210_same_area_source_signatures_compared": "round210_source_signatures_compared",
            "round211_same_area_source_signatures_compared": "round211_source_signatures_compared",
            "round205_same_area_target_signatures_compared": "round205_target_signatures_compared",
            "round206_same_area_low_row_signatures_compared": "round206_low_row_signatures_compared",
            "old_output_and_seed_signatures_compared": "old_output_and_seed_signatures_compared",
            "round199_200_seed_signatures_compared": "round199_200_seed_signatures_compared",
        }
        for field, expected_total in fields.items():
            self.assertEqual(sum(row[field] for row in self.result["lifted_reverse_replays"]),
                             expected_total)
            self.assertEqual(self.result["summary"][summary_fields[field]], expected_total)
        for field, expected in (("lifted_actual_incoming_edge_count", 35184),
                                ("lifted_distinct_source_word_count", 13491),
                                ("lifted_explicit_source_key_count", 13371),
                                ("lifted_new_actual_representative_count", 5691)):
            self.assertEqual(self.result["summary"][field], expected)

    def test_08_all_99_bound_replays_previous_chain_and_unchanged_samples(self) -> None:
        self.assertEqual(len(self.result["unchanged_lower_bound_replays"]), 99)
        for n in range(1, 41):
            for area in range(1, 25):
                old = previous.improved_lower_bound(n, area)
                old_pair = (old["improved_collision_key_lower_bound"],
                            old["improved_cardinality_weighted_deficit_lower_bound"])
                current = transport.improved_lower_bound(n, area)
                pair = (current["improved_collision_key_lower_bound"],
                        current["improved_cardinality_weighted_deficit_lower_bound"])
                self.assertEqual(pair, old_pair)
                cells = transport.terminal_source_cell_count(n, area)
                self.assertEqual((current["new_source_collision_key_increment"],
                                  current["new_source_deficit_increment"]), (0, 0))
                expected_cells = (transport.safe_binomial(n - area - 9, area - 4)
                                  if area >= 4 and n >= 2 * area + 5 else 0)
                self.assertEqual(cells, expected_cells)
                self.assertEqual(cells, transport.round211_terminal_source_cell_count(n, area + 1))
                self.assertEqual(cells, transport.round209_cell_count(n, area + 3))
                self.assertEqual(current["new_actual_source_key_count_lower_bound"], 271 * cells)
                self.assertEqual(current["new_actual_source_path_count_lower_bound"], 271 * cells)
        for row in self.result["lifted_reverse_replays"]:
            self.assertEqual(transport.terminal_source_cell_count(row["order"], row["source_area"]),
                             len(transport.target_padding_choices(row["order"] - 13,
                                                                  row["padding_size"])))
        def pair(n: int, area: int) -> tuple[int, int]:
            row = transport.improved_lower_bound(n, area)
            return (row["improved_collision_key_lower_bound"],
                    row["improved_cardinality_weighted_deficit_lower_bound"])
        for arguments, expected in (((13, 4), (1, 1)), ((14, 4), (1, 1)), ((15, 4), (1, 1)),
                                    ((13, 5), (12, 12)), ((14, 5), (13, 13)),
                                    ((15, 5), (14, 14)), ((15, 6), (53, 54)),
                                    ((16, 6), (66, 67)), ((17, 7), (181, 188)),
                                    ((13, 6), (35, 36)), ((14, 6), (41, 42)),
                                    ((15, 7), (87, 92)), ((16, 7), (128, 134)),
                                    ((17, 8), (204, 222)), ((13, 7), (41, 44)),
                                    ((15, 8), (65, 74)), ((13, 9), (38, 70)),
                                    ((13, 10), (18, 43)), ((14, 10), (22, 54))):
            self.assertEqual(pair(*arguments), expected)
        self.assertEqual(pair(13, 5), (12, 12))
        self.assertNotEqual(pair(13, 5), (18, 18))
        self.assertEqual(pair(13, 4), (1, 1))

    def test_09_twenty_four_high_order_formulas_and_invalid_padding(self) -> None:
        high = self.result["high_order_formula_replays"]
        self.assertEqual(len(high), 24)
        for row in high:
            n, area = row["order"], row["area"]
            cells = transport.terminal_source_cell_count(n, area)
            self.assertEqual(row["terminal_source_padding_cell_count"], cells)
            self.assertEqual(row["new_source_collision_key_increment"], 0)
            self.assertEqual(row["new_source_deficit_increment"], 0)
            self.assertEqual(row["improved_collision_key_lower_bound"],
                             row["round211_collision_key_lower_bound"])
            self.assertEqual(row["improved_cardinality_weighted_deficit_lower_bound"],
                             row["round211_cardinality_weighted_deficit_lower_bound"])
            self.assertFalse(row["lower_bound_formula_changed"])
            self.assertTrue(row["terminal_source_cell_equals_round211_z_one_area_later"])
            self.assertTrue(row["terminal_source_cell_equals_s_three_areas_later"])
            self.assertTrue(row["actual_fibers_are_lower_bounds_not_saturation_above_the_base"])
            self.assertTrue(row["zero_new_provable_increment_is_not_high_order_collision_freeness"])
        self.assertEqual({row["order"] for row in high}, {50, 1000})
        self.assertEqual({row["area"] for row in high}, {4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 25, 100})
        for bad in ((15, (1,)), (16, (0, 1)), (20, (0, 2, 4, 6, 8))):
            with self.subTest(bad_padding=bad), self.assertRaises(Exception):
                transport.lifted_reverse_replay(*bad)
        with self.assertRaises(Exception):
            transport.generalized_word(15, transport.ROUND211_SOURCE_FIBERS[0][2][0], (0, 2))
        with self.assertRaises(Exception):
            transport.terminal_source_cell_count(True, 4)
        self.assertEqual(transport.terminal_source_cell_count(13, 3), 0)

    def test_10_overwrite_tamper_verify_and_fresh_write(self) -> None:
        before = hashlib.sha256(WITNESS.read_bytes()).hexdigest()
        done = run_python("-m", "typeb.transport.area_four_source_reverse_transport", "--verify")
        self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
        self.assertEqual(done.stderr, b"")
        report = json.loads(done.stdout)
        self.assertEqual((report["bytes"], report["sha256"], report["verified"]),
                         (EXPECTED_SIZE, EXPECTED_SHA256, True))
        with mock.patch.object(transport, "build_analysis", return_value=self.result):
            with self.assertRaises(Exception):
                transport.main(["--write-new"])
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)
        with tempfile.TemporaryDirectory(prefix="round212-test-") as temporary:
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
        self.assertEqual(registry["snapshot"]["through_round"], 213)
        self.assertEqual(len(registry["claims"]), 92)
        claims = {row["id"]: row for row in registry["claims"]}
        for number in range(371, 375):
            claim = claims[f"T{number}"]
            self.assertIn("第218", claim["proof"])
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
        self.assertEqual(registry["claims"][-1]["id"], "T378")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        for text in ("第212轮", "271", "392", "1304", "零新增", "12", "53", "54", "181", "188"):
            self.assertIn(text, readme)
        for relative in ("成果02.md", "文档/路线图02.md", "文档/定理/README02.md",
                         "文档/复现02.md", "文档/定理/面积四源纤维逆向输运.md",
                         "思维过程/第212轮-2026-12-09.md"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("212", text)
        for relative in ("成果02.md", "文档/复现02.md", "文档/定理/面积四源纤维逆向输运.md",
                         "思维过程/第212轮-2026-12-09.md"):
            self.assertIn("area-four-source-reverse-transport.json",
                          (ROOT / relative).read_text(encoding="utf-8"))
        theorem = (ROOT / "文档/定理/面积四源纤维逆向输运.md").read_text(encoding="utf-8")
        for text in ("1304", "271", "零新增", "18／18", "fs050", EXPECTED_SHA256):
            self.assertIn(text, theorem)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("T371", index)
        self.assertIn("T374", index)

    def test_12_stop_boundary_and_fixed_old_witness_hashes(self) -> None:
        summary = self.result["summary"]
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["natural_area_partner_excluded"])
        self.assertFalse(summary["actual_individual_second_exponent_identified"])
        self.assertFalse(summary["arbitrary_order_saved_target_proved"])
        self.assertFalse(summary["complete_target_decomposition_constructed"])
        self.assertFalse(summary["original_problem_solved"])
        self.assertFalse(summary["arbitrary_order_271_source_fibers_saturated"])
        self.assertFalse(summary["zero_increment_means_high_order_collision_freeness"])
        self.assertFalse(summary["general_actual_target_saturation_claimed"])
        self.assertFalse(summary["area_four_arbitrary_order_classification_newly_claimed"])
        self.assertFalse(summary["saved_target_coefficients_used"])
        self.assertFalse(summary["solver_used"])
        metadata = self.result["metadata"]
        self.assertFalse(metadata["github_uploaded"])
        self.assertFalse(metadata["update_package_created"])
        self.assertFalse(metadata["next_round_started"])
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        expected = {
            "见证/运输/area-five-source-reverse-transport.json": ROUND211_SHA256,
            "见证/运输/area-six-source-reverse-transport.json": ROUND210_SHA256,
            "见证/运输/area-seven-source-reverse-transport.json": ROUND209_SHA256,
            "见证/运输/area-eight-source-reverse-transport.json": ROUND208_SHA256,
            "见证/运输/extra-target-reverse-transport.json": ROUND207_SHA256,
            "见证/运输/low-row-generalized-padding.json": ROUND206_SHA256,
            "见证/运输/other-target-fiber-transport.json": ROUND205_SHA256,
            "见证/运输/area-four-descent-set-collisions.json": ROUND193_SHA256,
            "见证/运输/area-five-descent-set-collisions.json": ROUND194_SHA256,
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
