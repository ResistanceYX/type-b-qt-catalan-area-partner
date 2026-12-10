#!/usr/bin/env python3
"""Round 213 focused acceptance for area-three reverse transport and zero increment."""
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

from typeb.transport import area_three_source_reverse_transport as transport
from typeb.transport import area_four_source_reverse_transport as previous

WITNESS = ROOT / "见证/运输/area-three-source-reverse-transport.json"
INDEPENDENT = ROOT / "测试/只读面积三源纤维逆向输运验证.py"
EXPECTED_SIZE = 2144128
EXPECTED_SHA256 = "80959e7f0f79c2231ff26681341693ed36621cd5f352903644db5987b41a9d00"
ROUND212_SHA256 = "7c9ea70bbc0820803543de3a0983ccfab0384cc098f98d6c45cb46ee57090e4b"
ROUND211_SHA256 = "ed98411b6deb88f9848b82942506b20556b348c70abc64c8cc968870f8cbd391"
ROUND210_SHA256 = "c7ebdc2775a6b52b8d18cacb82dcdc85c6977615fb414a7e9e9a15f5614a9b37"
ROUND209_SHA256 = "3372144ff3243385c0a91721afb2a229b914f1c2367e722a941e5e25bee08c44"
ROUND208_SHA256 = "db2e6172c533bf03daff98c91b6d5abe5da36a97c564188ee123dca13db8c976"
ROUND207_SHA256 = "ddc8a7c8e762f08da08b6a1aaad398e15cd7a32b5db29bccb5e92c1be1dcbda5"
ROUND192_SHA256 = "19c2f9899b5d78c2573676b536cfe55bf1c61feb5301644d17dd245b77b430f3"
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


class Round213AreaThreeSourceReverseTransportTests(unittest.TestCase):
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
        self.assertEqual((metadata["round"], metadata["section"]), (213, 219))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        self.assertEqual(metadata["round212_witness_sha256"], ROUND212_SHA256)
        self.assertEqual(metadata["round192_witness_sha256"], ROUND192_SHA256)

    def test_02_independent_standard_library_normal_optimized_and_read_only(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积三源纤维逆向输运验证.py", optimized=optimized)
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
        for text in ("def inverse_area_three_signature", "def area_three_records",
                     "def record_from_family", "sys.stdout.buffer.write"):
            self.assertIn(text, source)

    def test_03_973_edges_155_words_155_keys_and_fixed_round212_input(self) -> None:
        graph = self.result["order_thirteen_complete_reverse_graph"]
        self.assertEqual((graph["incoming_edge_count"], graph["distinct_source_word_count"],
                          graph["distinct_source_key_count"]), (973, 155, 155))
        self.assertEqual(tuple(graph["incoming_edges_per_target"]),
                         transport.EXPECTED_BASE_INDEGREES)
        self.assertEqual(len(transport.EXPECTED_BASE_INDEGREES), 271)
        self.assertEqual({degree: graph["incoming_edges_per_target"].count(degree)
                          for degree in (1, 2, 4)}, {1: 1, 2: 54, 4: 216})
        self.assertEqual((graph["constructed_collision_key_count"],
                          graph["constructed_key_deficit"]), (0, 0))
        self.assertEqual(len({tuple(row["base_high_tail_above_3"])
                              for row in graph["source_keys"]}), 155)
        self.assertEqual([row["source_key_code"] for row in graph["source_keys"]],
                         [f"ts{index:03d}" for index in range(1, 156)])
        self.assertTrue(all(row["constructed_source_word_count"] == 1
                            for row in graph["source_keys"]))
        fixed212 = json.loads((ROOT / "见证/运输/area-four-source-reverse-transport.json").read_bytes())
        fixed_fibers = [(row["source_key_code"], tuple(row["descent_positions"]),
                         tuple(sorted(row["actual_words"])))
                        for row in fixed212["order_thirteen_exact_source_census"]
                        ["source_key_fibers"]]
        self.assertEqual(list(transport.ROUND212_SOURCE_FIBERS), fixed_fibers)
        self.assertEqual((len(fixed_fibers), sum(len(row[2]) for row in fixed_fibers)), (271, 271))
        self.assertEqual(len({row["word"] for row in graph["targets"]}), 271)
        self.assertTrue(graph["complete_actual_one_step_incoming_graph_at_order_thirteen"])
        self.assertTrue(graph["all_edges_forward_replayed"])
        for edge in graph["incoming_edges"]:
            target, reason = transport.augmented_loss_word(13, edge["source_word"], edge["row"])
            self.assertEqual(reason, "legal")
            self.assertEqual(target, graph["targets"][edge["target_index"]]["word"])

    def test_04_complete_area_three_decoder_and_zero_padding_exactness(self) -> None:
        census = self.result["order_thirteen_exact_source_census"]
        self.assertEqual((census["area_three_complete_path_count_at_order"],
                          census["area_three_complete_key_count_at_order"],
                          census["area_three_complete_collision_class_count_at_order"],
                          census["area_three_complete_key_deficit_at_order"]), (298, 298, 0, 0))
        self.assertFalse(census["complete_path_enumeration_performed"])
        self.assertTrue(census["complete_area_three_decoder_used"])
        self.assertTrue(census["area_three_decoder_is_arbitrary_order"])
        self.assertEqual((census["source_actual_word_count"],
                          census["source_actual_collision_key_count"],
                          census["source_actual_key_deficit"],
                          census["additional_actual_source_word_count"]), (155, 0, 0, 0))
        self.assertEqual([(row["fiber_size"], row["key_count"])
                          for row in census["source_actual_fiber_size_histogram"]], [(1, 155)])
        self.assertEqual(census["source_family_counts"],
                         {"triple_corner": 147, "adjacent_two_one": 8})
        self.assertTrue(census["constructed_sources_exactly_saturate_selected_fibers_at_order_thirteen"])
        self.assertTrue(census["zero_padding_lifts_exactly_saturate_selected_fibers_at_every_order"])
        self.assertEqual(census["previous_base_lower_bound_key_counts"], {})
        for row in census["source_key_fibers"]:
            reading = transport.decode_area_three_signature(13, row["descent_positions"])
            decoded = transport.record_from_family(13, reading, True)
            self.assertEqual(decoded["word"], row["actual_words"][0])
            self.assertEqual(row["constructed_source_words"], row["actual_words"])
            self.assertEqual(row["actual_global_fiber_size"], 1)
            self.assertEqual(row["additional_actual_source_words"], [])
            self.assertTrue(row["exact_at_order_thirteen"])
            self.assertTrue(row["zero_padding_lifts_exact_by_arbitrary_order_decoder"])
        self.assertEqual(len(transport.area_three_records(13, True)), 298)
        self.assertFalse(census["positive_padding_arbitrary_order_actual_saturation_claimed"])
        zero_rows = [row for row in self.result["lifted_reverse_replays"] if row["padding_size"] == 0]
        self.assertEqual(len(zero_rows), 6)
        for row in zero_rows:
            self.assertTrue(row["core_actual_fibers_exact_at_this_unit"])
            self.assertEqual(row["zero_padding_core_fiber_decoder_checks"], 155)

    def test_05_arbitrary_order_classification_in_all_twenty_one_cells(self) -> None:
        rows = self.result["lifted_reverse_replays"]
        self.assertEqual(len(rows), 21)
        for row in rows:
            m = row["padding_size"]
            self.assertEqual(row["actual_incoming_edge_count"], 973 + 271 * m)
            self.assertEqual(row["distinct_actual_source_word_count"], 155 + 271 * m)
            self.assertEqual(row["distinct_actual_source_key_count"], 155 + 271 * m)
            self.assertEqual((row["core_source_key_count"],
                              row["padding_deletion_source_key_count"]), (155, 271 * m))
            self.assertEqual(len(row["target_ledger"]), 271)
            for ledger, base in zip(row["target_ledger"], transport.EXPECTED_BASE_INDEGREES):
                self.assertEqual((ledger["core_incoming_edge_count"],
                                  ledger["padding_deletion_incoming_edge_count"],
                                  ledger["actual_total_incoming_edge_count"]),
                                 (base, m, base + m))
            self.assertTrue(row["padding_deletion_sources_belong_to_round212_old_source_keys"])
            self.assertTrue(row["complete_actual_reverse_classification_at_this_unit"])
            self.assertTrue(row["all_actual_edges_forward_replayed"])
            self.assertTrue(row["all_ten_cross_family_separations_hold"])
            self.assertTrue(row["all_old_batch_symbolic_invariants_replayed"])
            self.assertEqual((row["new_actual_source_key_count"],
                              row["new_actual_representative_count"],
                              row["new_actual_collision_key_lower_bound"],
                              row["new_actual_key_deficit_lower_bound"]), (155, 155, 0, 0))
            self.assertEqual(row["core_actual_fibers_exact_at_this_unit"], m == 0)
            self.assertEqual(row["zero_padding_core_fiber_decoder_checks"], 155 if m == 0 else 0)
            self.assertFalse(row["positive_padding_fiber_saturation_claimed"])
            self.assertFalse(row["arbitrary_order_saturation_claimed"])
        extra = rows[-1]
        self.assertEqual((extra["order"], tuple(extra["padding_rows"])),
                         (27, (0, 2, 4, 6, 8, 10, 12)))
        self.assertEqual((extra["actual_incoming_edge_count"],
                          extra["distinct_actual_source_word_count"],
                          extra["distinct_actual_source_key_count"]), (2870, 2052, 2052))
        self.assertEqual((extra["round205_same_area_target_signatures_compared"],
                          extra["round206_same_area_low_row_signatures_compared"]), (33, 42))

    def test_06_symbolic_separation_by_padding_counts(self) -> None:
        separation = self.result["symbolic_old_family_separation"]
        self.assertEqual(separation["new_key_count"], 155)
        self.assertEqual(len(separation["certificates"]), 155)
        self.assertTrue(separation["all_155_separated_from_every_counted_old_family"])
        self.assertEqual((separation["base_old_output_seed_key_count"],
                          separation["base_structured_old_key_count"],
                          separation["base_old_intersection_count"]), (0, 0, 0))
        self.assertEqual(separation["structured_low_even_count_minus_new_m"], {
            "round203_41_source_keys": -6,
            "round205_33_target_keys": -7,
            "round206_low_row_images": -6,
            "round207_nine_source_keys": -6,
            "round208_fifty_source_keys": -5,
            "round209_137_source_keys": -4,
            "round210_259_source_keys": -3,
            "round211_320_source_keys": -2,
            "round212_271_source_keys": -1,
        })
        offsets = separation["old_output_seed_padding_count_minus_new_m"]
        self.assertEqual(len(offsets), 17)
        self.assertEqual(offsets["binary"], -1)
        self.assertTrue(all(value < 0 for value in offsets.values()))
        self.assertEqual(separation["old_families_with_equal_padding_count"], [])
        for row in separation["certificates"]:
            self.assertEqual(row["new_low_even_padding_count"], "m")
            self.assertEqual(row["base_order_thirteen_old_output_seed_matches"], [])
            self.assertTrue(row["separated_at_base_by_complete_area_three_decoder"])
            self.assertTrue(row["separated_for_positive_k_by_padding_count"])
            self.assertTrue(row["zero_padding_lift_fiber_exact_at_every_order"])
        for row in transport.old_family_invariants():
            self.assertEqual(row["padding_count_minus_new_m"], 3 - row["base_area"])

    def test_07_ten_cross_comparisons_and_finite_replay_totals(self) -> None:
        fields = {
            "old_41_source_signatures_compared": 533,
            "round207_same_area_source_signatures_compared": 117,
            "round208_same_area_source_signatures_compared": 3300,
            "round209_same_area_source_signatures_compared": 22605,
            "round210_same_area_source_signatures_compared": 54390,
            "round211_same_area_source_signatures_compared": 41600,
            "round212_same_area_source_signatures_compared": 14363,
            "round205_same_area_target_signatures_compared": 33,
            "round206_same_area_low_row_signatures_compared": 42,
            "old_output_and_seed_signatures_compared": 10177,
            "round199_200_seed_signatures_compared": 910,
        }
        for field, expected_total in fields.items():
            self.assertEqual(sum(row[field] for row in self.result["lifted_reverse_replays"]),
                             expected_total)
        for field, expected in (("lifted_actual_incoming_edge_count", 27208),
                                ("lifted_distinct_source_word_count", 10030),
                                ("lifted_explicit_source_key_count", 10030),
                                ("lifted_new_actual_representative_count", 3255),
                                ("zero_padding_core_fiber_decoder_checks", 930)):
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
                expected_cells = (transport.safe_binomial(n - area - 10, area - 3)
                                  if area >= 3 and n >= 2 * area + 7 else 0)
                self.assertEqual(cells, expected_cells)
                self.assertEqual(cells, transport.round212_terminal_source_cell_count(n, area + 1))
                self.assertEqual(cells, transport.round211_terminal_source_cell_count(n, area + 2))
                self.assertEqual(cells, transport.round209_cell_count(n, area + 4))
                self.assertEqual(current["new_actual_source_key_count_lower_bound"], 155 * cells)
                self.assertEqual(current["new_actual_source_path_count_lower_bound"], 155 * cells)
        for row in self.result["lifted_reverse_replays"]:
            self.assertEqual(transport.terminal_source_cell_count(row["order"], row["source_area"]),
                             len(transport.target_padding_choices(row["order"] - 13,
                                                                  row["padding_size"])))
        def pair(n: int, area: int) -> tuple[int, int]:
            row = transport.improved_lower_bound(n, area)
            return (row["improved_collision_key_lower_bound"],
                    row["improved_cardinality_weighted_deficit_lower_bound"])
        for arguments, expected in (((13, 3), (0, 0)), ((13, 4), (1, 1)),
                                    ((14, 4), (1, 1)), ((15, 4), (1, 1)),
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
        self.assertEqual(pair(13, 3), (0, 0))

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
                             row["round212_collision_key_lower_bound"])
            self.assertEqual(row["improved_cardinality_weighted_deficit_lower_bound"],
                             row["round212_cardinality_weighted_deficit_lower_bound"])
            self.assertFalse(row["lower_bound_formula_changed"])
            self.assertTrue(row["terminal_source_cell_equals_round212_z_one_area_later"])
            self.assertTrue(row["terminal_source_cell_equals_round211_z_two_areas_later"])
            self.assertTrue(row["terminal_source_cell_equals_s_four_areas_later"])
            self.assertTrue(row["positive_padding_actual_fibers_are_lower_bounds_not_saturation"])
            self.assertTrue(row["zero_new_provable_increment_is_not_high_order_collision_freeness"])
        self.assertEqual({row["order"] for row in high}, {50, 1000})
        self.assertEqual({row["area"] for row in high},
                         {4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 25, 100})
        for bad in ((15, (1,)), (16, (0, 1)), (20, (0, 2, 4, 6, 8))):
            with self.subTest(bad_padding=bad), self.assertRaises(Exception):
                transport.lifted_reverse_replay(*bad)
        with self.assertRaises(Exception):
            transport.generalized_word(15, transport.ROUND212_SOURCE_FIBERS[0][2][0], (0, 2))
        with self.assertRaises(Exception):
            transport.terminal_source_cell_count(True, 3)
        self.assertEqual(transport.terminal_source_cell_count(13, 2), 0)
        self.assertEqual(transport.terminal_source_cell_count(13, 3), 1)

    def test_10_overwrite_tamper_verify_and_fresh_write(self) -> None:
        before = hashlib.sha256(WITNESS.read_bytes()).hexdigest()
        done = run_python("-m", "typeb.transport.area_three_source_reverse_transport", "--verify")
        self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
        self.assertEqual(done.stderr, b"")
        report = json.loads(done.stdout)
        self.assertEqual((report["bytes"], report["sha256"], report["verified"]),
                         (EXPECTED_SIZE, EXPECTED_SHA256, True))
        with mock.patch.object(transport, "build_analysis", return_value=self.result):
            with self.assertRaises(Exception):
                transport.main(["--write-new"])
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)
        with tempfile.TemporaryDirectory(prefix="round213-test-") as temporary:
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
        self.assertEqual(registry["snapshot"]["through_round"], 214)
        self.assertEqual(len(registry["claims"]), 96)
        claims = {row["id"]: row for row in registry["claims"]}
        for number in range(375, 379):
            claim = claims[f"T{number}"]
            self.assertIn("第219", claim["proof"])
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
        self.assertEqual(registry["claims"][-1]["id"], "T382")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        for text in ("第213轮", "155", "396", "973", "零新增", "12", "53", "54", "181", "188"):
            self.assertIn(text, readme)
        for relative in ("成果02.md", "文档/路线图02.md", "文档/定理/README02.md",
                         "文档/复现02.md", "文档/定理/面积三源纤维逆向输运.md",
                         "思维过程/第213轮-2026-12-09.md"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("213", text)
        for relative in ("成果02.md", "文档/复现02.md", "文档/定理/面积三源纤维逆向输运.md",
                         "思维过程/第213轮-2026-12-09.md"):
            self.assertIn("area-three-source-reverse-transport.json",
                          (ROOT / relative).read_text(encoding="utf-8"))
        theorem = (ROOT / "文档/定理/面积三源纤维逆向输运.md").read_text(encoding="utf-8")
        for text in ("973", "155", "零新增", "0／0", "18／18", EXPECTED_SHA256):
            self.assertIn(text, theorem)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("T375", index)
        self.assertIn("T378", index)

    def test_12_stop_boundary_and_fixed_old_witness_hashes(self) -> None:
        summary = self.result["summary"]
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["natural_area_partner_excluded"])
        self.assertFalse(summary["actual_individual_second_exponent_identified"])
        self.assertFalse(summary["arbitrary_order_saved_target_proved"])
        self.assertFalse(summary["complete_target_decomposition_constructed"])
        self.assertFalse(summary["original_problem_solved"])
        self.assertFalse(summary["arbitrary_order_155_source_fibers_saturated"])
        self.assertFalse(summary["positive_padding_155_source_fibers_saturated"])
        self.assertTrue(summary["zero_padding_155_source_fibers_completely_decoded_arbitrary_order"])
        self.assertFalse(summary["zero_increment_means_high_order_collision_freeness"])
        self.assertFalse(summary["general_actual_target_saturation_claimed"])
        self.assertFalse(summary["area_three_arbitrary_order_classification_newly_claimed"])
        self.assertFalse(summary["saved_target_coefficients_used"])
        self.assertFalse(summary["solver_used"])
        metadata = self.result["metadata"]
        self.assertFalse(metadata["github_uploaded"])
        self.assertFalse(metadata["update_package_created"])
        self.assertFalse(metadata["next_round_started"])
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        expected = {
            "见证/运输/area-four-source-reverse-transport.json": ROUND212_SHA256,
            "见证/运输/area-five-source-reverse-transport.json": ROUND211_SHA256,
            "见证/运输/area-six-source-reverse-transport.json": ROUND210_SHA256,
            "见证/运输/area-seven-source-reverse-transport.json": ROUND209_SHA256,
            "见证/运输/area-eight-source-reverse-transport.json": ROUND208_SHA256,
            "见证/运输/extra-target-reverse-transport.json": ROUND207_SHA256,
            "见证/运输/low-row-generalized-padding.json": ROUND206_SHA256,
            "见证/运输/other-target-fiber-transport.json": ROUND205_SHA256,
            "见证/运输/area-three-descent-set-completeness.json": ROUND192_SHA256,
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
        self.assertEqual(hashlib.sha256((ROOT /
            "src/typeb/transport/area_four_source_reverse_transport.py").read_bytes()).hexdigest(),
            "d0e7ea8798f3fd70220fa56f84a844191eb1d5e6deef3661f2b6ed0488198b3c")
        self.assertEqual(hashlib.sha256((ROOT /
            "测试/只读面积四源纤维逆向输运验证.py").read_bytes()).hexdigest(),
            "5f31b9c1a4bb6f75e05d142ccd8ff5ac37d97d5a7c1c625eb10aadb69f4ea665")


if __name__ == "__main__":
    unittest.main(verbosity=2)
