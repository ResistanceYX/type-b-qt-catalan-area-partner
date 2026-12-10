#!/usr/bin/env python3
"""Round 209 focused acceptance for area-seven reverse transport and 28/28 bounds."""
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

import yaml

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from typeb.transport import area_seven_source_reverse_transport as transport
from typeb.transport import area_eight_source_reverse_transport as previous
from typeb.transport import mixed_cardinality_core_confluence as round200
from typeb.transport import noninert_core_confluence as round199

WITNESS = ROOT / "见证/运输/area-seven-source-reverse-transport.json"
INDEPENDENT = ROOT / "测试/只读面积七源纤维逆向输运验证.py"
EXPECTED_SIZE = 691429
EXPECTED_SHA256 = "3372144ff3243385c0a91721afb2a229b914f1c2367e722a941e5e25bee08c44"
ROUND208_SHA256 = "db2e6172c533bf03daff98c91b6d5abe5da36a97c564188ee123dca13db8c976"
ROUND207_SHA256 = "ddc8a7c8e762f08da08b6a1aaad398e15cd7a32b5db29bccb5e92c1be1dcbda5"
ROUND206_SHA256 = "2cc39736bc0d09aa3372c6b89fc5c65435f85fe795f64a64e9695f22b7c41b24"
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


class Round209AreaSevenSourceReverseTransportTests(unittest.TestCase):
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
        self.assertEqual((metadata["round"], metadata["section"]), (209, 215))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        self.assertEqual(metadata["round208_witness_sha256"], ROUND208_SHA256)

    def test_02_independent_standard_library_normal_optimized_and_read_only(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积七源纤维逆向输运验证.py", optimized=optimized)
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

    def test_03_313_edges_164_words_137_keys_and_fixed_round208_input(self) -> None:
        graph = self.result["order_thirteen_complete_reverse_graph"]
        self.assertEqual((graph["incoming_edge_count"], graph["distinct_source_word_count"],
                          graph["distinct_source_key_count"]), (313, 164, 137))
        self.assertEqual(tuple(graph["incoming_edges_per_target"]),
                         transport.EXPECTED_BASE_INDEGREES)
        self.assertEqual({degree: graph["incoming_edges_per_target"].count(degree)
                          for degree in (3, 4, 5, 6)}, {3: 3, 4: 29, 5: 16, 6: 18})
        self.assertEqual((graph["constructed_collision_key_count"],
                          graph["constructed_key_deficit"]), (27, 27))
        self.assertEqual(len({tuple(row["base_high_tail_above_3"])
                              for row in graph["source_keys"]}), 137)
        self.assertEqual([row["source_key_code"] for row in graph["source_keys"]],
                         [f"zs{index:03d}" for index in range(1, 138)])
        self.assertEqual(sum(row["constructed_source_word_count"] == 1
                             for row in graph["source_keys"]), 110)
        self.assertEqual(sum(row["constructed_source_word_count"] == 2
                             for row in graph["source_keys"]), 27)
        fixed208 = json.loads((ROOT / "见证/运输/area-eight-source-reverse-transport.json").read_bytes())
        fixed_fibers = [(row["source_key_code"], tuple(row["descent_positions"]),
                         tuple(sorted(row["actual_words"])))
                        for row in fixed208["order_thirteen_exact_source_census"]
                        ["source_key_fibers"]]
        self.assertEqual(list(transport.ROUND208_SOURCE_FIBERS), fixed_fibers)
        self.assertEqual((len(fixed_fibers), sum(len(row[2]) for row in fixed_fibers)), (50, 66))
        for edge in graph["incoming_edges"]:
            target, reason = transport.augmented_loss_word(13, edge["source_word"], edge["row"])
            self.assertEqual(reason, "legal")
            self.assertEqual(target, graph["targets"][edge["target_index"]]["word"])

    def test_04_complete_area_seven_census_and_unique_extra_actual_word(self) -> None:
        census = self.result["order_thirteen_exact_source_census"]
        self.assertEqual((census["all_shifted_ballot_paths_at_order"],
                          census["area_seven_path_count"], census["area_seven_different_key_count"],
                          census["area_seven_key_deficit"],
                          census["area_seven_maximum_actual_fiber_size"]),
                         (10400600, 6972, 6548, 424, 4))
        self.assertEqual([(row["fiber_size"], row["key_count"])
                          for row in census["area_seven_fiber_size_histogram"]],
                         [(1, 6141), (2, 391), (3, 15), (4, 1)])
        self.assertEqual((census["source_actual_word_count"],
                          census["source_actual_collision_key_count"],
                          census["source_actual_key_deficit"],
                          census["additional_actual_source_word_count"]), (165, 28, 28, 1))
        self.assertEqual([(row["fiber_size"], row["key_count"])
                          for row in census["source_actual_fiber_size_histogram"]],
                         [(1, 109), (2, 28)])
        self.assertEqual(tuple(census["additional_actual_source_words"]),
                         transport.EXPECTED_ADDITIONAL_ACTUAL_WORDS)
        self.assertFalse(census["additional_actual_source_words_are_incoming_to_sixty_six_targets"])
        sources = {row["source_word"]
                   for row in self.result["order_thirteen_complete_reverse_graph"]["incoming_edges"]}
        for row in census["source_key_fibers"]:
            self.assertTrue(set(row["constructed_source_words"]) <= set(row["actual_words"]))
            for word in row["additional_actual_source_words"]:
                self.assertNotIn(word, sources)
                self.assertTrue(row["additional_words_are_not_sources_of_the_313_edges"])
                for line in range(13):
                    target, _reason = transport.augmented_loss_word(13, word, line)
                    self.assertNotIn(target, {row["word"] for row in
                                              self.result["order_thirteen_complete_reverse_graph"]["targets"]})
            self.assertTrue(row["exact_for_order_thirteen_only"])
        self.assertFalse(census["arbitrary_order_actual_saturation_claimed"])
        self.assertFalse(census["area_seven_arbitrary_order_complete_classification_claimed"])

    def test_05_arbitrary_order_classification_in_all_twenty_one_cells(self) -> None:
        rows = self.result["lifted_reverse_replays"]
        self.assertEqual(len(rows), 21)
        for row in rows:
            m = row["padding_size"]
            self.assertEqual(row["actual_incoming_edge_count"], 313 + 66 * m)
            self.assertEqual(row["distinct_actual_source_word_count"], 164 + 66 * m)
            self.assertEqual(row["distinct_actual_source_key_count"], 137 + 50 * m)
            self.assertEqual((row["core_source_key_count"],
                              row["padding_deletion_source_key_count"]), (137, 50 * m))
            self.assertEqual(len(row["target_ledger"]), 66)
            for ledger, base in zip(row["target_ledger"], transport.EXPECTED_BASE_INDEGREES):
                self.assertEqual((ledger["core_incoming_edge_count"],
                                  ledger["padding_deletion_incoming_edge_count"],
                                  ledger["actual_total_incoming_edge_count"]),
                                 (base, m, base + m))
            self.assertTrue(row["padding_deletion_sources_belong_to_round208_old_source_keys"])
            self.assertTrue(row["complete_actual_reverse_classification_at_this_unit"])
            self.assertTrue(row["all_actual_edges_forward_replayed"])
            self.assertTrue(row["all_six_cross_family_separations_hold"])
            self.assertTrue(row["all_old_batch_symbolic_invariants_replayed"])
            self.assertEqual((row["new_actual_source_key_count"],
                              row["new_actual_representative_count"],
                              row["new_actual_collision_key_lower_bound"],
                              row["new_actual_key_deficit_lower_bound"]), (137, 165, 28, 28))
            self.assertFalse(row["actual_global_fibers_enumerated_at_this_order"])
            self.assertFalse(row["arbitrary_order_saturation_claimed"])
        extra = rows[-1]
        self.assertEqual((extra["order"], tuple(extra["padding_rows"])), (19, (0, 2, 4)))
        self.assertEqual((extra["actual_incoming_edge_count"],
                          extra["distinct_actual_source_word_count"],
                          extra["distinct_actual_source_key_count"]), (511, 362, 287))
        self.assertGreater(extra["round205_same_area_target_signatures_compared"], 0)
        self.assertGreater(extra["round206_same_area_low_row_signatures_compared"], 0)

    def test_06_three_keys_four_candidates_and_complete_suspension(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        symbolic = theorem["symbolic_certificates"]
        candidates = [row for row in symbolic
                      if row["initial_old_output_or_seed_candidates_after_O_C_H14"]]
        self.assertEqual(len(symbolic), 137)
        self.assertEqual(len(candidates), 3)
        self.assertEqual([row["source_key_code"] for row in candidates],
                         ["zs011", "zs021", "zs036"])
        self.assertEqual(sum(len(row["candidate_eliminations"]) for row in candidates), 4)
        self.assertTrue(all(row["all_initial_candidates_eliminated"] for row in symbolic))
        actual = {row["source_key_code"]: tuple(
            row["initial_old_output_or_seed_candidates_after_O_C_H14"]) for row in candidates}
        self.assertEqual(actual, transport.EXPECTED_CANDIDATES)
        for row in candidates:
            for rejection in row["candidate_eliminations"]:
                self.assertTrue(rejection["mandatory_old_offsets_absent_from_new"] or
                                rejection["new_offsets_impossible_for_old"] or
                                rejection["new_fixed_odd_offsets_impossible_for_early_seed"])
                if rejection["family_code"] == "quadruple_output":
                    self.assertEqual(rejection["mandatory_old_offsets_absent_from_new"], [8])
                if rejection["family_code"].startswith("round199_"):
                    self.assertIn(23, rejection["new_fixed_odd_offsets_impossible_for_early_seed"])
                    self.assertEqual(rejection["early_seed_padding_odd_offset_maximum"], 5)
        for row in transport.old_family_invariants():
            self.assertEqual(row["maximum_padding_even_offset"],
                             2 * (13 - row["base_order"]) - 2)
            initial = {2 * j + 1 for j in range(13 - row["base_order"])}
            self.assertTrue(initial <= set(row["normalized_base_signature"]))
        self.assertIn("whole initial odd segment", theorem["complete_normalization"])
        self.assertEqual((self.result["summary"]["candidate_key_count"],
                          self.result["summary"]["candidate_record_count"]), (3, 4))
        normalized = transport.normalize_core_signature(10, (1, 5, 7))
        self.assertEqual(normalized, (1, 3, 5, 7, 11, 13))

    def test_07_six_cross_comparisons_and_early_seed_interface_replays(self) -> None:
        fields = {
            "old_41_source_signatures_compared": 369,
            "round207_same_area_source_signatures_compared": 81,
            "round208_same_area_source_signatures_compared": 1550,
            "round205_same_area_target_signatures_compared": 33,
            "round206_same_area_low_row_signatures_compared": 18,
            "old_output_and_seed_signatures_compared": 2118,
            "round199_200_seed_signatures_compared": 378,
        }
        summary_fields = {
            "old_41_source_signatures_compared": "old_41_source_signatures_compared",
            "round207_same_area_source_signatures_compared": "round207_source_signatures_compared",
            "round208_same_area_source_signatures_compared": "round208_source_signatures_compared",
            "round205_same_area_target_signatures_compared": "round205_target_signatures_compared",
            "round206_same_area_low_row_signatures_compared": "round206_low_row_signatures_compared",
            "old_output_and_seed_signatures_compared": "old_output_and_seed_signatures_compared",
            "round199_200_seed_signatures_compared": "round199_200_seed_signatures_compared",
        }
        for field, expected_total in fields.items():
            self.assertEqual(sum(row[field] for row in self.result["lifted_reverse_replays"]),
                             expected_total)
            self.assertEqual(self.result["summary"][summary_fields[field]], expected_total)
        for n, padding199 in ((13, ((0,), (1,))), (14, ((0,), (1,), (2,)))):
            expected = set()
            for padding in padding199:
                for offset in (1, 3):
                    zero, even = round199.seed_components(n, padding, offset)
                    expected.add(tuple(sorted((set(range(1, 2 * n, 2)) -
                                               {2 * row + 1 for row in zero}) | even)))
            for branch in ("spine", "far"):
                zero, even = round200.seed_components(n, (), branch)
                expected.add(tuple(sorted((set(range(1, 2 * n, 2)) -
                                           {2 * row + 1 for row in zero}) | even)))
            early = {tuple(row["descent_positions"])
                     for row in transport.old_output_and_seed_batches(n, 8)
                     if row["family_code"].startswith(("round199_", "round200_"))}
            self.assertEqual(early, expected)

    def test_08_all_bound_replays_previous_chain_and_strengthened_samples(self) -> None:
        self.assertEqual(len(self.result["improved_lower_bound_replays"]), 64)
        for n in range(1, 41):
            for area in range(1, 25):
                old = previous.improved_lower_bound(n, area)
                old_collision = old["improved_collision_key_lower_bound"]
                old_deficit = old["improved_cardinality_weighted_deficit_lower_bound"]
                current = transport.improved_lower_bound(n, area)
                collision = current["improved_collision_key_lower_bound"]
                deficit = current["improved_cardinality_weighted_deficit_lower_bound"]
                cells = transport.new_source_cell_count(n, area)
                self.assertEqual((collision, deficit),
                                 (old_collision + 28 * cells, old_deficit + 28 * cells))
                expected_cells = (transport.safe_binomial(n - area - 6, area - 7)
                                  if area >= 7 and n >= 2 * area - 1 else 0)
                self.assertEqual(cells, expected_cells)
                self.assertEqual(current["new_actual_source_key_count_lower_bound"], 137 * cells)
                self.assertEqual(current["new_actual_source_path_count_lower_bound"], 165 * cells)
        for row in self.result["lifted_reverse_replays"]:
            self.assertEqual(transport.new_source_cell_count(row["order"], row["source_area"]),
                             len(transport.target_padding_choices(row["order"] - 13,
                                                                  row["padding_size"])))
        def pair(n: int, area: int) -> tuple[int, int]:
            row = transport.improved_lower_bound(n, area)
            return (row["improved_collision_key_lower_bound"],
                    row["improved_cardinality_weighted_deficit_lower_bound"])
        self.assertEqual(pair(13, 7), (41, 44))
        self.assertEqual(pair(14, 7), (52, 56))
        self.assertEqual(pair(15, 8), (65, 74))
        self.assertEqual(pair(13, 9), (38, 70))
        self.assertEqual(pair(13, 10), (18, 43))
        self.assertEqual(pair(14, 10), (22, 54))
        summary = self.result["summary"]
        self.assertEqual(summary["order_thirteen_area_seven_bounds"], [41, 44])
        self.assertEqual(summary["order_fourteen_area_seven_bounds"], [52, 56])
        self.assertEqual(summary["order_fifteen_area_eight_bounds"], [65, 74])
        self.assertEqual(summary["order_thirteen_area_nine_bounds"], [38, 70])
        self.assertEqual(summary["order_thirteen_area_ten_bounds"], [18, 43])
        self.assertEqual(summary["order_fourteen_area_ten_bounds"], [22, 54])

    def test_09_eighteen_high_order_formulas_and_invalid_padding(self) -> None:
        high = self.result["high_order_formula_replays"]
        self.assertEqual(len(high), 18)
        for row in high:
            n, area = row["order"], row["area"]
            cells = transport.new_source_cell_count(n, area)
            self.assertEqual(row["new_source_padding_cell_count"], cells)
            self.assertEqual(row["new_source_collision_key_increment"], 28 * cells)
            self.assertEqual(row["new_source_deficit_increment"], 28 * cells)
            self.assertEqual(row["improved_collision_key_lower_bound"],
                             row["round208_collision_key_lower_bound"] + 28 * cells)
            self.assertEqual(row["improved_cardinality_weighted_deficit_lower_bound"],
                             row["round208_cardinality_weighted_deficit_lower_bound"] + 28 * cells)
            self.assertTrue(row["actual_fibers_are_lower_bounds_not_saturation"])
        self.assertEqual({row["order"] for row in high}, {50, 1000})
        for bad in ((15, (1,)), (16, (0, 1)), (18, (0, 2, 4, 6))):
            with self.subTest(bad_padding=bad), self.assertRaises(Exception):
                transport.lifted_reverse_replay(*bad)
        with self.assertRaises(Exception):
            transport.generalized_word(15, transport.ROUND208_SOURCE_FIBERS[0][2][0], (0, 2))
        with self.assertRaises(Exception):
            transport.new_source_cell_count(True, 7)
        self.assertEqual(transport.new_source_cell_count(13, 6), 0)

    def test_10_overwrite_tamper_verify_and_fresh_write(self) -> None:
        before = hashlib.sha256(WITNESS.read_bytes()).hexdigest()
        done = run_python("-m", "typeb.transport.area_seven_source_reverse_transport", "--verify")
        self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
        self.assertEqual(done.stderr, b"")
        report = json.loads(done.stdout)
        self.assertEqual((report["bytes"], report["sha256"], report["verified"]),
                         (EXPECTED_SIZE, EXPECTED_SHA256, True))
        with tempfile.TemporaryDirectory(prefix="round209-test-") as temporary:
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
            with self.assertRaises(Exception):
                transport.verify_witness(broken)
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)

    def test_11_registry_navigation_log_and_reproduction(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 210)
        self.assertEqual(len(registry["claims"]), 80)
        claims = {row["id"]: row for row in registry["claims"]}
        for number in range(359, 363):
            claim = claims[f"T{number}"]
            self.assertIn("第215", claim["proof"])
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
        self.assertEqual(registry["claims"][-1]["id"], "T366")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        for text in ("第210轮", "300", "380", "35", "36", "87", "92", "204", "222"):
            self.assertIn(text, readme)
        for relative in ("成果02.md", "文档/路线图02.md", "文档/定理/README02.md",
                         "文档/复现02.md", "文档/定理/面积七源纤维逆向输运.md",
                         "思维过程/第209轮-2026-12-09.md"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("209", text)
        for relative in ("成果02.md", "文档/复现02.md", "文档/定理/面积七源纤维逆向输运.md",
                         "思维过程/第209轮-2026-12-09.md"):
            self.assertIn("area-seven-source-reverse-transport.json",
                          (ROOT / relative).read_text(encoding="utf-8"))
        theorem = (ROOT / "文档/定理/面积七源纤维逆向输运.md").read_text(encoding="utf-8")
        for text in ("313", "164", "137", "165", "28", "3个键、4条候选记录",
                     EXPECTED_SHA256):
            self.assertIn(text, theorem)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("T359", index)
        self.assertIn("T362", index)

    def test_12_stop_boundary_and_fixed_old_witness_hashes(self) -> None:
        summary = self.result["summary"]
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["natural_area_partner_excluded"])
        self.assertFalse(summary["actual_individual_second_exponent_identified"])
        self.assertFalse(summary["arbitrary_order_saved_target_proved"])
        self.assertFalse(summary["complete_target_decomposition_constructed"])
        self.assertFalse(summary["original_problem_solved"])
        self.assertFalse(summary["arbitrary_order_137_source_fibers_saturated"])
        self.assertFalse(summary["general_actual_target_saturation_claimed"])
        self.assertFalse(summary["area_seven_arbitrary_order_classification_claimed"])
        self.assertFalse(summary["area_eight_arbitrary_order_classification_claimed"])
        self.assertFalse(summary["area_nine_arbitrary_order_classification_claimed"])
        self.assertFalse(summary["saved_target_coefficients_used"])
        self.assertFalse(summary["solver_used"])
        metadata = self.result["metadata"]
        self.assertFalse(metadata["github_uploaded"])
        self.assertFalse(metadata["update_package_created"])
        self.assertFalse(metadata["next_round_started"])
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        expected = {
            "见证/运输/area-eight-source-reverse-transport.json": ROUND208_SHA256,
            "见证/运输/extra-target-reverse-transport.json": ROUND207_SHA256,
            "见证/运输/low-row-generalized-padding.json": ROUND206_SHA256,
            "见证/运输/other-target-fiber-transport.json": ROUND205_SHA256,
            "见证/运输/sk17-block-pair-fiber.json": ROUND204_SHA256,
            "见证/运输/sextuple-incoming-graph-transport.json": ROUND203_SHA256,
            "见证/运输/residual-sextuple-core-confluence.json": ROUND202_SHA256,
            "见证/运输/multikey-even-gate-confluence.json":
                "ed3a272f31851f762c57437409b23743b7a955841294d9ca253dd985d784bc22",
            "见证/运输/noninert-core-confluence.json":
                "36cb42c49c6b1efc7a575df82c55d45e21faf7a9a33fc120207f054eafe25012",
            "见证/运输/mixed-cardinality-core-confluence.json":
                "fdba20f6bdc3208d2abeffe99c24b11cb1ce277e2faa3d72a5bbe2697bb5057c",
            "主张登记.yaml": "7749a207ea2932e451196b3f84129224e599d7379cb0f77efa16a290489f641b",
            "成果.md": "4c0fa68f7cb61d203c89eb2431b55d6e035c6f22351033cd1d655919a02dd503",
        }
        for relative, digest in expected.items():
            with self.subTest(witness=relative):
                self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), digest)
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), EXPECTED_SHA256)


if __name__ == "__main__":
    unittest.main(verbosity=2)
