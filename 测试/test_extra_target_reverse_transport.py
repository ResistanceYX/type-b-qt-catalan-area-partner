#!/usr/bin/env python3
"""Round 207 focused acceptance for extra-target reverse transport and 35/60 bounds."""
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

from typeb.transport import extra_target_reverse_transport as transport
from typeb.transport import low_row_generalized_padding as previous
from typeb.transport import other_target_fiber_transport as target205
from typeb.transport import sextuple_incoming_graph_transport as incoming

WITNESS = ROOT / "见证/运输/extra-target-reverse-transport.json"
INDEPENDENT = ROOT / "测试/只读额外目标逆向输运验证.py"
EXPECTED_SIZE = 122862
EXPECTED_SHA256 = "ddc8a7c8e762f08da08b6a1aaad398e15cd7a32b5db29bccb5e92c1be1dcbda5"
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


class Round207ExtraTargetReverseTransportTests(unittest.TestCase):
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
        self.assertEqual((metadata["round"], metadata["section"]), (207, 213))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)

    def test_02_independent_standard_library_normal_optimized_and_read_only(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读额外目标逆向输运验证.py", optimized=optimized)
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

    def test_03_twelve_edges_ten_keys_and_only_one_old_source(self) -> None:
        graph = self.result["order_thirteen_complete_reverse_graph"]
        self.assertEqual((graph["incoming_edge_count"], graph["distinct_source_word_count"],
                          graph["distinct_source_key_count"], graph["new_source_key_count"],
                          graph["new_constructed_source_word_count"]), (12, 12, 10, 9, 11))
        self.assertEqual(graph["incoming_edges_per_target"], [4, 4, 4])
        self.assertEqual([[row["row"] for row in graph["incoming_edges"] if row["target_index"] == i]
                          for i in range(3)], [[2, 6, 10, 11], [2, 6, 8, 10], [2, 3, 8, 10]])
        self.assertEqual(graph["old_source_key_codes"], ["sk08"])
        self.assertEqual(sum(row["old_source_key_code"] == "sk08"
                             for row in graph["incoming_edges"]), 1)
        self.assertEqual(tuple(tuple(row["descent_positions"]) for row in graph["new_source_keys"]),
                         transport.EXPECTED_NEW_SOURCE_SIGNATURES)
        self.assertEqual([row["constructed_source_word_count"] for row in graph["new_source_keys"]],
                         [2, 1, 1, 2, 1, 1, 1, 1, 1])
        self.assertEqual((graph["new_constructed_collision_key_count"],
                          graph["new_constructed_key_deficit"]), (2, 2))
        old41 = {row["source_key_code"]: tuple(row["descent_positions"])
                 for row in target205.other_source_keys_41()}
        self.assertEqual(dict(transport.OLD_SOURCE_KEYS_41), old41)
        self.assertEqual(transport.old_family_invariants(), incoming.old_family_invariants())
        for edge in graph["incoming_edges"]:
            target, reason = transport.augmented_loss_word(13, edge["source_word"], edge["row"])
            self.assertEqual(reason, "legal")
            self.assertEqual(target, graph["targets"][edge["target_index"]]["word"])

    def test_04_complete_area_nine_census_and_four_extra_actual_sources(self) -> None:
        census = self.result["order_thirteen_exact_new_source_census"]
        self.assertEqual((census["all_shifted_ballot_paths_at_order"],
                          census["area_nine_path_count"], census["area_nine_different_key_count"],
                          census["area_nine_key_deficit"],
                          census["area_nine_maximum_actual_fiber_size"]),
                         (10400600, 17025, 14669, 2356, 5))
        self.assertEqual([(row["fiber_size"], row["key_count"])
                          for row in census["area_nine_fiber_size_histogram"]],
                         [(1, 12621), (2, 1784), (3, 226), (4, 32), (5, 6)])
        fibers = census["new_source_key_fibers"]
        self.assertEqual([row["actual_global_fiber_size"] for row in fibers],
                         [2, 1, 1, 2, 2, 1, 2, 2, 2])
        self.assertEqual((census["new_source_actual_word_count"],
                          census["new_source_actual_collision_key_count"],
                          census["new_source_actual_key_deficit"],
                          census["additional_actual_source_word_count"]), (15, 6, 6, 4))
        actual_extra = {row["source_key_code"]: tuple(row["additional_actual_source_words"])
                        for row in fibers if row["additional_actual_source_words"]}
        self.assertEqual(actual_extra, transport.EXPECTED_EXTRA_ACTUAL_SOURCE_WORDS)
        sources = {row["source_word"]
                   for row in self.result["order_thirteen_complete_reverse_graph"]["incoming_edges"]}
        for row in fibers:
            self.assertTrue(set(row["constructed_source_words"]) <= set(row["actual_words"]))
            for word in row["additional_actual_source_words"]:
                self.assertNotIn(word, sources)
                self.assertTrue(row["additional_words_are_not_sources_of_the_twelve_edges"])
            self.assertTrue(row["exact_for_order_thirteen_only"])
        self.assertFalse(census["arbitrary_order_actual_saturation_claimed"])

    def test_05_arbitrary_order_incoming_classification_in_all_twenty_cells(self) -> None:
        rows = self.result["lifted_reverse_replays"]
        self.assertEqual(len(rows), 20)
        for row in rows:
            m = row["padding_size"]
            self.assertEqual(row["actual_incoming_edge_count"], 12 + 3 * m)
            self.assertEqual(row["distinct_actual_source_word_count"], 12 + 3 * m)
            self.assertEqual(row["distinct_actual_source_key_count"], 10 + 2 * m)
            self.assertEqual((row["core_source_key_count"],
                              row["padding_deletion_source_key_count"]), (10, 2 * m))
            self.assertEqual([(x["core_incoming_edge_count"],
                               x["padding_deletion_incoming_edge_count"],
                               x["actual_total_incoming_edge_count"])
                              for x in row["target_ledger"]], [(4, m, 4 + m)] * 3)
            self.assertTrue(row["padding_deletion_sources_belong_to_round205_old_target_keys"])
            self.assertTrue(row["complete_actual_reverse_classification_at_this_unit"])
            self.assertTrue(row["all_actual_edges_forward_replayed"])
            self.assertEqual((row["new_actual_source_key_count"],
                              row["new_actual_representative_count"],
                              row["new_actual_collision_key_lower_bound"],
                              row["new_actual_key_deficit_lower_bound"]), (9, 15, 6, 6))
            self.assertFalse(row["actual_global_fibers_enumerated_at_this_order"])
            self.assertFalse(row["arbitrary_order_saturation_claimed"])
        base = transport.lifted_reverse_replay(13, ())
        high = transport.lifted_reverse_replay(18, (0, 2))
        self.assertEqual((base["actual_incoming_edge_count"], base["distinct_actual_source_key_count"]),
                         (12, 10))
        self.assertEqual((high["actual_incoming_edge_count"], high["distinct_actual_source_key_count"]),
                         (18, 14))

    def test_06_symbolic_tail_certificates_and_candidate_count_correction(self) -> None:
        certificates = self.result["arbitrary_order_theorem"]["symbolic_certificates"]
        self.assertEqual(len(certificates), 9)
        candidates = {row["source_key_code"]: row["initial_old_output_or_seed_candidates_after_O_C_H14"]
                      for row in certificates
                      if row["initial_old_output_or_seed_candidates_after_O_C_H14"]}
        self.assertEqual(candidates, {"xs01": ["three_heavy_output", "three_heavy_far_seed"],
                                      "xs02": ["three_heavy_near_seed"]})
        self.assertEqual(sum(map(len, candidates.values())), 3)
        for row in certificates:
            self.assertTrue(row["distinct_from_all_41_old_source_base_tails"])
            self.assertTrue(row["distinct_from_all_33_round205_target_base_tails"])
            self.assertTrue(row["distinct_from_all_3_round206_low_row_base_tails"])
            self.assertTrue(row["all_initial_candidates_eliminated"])
            for elimination in row["candidate_eliminations"]:
                if elimination["family_code"] == "three_heavy_output":
                    self.assertEqual((elimination["new_H2"], elimination["old_H2"]), ([], [6]))
                else:
                    self.assertNotEqual(elimination["new_base_tail_above_3"],
                                        elimination["old_base_tail_above_3"])
        tails = [tuple(row["base_tail_above_3"]) for row in certificates]
        self.assertEqual(len(set(tails)), 9)

    def test_07_cross_family_totals_and_direct_old_interface_reconstruction(self) -> None:
        summary = self.result["summary"]
        self.assertEqual((summary["lifted_actual_incoming_edge_count"],
                          summary["lifted_explicit_source_key_count"],
                          summary["lifted_new_actual_representative_count"]), (294, 236, 300))
        self.assertEqual((summary["old_41_source_signatures_compared"],
                          summary["round205_target_signatures_compared"],
                          summary["round206_low_row_signatures_compared"],
                          summary["old_output_and_seed_signatures_compared"]),
                         (1886, 825, 228, 782))
        for n, area in ((13, 9), (13, 10), (16, 10), (18, 11), (18, 12)):
            actual = transport.old_output_and_seed_signatures(n, area)
            expected = {tuple(row["descent_positions"])
                        for row in incoming.old_constructed_key_batches(n, area, True)}
            self.assertEqual(actual, expected, (n, area))
        for k, m in ((0, 0), (3, 0), (3, 1), (5, 2), (7, 3)):
            self.assertEqual(transport.reachable_low_row_G(k, m),
                             [row["G"] for row in previous.reachable_units(k, m)])

    def test_08_35_60_bounds_and_unchanged_17_39_2N_4N_terms(self) -> None:
        for n in range(1, 41):
            for area in range(1, 25):
                row = transport.improved_lower_bound(n, area)
                old = previous.improved_lower_bound(n, area)
                w = row["w"]
                self.assertEqual(row["round206_collision_key_lower_bound"],
                                 old["improved_collision_key_lower_bound"])
                self.assertEqual(row["round206_cardinality_weighted_deficit_lower_bound"],
                                 old["improved_cardinality_weighted_deficit_lower_bound"])
                self.assertEqual(row["improved_collision_key_lower_bound"],
                                 old["improved_collision_key_lower_bound"] + 6 * w)
                self.assertEqual(row["improved_cardinality_weighted_deficit_lower_bound"],
                                 old["improved_cardinality_weighted_deficit_lower_bound"] + 6 * w)
                self.assertEqual((row["new_actual_source_key_count_lower_bound"],
                                  row["new_actual_source_path_count_lower_bound"]), (9 * w, 15 * w))
                self.assertEqual(row["source_v_next_coefficients_after"], [35, 60])
                self.assertEqual(row["v_coefficients_unchanged"], [17, 39])
                self.assertEqual(row["generalized_N_coefficients_unchanged"], [2, 4])
        for n, area, expected in ((13, 9, (38, 70)), (13, 10, (18, 43)),
                                  (14, 10, (22, 54))):
            row = transport.improved_lower_bound(n, area)
            self.assertEqual((row["improved_collision_key_lower_bound"],
                              row["improved_cardinality_weighted_deficit_lower_bound"]), expected)

    def test_09_formula_domain_high_order_and_invalid_padding_rejection(self) -> None:
        self.assertEqual(len(self.result["improved_lower_bound_replays"]), 62)
        self.assertEqual(len(self.result["high_order_formula_replays"]), 14)
        for row in self.result["high_order_formula_replays"]:
            self.assertEqual(row["improved_collision_key_lower_bound"],
                             row["round206_collision_key_lower_bound"] + 6 * row["w"])
            self.assertEqual(row["improved_cardinality_weighted_deficit_lower_bound"],
                             row["round206_cardinality_weighted_deficit_lower_bound"] + 6 * row["w"])
        with self.assertRaises(transport.VerificationError):
            transport.lifted_reverse_replay(15, (1,))
        with self.assertRaises(transport.VerificationError):
            transport.generalized_word(15, transport.EXTRA_TARGET_SPECS[0][2], (0, 2))
        with self.assertRaises(transport.VerificationError):
            transport.improved_lower_bound(True, 9)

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
                         (300, 72, 372, 208))
        raw = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(raw["snapshot"]["through_round"], 208)
        claims = {claim["id"]: claim for claim in raw["claims"]}
        self.assertEqual([claim["id"] for claim in raw["claims"][-8:-4]],
                         ["T351", "T352", "T353", "T354"])
        for identifier in ("T351", "T352", "T353", "T354"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertFalse(claims[identifier]["conditional_target"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "成果02.md").read_text(encoding="utf-8")
        roadmap = (ROOT / "文档/路线图02.md").read_text(encoding="utf-8")
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "文档/复现02.md").read_text(encoding="utf-8")
        theorem = (ROOT / "文档/定理/额外目标逆向输运.md").read_text(encoding="utf-8")
        log = (ROOT / "思维过程/第207轮-2026-12-09.md").read_text(encoding="utf-8")
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn("当前正式成果到第208轮", readme)
        self.assertIn("extra-target-reverse-transport.json", outcomes)
        self.assertIn(EXPECTED_SHA256, outcomes)
        self.assertIn("T351—T354", outcomes)
        self.assertIn("两卷合计372条", outcomes)
        self.assertIn("当前全局路线裁决（第208轮）", roadmap)
        self.assertIn("不自动开始第208轮", roadmap)
        self.assertIn("| 213 |", index)
        self.assertIn("第207轮-2026-12-09.md", index)
        self.assertIn("第207轮聚焦验收记录", reproduction)
        self.assertIn(EXPECTED_SHA256, reproduction)
        self.assertIn("test_extra_target_reverse_transport.py", quick)
        self.assertIn("只读额外目标逆向输运验证.py", quick)
        for text in ("213.1", "213.2", "213.3", "213.4", "35v_{a+1}",
                     "60v_{a+1}", "38", "70", "不自动开始第208轮"):
            self.assertIn(text, theorem)
        self.assertIn("开始第207轮", log)
        self.assertIn(EXPECTED_SHA256, log)

    def test_12_summary_boundaries_and_old_fixed_hashes(self) -> None:
        summary = self.result["summary"]
        self.assertTrue(summary["extra_three_all_single_step_incoming_sources_classified_arbitrary_order"])
        self.assertTrue(summary["order_thirteen_nine_new_source_fibers_completely_enumerated"])
        for field in ("arbitrary_order_nine_new_source_fibers_saturated",
                      "general_actual_target_saturation_claimed",
                      "area_nine_arbitrary_order_classification_claimed",
                      "area_ten_arbitrary_order_classification_claimed",
                      "saved_target_coefficients_used", "solver_used",
                      "natural_area_partner_constructed", "natural_area_partner_excluded",
                      "actual_individual_second_exponent_identified",
                      "arbitrary_order_saved_target_proved",
                      "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(summary[field], field)
        expected = {
            "见证/运输/low-row-generalized-padding.json": ROUND206_SHA256,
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
