#!/usr/bin/env python3
"""Round 216 focused acceptance for exact triple-padding source-fiber saturation."""
from __future__ import annotations

import ast
import collections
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

from typeb.transport import area_three_triple_padding_saturation as transport
from typeb.transport import area_three_double_padding_saturation as previous
from typeb.transport import area_three_source_reverse_transport as round213
from typeb.transport import area_six_descent_set_collisions as area_six

WITNESS = ROOT / "见证/运输/area-three-triple-padding-saturation.json"
INDEPENDENT = ROOT / "测试/只读面积三源纤维三填充饱和验证.py"
EXPECTED_SIZE = 7116795
EXPECTED_SHA256 = "ea10bc6c48e451a6b904886da1c0efdd118de769416c7a8135c4a39d89d24c0f"
MAIN_SHA256 = "7f2d15a41050ef82833c8ae5f0d5255d9f12a2e950b07ce7f83aee39fe2a6261"
INDEPENDENT_SHA256 = "02d2e0560b14c722b7292dbed25ea650771092137b7e191e37d743c4344ebb24"
ROUND215_SHA256 = "c7e79000bf9ca85df7f4f117f2b7d88600a7ed045b7e383e2718250b9137c43c"
ROUND213_SHA256 = "80959e7f0f79c2231ff26681341693ed36621cd5f352903644db5987b41a9d00"
ROUND196_SHA256 = "1f61479f28e024384e25d46364dbc8b620a6d3f9e3a012787fbb25d56d61be6b"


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


class Round216TriplePaddingSaturationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_canonical_round_trip_and_complete_rebuild(self) -> None:
        self.assertEqual((len(self.raw), hashlib.sha256(self.raw).hexdigest()),
                         (EXPECTED_SIZE, EXPECTED_SHA256))
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        transport.validate_against_round215()
        rebuilt = transport.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(transport.canonical_bytes(rebuilt), self.raw)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (216, 222))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        self.assertEqual(metadata["round215_witness_sha256"], ROUND215_SHA256)
        self.assertEqual(metadata["round213_witness_sha256"], ROUND213_SHA256)
        self.assertEqual(metadata["round196_witness_sha256"], ROUND196_SHA256)

    def test_02_independent_standard_library_normal_optimized_and_read_only(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积三源纤维三填充饱和验证.py", optimized=optimized)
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
        for text in ("def path_from_partition", "def decode_area_six_signature_slow",
                     "def decode_area_six_signature", "def area_three_record",
                     "def area_six_record", "def unique_triple_readings",
                     "sys.stdout.buffer.write"):
            self.assertIn(text, source)

    def test_03_fixed_155_base_inputs_match_round213(self) -> None:
        base = self.result["order_thirteen_fixed_base_census"]
        self.assertEqual((base["source_key_count"], base["source_path_count"]), (155, 155))
        self.assertEqual(base["source_family_counts"],
                         {"triple_corner": 147, "adjacent_two_one": 8})
        self.assertTrue(base["fixed_input_used"])
        self.assertTrue(base["complete_area_three_decoder_checked"])
        graph = round213.base_reverse_graph()
        expected = []
        for row in graph["source_keys"]:
            family, parameters = round213.decode_area_three_signature(
                13, row["descent_positions"])
            expected.append((row["source_key_code"], family, tuple(parameters),
                             tuple(row["descent_positions"]),
                             row["constructed_source_words"][0]))
        self.assertEqual(list(transport.BASE_INPUT), expected)
        self.assertEqual(list(transport.BASE_INPUT), list(previous.BASE_INPUT))
        self.assertEqual([row["source_key_code"] for row in base["source_keys"]],
                         [f"ts{index:03d}" for index in range(1, 156)])
        self.assertTrue(all(row["base_fiber_size"] == 1 for row in base["source_keys"]))

    def test_04_symbolic_Q_H_formulas_and_exhaustive_collision_exclusions(self) -> None:
        rows = self.result["symbolic_triple_padding_certificates"]
        self.assertEqual(len(rows), 155)
        self.assertEqual(collections.Counter(row["lifted_family"] for row in rows),
                         {"six_corners": 147, "two_one_three_singles": 8})
        for row in rows:
            self.assertTrue(row["exact_singleton_at_every_order"])
            self.assertEqual(row["triple_padding_count"], 3)
            self.assertEqual(row["possible_area_six_collision_kinds"], [])
            if row["lifted_family"] == "six_corners":
                self.assertEqual(row["lifted_parameter_formula"], "(r,s,t,k+i,k+j,k+h)")
            else:
                self.assertEqual(row["lifted_parameter_formula"], "(k+i,r,s,t)")
                self.assertEqual(row["heavy_row_minimum"], "n-10")
                self.assertIn("H1/H3", row["collision_exclusion"])
        exclusions = self.result["symbolic_area_six_collision_exclusions"]
        self.assertEqual({row["collision_kind"] for row in exclusions},
                         {"Q_internal_or_Q_cross_family", "H_non_T_cross_family",
                          "H1_immediate_continuation", "H2_terminal_second_block",
                          "H3_chain_immediate_continuation", "H4_chain_terminal_absorption",
                          "H5_third_single_terminal_trigger", "unique_HHH_nonbinary",
                          "HT_terminal_bridge", "HT_terminal_sweep"})
        theorem = self.result["arbitrary_order_theorem"]
        self.assertIn("n>=19", theorem["range"])
        self.assertIn("m>=4", theorem["scope_boundary"])
        self.assertIn("binomial(n-16,3)", theorem["legal_unit_count"])
        self.assertIn("n-17", theorem["low_heavy_alternative"])
        self.assertIn("n-9", theorem["high_single_alternative"])

    def test_05_thirty_five_full_strict_inverse_units(self) -> None:
        rows = self.result["full_strict_inverse_replays"]
        self.assertEqual(len(rows), 35)
        self.assertEqual([row["order"] for row in rows],
                         [n for n in range(19, 23)
                          for _F in transport.triple_padding_cells(n)])
        self.assertEqual(sum(row["selected_source_key_count"] for row in rows), 5425)
        for row in rows:
            self.assertEqual((row["padding_size"], row["source_area"]), (3, 6))
            self.assertEqual((row["selected_source_key_count"],
                              row["selected_source_path_count"]), (155, 155))
            self.assertEqual(row["source_family_counts"],
                             {"six_corners": 147, "two_one_three_singles": 8})
            self.assertEqual((row["actual_collision_key_count"], row["actual_key_deficit"],
                              row["additional_actual_source_word_count"]), (0, 0, 0))
            self.assertTrue(row["all_155_fibers_exact_singletons"])
            self.assertTrue(row["all_strict_inverses_checked"])
            self.assertTrue(row["inherited_ten_family_separation_from_round213"])
            self.assertEqual(len(row["fiber_certificates"]), 155)
            for fiber in row["fiber_certificates"]:
                self.assertEqual(fiber["actual_global_fiber_size"], 1)
                self.assertEqual(fiber["additional_actual_source_words"], [])
                self.assertTrue(fiber["strict_inverse_checked"])
                self.assertTrue(fiber["complete_area_six_decoder_checked"])

    def test_06_nine_high_order_units_without_materializing_all_cells(self) -> None:
        rows = self.result["high_order_formula_replays"]
        self.assertEqual(len(rows), 9)
        self.assertEqual({row["order"] for row in rows}, {50, 100, 1000})
        self.assertEqual(sum(row["selected_source_key_count"] for row in rows), 1395)
        for row in rows:
            self.assertFalse(row["all_strict_inverses_checked"])
            self.assertTrue(row["all_155_fibers_exact_singletons"])
            self.assertEqual(row["additional_actual_source_word_count"], 0)
            self.assertEqual(len(row["fiber_certificates"]), 155)
            self.assertTrue(all(not fiber["strict_inverse_checked"]
                                for fiber in row["fiber_certificates"]))
        with mock.patch.object(transport, "triple_padding_cells",
                               side_effect=AssertionError("must not materialize high-order cells")):
            self.assertEqual(transport.high_order_replays(), rows)
        self.assertEqual(transport.triple_padding_cell_count(1000), 158310184)
        summary = self.result["summary"]
        self.assertTrue(summary["triple_padding_arbitrary_order_saturation_proved"])
        self.assertFalse(summary["all_positive_padding_saturation_claimed"])
        self.assertFalse(summary["m_at_least_four_classified"])

    def test_07_cross_unit_low_even_descents_and_global_replay_totals(self) -> None:
        rows = (self.result["full_strict_inverse_replays"] +
                self.result["high_order_formula_replays"])
        self.assertEqual(len(rows), 44)
        self.assertEqual(sum(row["selected_source_key_count"] for row in rows), 6820)
        for n in range(19, 23):
            selected = [row for row in rows
                        if row["order"] == n and row["all_strict_inverses_checked"]]
            signatures = [tuple(fiber["descent_positions"]) for row in selected
                          for fiber in row["fiber_certificates"]]
            self.assertEqual(len(signatures), 155 * transport.triple_padding_cell_count(n))
            self.assertEqual(len(set(signatures)), len(signatures))
            self.assertEqual({tuple(row["padding_rows"]) for row in selected},
                             set(transport.triple_padding_cells(n)))
        for row in rows:
            F = tuple(row["padding_rows"])
            self.assertEqual(tuple(row["low_even_rows"]), F)
            self.assertEqual(row["low_even_descents"], [2 * row + 2 for row in F])
            for fiber in row["fiber_certificates"]:
                low = [p for p in fiber["descent_positions"]
                       if p % 2 == 0 and p <= 2 * row["k"]]
                self.assertEqual(low, row["low_even_descents"])

    def test_08_all_99_lower_bounds_remain_exactly_unchanged(self) -> None:
        rows = self.result["unchanged_lower_bound_replays"]
        self.assertEqual(len(rows), 99)
        for row in rows:
            n, area = row["order"], row["area"]
            pair = (row["round216_collision_key_lower_bound"],
                    row["round216_cardinality_weighted_deficit_lower_bound"])
            self.assertEqual(pair, previous.lower_bound_pair(n, area))
            self.assertEqual(pair, transport.lower_bound_pair(n, area))
            self.assertEqual((row["round216_collision_key_increment"],
                              row["round216_deficit_increment"]), (0, 0))
            if area == 6:
                self.assertEqual(row["round213_z"], transport.triple_padding_cell_count(n))
                self.assertEqual(row["triple_padding_cell_count_at_area_six"],
                                 transport.triple_padding_cell_count(n))
        self.assertEqual(transport.lower_bound_pair(13, 5), (12, 12))
        self.assertNotEqual(transport.lower_bound_pair(13, 5), (18, 18))

    def test_09_invalid_inputs_unranking_and_all_area_six_collision_separation(self) -> None:
        self.assertEqual([transport.triple_padding_cell_count(n) for n in range(17, 25)],
                         [0, 0, 1, 4, 10, 20, 35, 56])
        for n in range(19, 24):
            cells = transport.triple_padding_cells(n)
            self.assertEqual(cells, tuple(transport.triple_padding_cell_by_index(n, i)
                                          for i in range(len(cells))))
        for n, F in ((18, (0, 2, 4)), (19, (0, 1, 3)), (19, (0, 2, 5)),
                     (20, (-1, 2, 4)), (20, (0, 2, 6)), (20, [0, 2, 4])):
            with self.subTest(n=n, F=F), self.assertRaises(Exception):
                transport.mapped_reading(n, F, "adjacent_two_one", (3,))
        with self.assertRaises(Exception):
            transport.triple_padding_cells(True)
        with self.assertRaises(Exception):
            transport.triple_padding_cell_by_index(19, 1)
        with self.assertRaises(Exception):
            transport.mapped_reading(19, (0, 2, 4), "adjacent_two_one", (2,))
        with self.assertRaises(Exception):
            transport.mapped_reading(19, (0, 2, 4), "triple_corner", (0, 1, 13))
        for n in range(19, 23):
            selected_signatures = {
                tuple(fiber["descent_positions"])
                for row in self.result["full_strict_inverse_replays"] if row["order"] == n
                for fiber in row["fiber_certificates"]}
            pairs = area_six.expected_binary_pairs(n, check_strict_inverse=False)
            triples = area_six.base.expected_nonbinary_collision_classes(n)
            self.assertEqual(len(pairs), area_six.area_six_binary_collision_class_count(n))
            self.assertEqual(len(triples), 1)
            for pair in pairs:
                signature = pair["first"]["descent_positions"]
                self.assertEqual(transport.decode_area_six_signature(n, signature),
                                 transport.decode_area_six_signature_slow(n, signature))
                self.assertNotIn(tuple(signature), selected_signatures)
                self.assertEqual(pair["collision_class"]["fiber_size"], 2)
            for collision in triples:
                signature = collision["descent_positions"]
                self.assertEqual(transport.decode_area_six_signature(n, signature),
                                 transport.decode_area_six_signature_slow(n, signature))
                self.assertNotIn(tuple(signature), selected_signatures)
                self.assertEqual(collision["fiber_size"], 3)

    def test_10_overwrite_tamper_verify_and_fresh_write(self) -> None:
        before = hashlib.sha256(WITNESS.read_bytes()).hexdigest()
        done = run_python("-m", "typeb.transport.area_three_triple_padding_saturation",
                          "--verify")
        self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
        self.assertEqual(done.stderr, b"")
        report = json.loads(done.stdout)
        self.assertEqual((report["bytes"], report["sha256"], report["verified"]),
                         (EXPECTED_SIZE, EXPECTED_SHA256, True))
        with mock.patch.object(transport, "build_analysis", return_value=self.result):
            with self.assertRaises(Exception):
                transport.main(["--write-new"])
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)
        with tempfile.TemporaryDirectory(prefix="round216-test-") as temporary:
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
            tampered["summary"]["actual_collision_keys_per_unit"] = 1
            broken = root / "broken.json"
            broken.write_bytes(transport.canonical_bytes(tampered))
            with mock.patch.object(transport, "build_analysis", return_value=self.result):
                with self.assertRaises(Exception):
                    transport.verify_witness(broken)
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)

    def test_11_registry_navigation_log_and_reproduction(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 217)
        self.assertEqual(len(registry["claims"]), 108)
        claims = {row["id"]: row for row in registry["claims"]}
        for number in range(387, 391):
            claim = claims[f"T{number}"]
            self.assertIn("第222", claim["proof"])
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
        self.assertEqual(registry["claims"][-1]["id"], "T394")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        for text in ("第216轮", "155", "408", "三 padding", "零新增"):
            self.assertIn(text, readme)
        for relative in ("成果02.md", "文档/路线图02.md", "文档/定理/README02.md",
                         "文档/复现02.md", "文档/定理/面积三源纤维三填充饱和.md",
                         "思维过程/第216轮-2026-12-09.md"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("216", text)
        for relative in ("成果02.md", "文档/复现02.md", "文档/定理/面积三源纤维三填充饱和.md",
                         "思维过程/第216轮-2026-12-09.md"):
            self.assertIn("area-three-triple-padding-saturation.json",
                          (ROOT / relative).read_text(encoding="utf-8"))
        theorem = (ROOT / "文档/定理/面积三源纤维三填充饱和.md").read_text(encoding="utf-8")
        for text in ("147", "H1", "18／18", EXPECTED_SHA256):
            self.assertIn(text, theorem)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("T387", index)
        self.assertIn("T390", index)

    def test_12_stop_boundary_and_frozen_file_identities(self) -> None:
        summary = self.result["summary"]
        self.assertFalse(summary["natural_area_partner_constructed"])
        self.assertFalse(summary["actual_individual_second_exponent_constructed"])
        self.assertFalse(summary["arbitrary_order_actual_saved_target_constructed"])
        self.assertFalse(summary["complete_target_decomposition_constructed"])
        self.assertFalse(summary["original_problem_solved"])
        self.assertFalse(summary["lower_bound_formula_changed"])
        metadata = self.result["metadata"]
        self.assertFalse(metadata["github_uploaded"])
        self.assertFalse(metadata["update_package_created"])
        self.assertFalse(metadata["next_round_started"])
        expected = {
            "src/typeb/transport/area_three_triple_padding_saturation.py": MAIN_SHA256,
            "测试/只读面积三源纤维三填充饱和验证.py": INDEPENDENT_SHA256,
            "见证/运输/area-three-triple-padding-saturation.json": EXPECTED_SHA256,
            "src/typeb/transport/area_three_double_padding_saturation.py":
                "5e5bd4b1bb7bcc1e2fd2551bca0a8d270bbefc6b120b89f24729b297399db2dd",
            "测试/只读面积三源纤维双填充饱和验证.py":
                "92cd663ef2628f3338b7f6e596f9c268da05b23e5b62e1b866f8f65ec10cce8a",
            "见证/运输/area-three-double-padding-saturation.json": ROUND215_SHA256,
            "见证/运输/area-three-source-reverse-transport.json": ROUND213_SHA256,
            "见证/运输/area-six-descent-set-collisions.json": ROUND196_SHA256,
        }
        for relative, digest in expected.items():
            with self.subTest(path=relative):
                self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(),
                                 digest)


if __name__ == "__main__":
    unittest.main(verbosity=2)
