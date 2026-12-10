#!/usr/bin/env python3
"""Round 215 focused acceptance for exact double-padding source-fiber saturation."""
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

from typeb.transport import area_three_double_padding_saturation as transport
from typeb.transport import area_three_single_padding_saturation as previous
from typeb.transport import area_three_source_reverse_transport as round213
from typeb.transport import area_five_descent_set_collisions as area_five

WITNESS = ROOT / "见证/运输/area-three-double-padding-saturation.json"
INDEPENDENT = ROOT / "测试/只读面积三源纤维双填充饱和验证.py"
EXPECTED_SIZE = 5805572
EXPECTED_SHA256 = "c7e79000bf9ca85df7f4f117f2b7d88600a7ed045b7e383e2718250b9137c43c"
MAIN_SHA256 = "5e5bd4b1bb7bcc1e2fd2551bca0a8d270bbefc6b120b89f24729b297399db2dd"
INDEPENDENT_SHA256 = "92cd663ef2628f3338b7f6e596f9c268da05b23e5b62e1b866f8f65ec10cce8a"
ROUND214_SHA256 = "7559c528d181ce64a5a518f57acba2d577397bacc0bc1307a72d63c996d9a7a8"
ROUND213_SHA256 = "80959e7f0f79c2231ff26681341693ed36621cd5f352903644db5987b41a9d00"
ROUND194_SHA256 = "7f1e660783fe247841c09dc166429549786678d50b871f0d2f950c05ea1519bd"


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


class Round215DoublePaddingSaturationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_canonical_round_trip_and_complete_rebuild(self) -> None:
        self.assertEqual((len(self.raw), hashlib.sha256(self.raw).hexdigest()),
                         (EXPECTED_SIZE, EXPECTED_SHA256))
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        transport.validate_against_round214()
        rebuilt = transport.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(transport.canonical_bytes(rebuilt), self.raw)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (215, 221))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        self.assertEqual(metadata["round214_witness_sha256"], ROUND214_SHA256)
        self.assertEqual(metadata["round213_witness_sha256"], ROUND213_SHA256)
        self.assertEqual(metadata["round194_witness_sha256"], ROUND194_SHA256)

    def test_02_independent_standard_library_normal_optimized_and_read_only(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积三源纤维双填充饱和验证.py", optimized=optimized)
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
        for text in ("def path_from_partition", "def decode_area_five_signature",
                     "def area_three_record", "def area_five_record",
                     "def expected_collision_specs", "sys.stdout.buffer.write"):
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
        rows = self.result["symbolic_double_padding_certificates"]
        self.assertEqual(len(rows), 155)
        self.assertEqual(collections.Counter(row["lifted_family"] for row in rows),
                         {"five_corners": 147, "two_one_one_one": 8})
        for row in rows:
            self.assertTrue(row["exact_singleton_at_every_order"])
            self.assertEqual(row["double_padding_count"], 2)
            self.assertEqual(row["possible_area_five_collision_kinds"], [])
            if row["lifted_family"] == "five_corners":
                self.assertEqual(row["lifted_parameter_formula"], "(r,s,k+i,k+j,k+h)")
            else:
                self.assertEqual(row["lifted_parameter_formula"], "(k+i,r,s)")
                self.assertEqual(row["heavy_row_minimum"], "n-10")
                self.assertIn("moving pairs force h<=n-12", row["collision_exclusion"])
        exclusions = self.result["symbolic_area_five_collision_exclusions"]
        self.assertEqual({row["collision_kind"] for row in exclusions},
                         {"Q_internal_or_Q_cross_family", "moving_pair",
                          "terminal_sweep", "terminal_exception", "mixed_H_T"})
        theorem = self.result["arbitrary_order_theorem"]
        self.assertIn("n>=17", theorem["range"])
        self.assertIn("m>=3", theorem["scope_boundary"])
        self.assertIn("binomial(n-15,2)", theorem["legal_unit_count"])

    def test_05_twenty_full_strict_inverse_units(self) -> None:
        rows = self.result["full_strict_inverse_replays"]
        self.assertEqual(len(rows), 20)
        self.assertEqual([row["order"] for row in rows],
                         [n for n in range(17, 21)
                          for _F in transport.double_padding_cells(n)])
        for row in rows:
            self.assertEqual((row["padding_size"], row["source_area"]), (2, 5))
            self.assertEqual((row["selected_source_key_count"],
                              row["selected_source_path_count"]), (155, 155))
            self.assertEqual(row["source_family_counts"],
                             {"five_corners": 147, "two_one_one_one": 8})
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
                self.assertTrue(fiber["complete_area_five_decoder_checked"])

    def test_06_nine_high_order_units_and_scope_boundary(self) -> None:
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
        summary = self.result["summary"]
        self.assertTrue(summary["double_padding_arbitrary_order_saturation_proved"])
        self.assertFalse(summary["all_positive_padding_saturation_claimed"])
        self.assertFalse(summary["m_at_least_three_classified"])

    def test_07_cross_unit_low_even_descents_and_global_replay_totals(self) -> None:
        rows = (self.result["full_strict_inverse_replays"] +
                self.result["high_order_formula_replays"])
        self.assertEqual(len(rows), 29)
        self.assertEqual(sum(row["selected_source_key_count"] for row in rows), 4495)
        for n in range(17, 21):
            selected = [row for row in rows
                        if row["order"] == n and row["all_strict_inverses_checked"]]
            signatures = [tuple(fiber["descent_positions"]) for row in selected
                          for fiber in row["fiber_certificates"]]
            self.assertEqual(len(signatures), 155 * transport.double_padding_cell_count(n))
            self.assertEqual(len(set(signatures)), len(signatures))
            self.assertEqual({tuple(row["padding_rows"]) for row in selected},
                             set(transport.double_padding_cells(n)))
        for row in rows:
            F = tuple(row["padding_rows"])
            self.assertEqual(tuple(row["low_even_rows"]), F)
            self.assertEqual(row["low_even_descents"], [2 * F[0] + 2, 2 * F[1] + 2])
            for fiber in row["fiber_certificates"]:
                low = [p for p in fiber["descent_positions"]
                       if p % 2 == 0 and p <= 2 * row["k"]]
                self.assertEqual(low, row["low_even_descents"])

    def test_08_all_99_lower_bounds_remain_exactly_unchanged(self) -> None:
        rows = self.result["unchanged_lower_bound_replays"]
        self.assertEqual(len(rows), 99)
        for row in rows:
            n, area = row["order"], row["area"]
            pair = (row["round215_collision_key_lower_bound"],
                    row["round215_cardinality_weighted_deficit_lower_bound"])
            self.assertEqual(pair, previous.lower_bound_pair(n, area))
            self.assertEqual(pair, transport.lower_bound_pair(n, area))
            self.assertEqual((row["round215_collision_key_increment"],
                              row["round215_deficit_increment"]), (0, 0))
            if area == 5:
                self.assertEqual(row["round213_z"], transport.double_padding_cell_count(n))
                self.assertEqual(row["double_padding_cell_count_at_area_five"],
                                 transport.double_padding_cell_count(n))
        self.assertEqual(transport.lower_bound_pair(13, 5), (12, 12))
        self.assertNotEqual(transport.lower_bound_pair(13, 5), (18, 18))

    def test_09_invalid_inputs_and_all_actual_area_five_collision_separation(self) -> None:
        self.assertEqual([transport.double_padding_cell_count(n) for n in range(13, 23)],
                         [0, 0, 0, 0, 1, 3, 6, 10, 15, 21])
        for n, F in ((16, (0, 2)), (17, (0, 1)), (17, (0, 3)),
                     (20, (-1, 2)), (20, (0, 8))):
            with self.subTest(n=n, F=F), self.assertRaises(Exception):
                transport.mapped_reading(n, F, "adjacent_two_one", (3,))
        with self.assertRaises(Exception):
            transport.double_padding_cells(True)
        with self.assertRaises(Exception):
            transport.mapped_reading(17, (0, 2), "adjacent_two_one", (2,))
        with self.assertRaises(Exception):
            transport.mapped_reading(17, (0, 2), "triple_corner", (0, 1, 13))
        for n in range(17, 21):
            selected_signatures = {
                tuple(fiber["descent_positions"])
                for row in self.result["full_strict_inverse_replays"] if row["order"] == n
                for fiber in row["fiber_certificates"]}
            pairs = area_five.expected_collision_pairs(n, check_strict_inverse=False)
            self.assertEqual(len(pairs), 2 * n - 8)
            self.assertEqual({pair["collision_kind"] for pair in pairs},
                             {"mixed", "moving_pair", "terminal_sweep", "terminal_exception"})
            for pair in pairs:
                signature = tuple(pair["collision_class"]["descent_positions"])
                self.assertNotIn(signature, selected_signatures)
                self.assertEqual(len(pair["collision_class"]["words"]), 2)

    def test_10_overwrite_tamper_verify_and_fresh_write(self) -> None:
        before = hashlib.sha256(WITNESS.read_bytes()).hexdigest()
        done = run_python("-m", "typeb.transport.area_three_double_padding_saturation",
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
        with tempfile.TemporaryDirectory(prefix="round215-test-") as temporary:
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
        self.assertEqual(registry["snapshot"]["through_round"], 216)
        self.assertEqual(len(registry["claims"]), 104)
        claims = {row["id"]: row for row in registry["claims"]}
        for number in range(383, 387):
            claim = claims[f"T{number}"]
            self.assertIn("第221", claim["proof"])
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
        self.assertEqual(registry["claims"][-1]["id"], "T390")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        for text in ("第215轮", "155", "404", "双 padding", "零新增"):
            self.assertIn(text, readme)
        for relative in ("成果02.md", "文档/路线图02.md", "文档/定理/README02.md",
                         "文档/复现02.md", "文档/定理/面积三源纤维双填充饱和.md",
                         "思维过程/第215轮-2026-12-09.md"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("215", text)
        for relative in ("成果02.md", "文档/复现02.md", "文档/定理/面积三源纤维双填充饱和.md",
                         "思维过程/第215轮-2026-12-09.md"):
            self.assertIn("area-three-double-padding-saturation.json",
                          (ROOT / relative).read_text(encoding="utf-8"))
        theorem = (ROOT / "文档/定理/面积三源纤维双填充饱和.md").read_text(encoding="utf-8")
        for text in ("147", "moving_pair", "18／18", EXPECTED_SHA256):
            self.assertIn(text, theorem)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("T383", index)
        self.assertIn("T386", index)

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
            "src/typeb/transport/area_three_double_padding_saturation.py": MAIN_SHA256,
            "测试/只读面积三源纤维双填充饱和验证.py": INDEPENDENT_SHA256,
            "见证/运输/area-three-double-padding-saturation.json": EXPECTED_SHA256,
            "src/typeb/transport/area_three_single_padding_saturation.py":
                "115810ab96cef5c627adc7a6323b09767af3509f86138c5e217b59935ad25023",
            "测试/只读面积三源纤维单填充饱和验证.py":
                "56e9243e7706595f088fe340f016daa77e55b6902c0534c1d1bc87c6af94e7b0",
            "见证/运输/area-three-single-padding-saturation.json": ROUND214_SHA256,
            "见证/运输/area-three-source-reverse-transport.json": ROUND213_SHA256,
            "见证/运输/area-five-descent-set-collisions.json": ROUND194_SHA256,
        }
        for relative, digest in expected.items():
            with self.subTest(path=relative):
                self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(),
                                 digest)


if __name__ == "__main__":
    unittest.main(verbosity=2)
