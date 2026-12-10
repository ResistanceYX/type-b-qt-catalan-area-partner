#!/usr/bin/env python3
"""Round 214 focused acceptance for exact single-padding source-fiber saturation."""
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

from typeb.transport import area_three_single_padding_saturation as transport
from typeb.transport import area_three_source_reverse_transport as previous
from typeb.transport import area_four_descent_set_collisions as area_four

WITNESS = ROOT / "见证/运输/area-three-single-padding-saturation.json"
INDEPENDENT = ROOT / "测试/只读面积三源纤维单填充饱和验证.py"
EXPECTED_SIZE = 5869955
EXPECTED_SHA256 = "7559c528d181ce64a5a518f57acba2d577397bacc0bc1307a72d63c996d9a7a8"
MAIN_SHA256 = "115810ab96cef5c627adc7a6323b09767af3509f86138c5e217b59935ad25023"
INDEPENDENT_SHA256 = "56e9243e7706595f088fe340f016daa77e55b6902c0534c1d1bc87c6af94e7b0"
ROUND213_SHA256 = "80959e7f0f79c2231ff26681341693ed36621cd5f352903644db5987b41a9d00"
ROUND193_SHA256 = "5d6e63a8859535fc282c4791ef86839507ec107b4ae8154f2064bf462f341a46"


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


class Round214SinglePaddingSaturationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_canonical_round_trip_and_complete_rebuild(self) -> None:
        self.assertEqual((len(self.raw), hashlib.sha256(self.raw).hexdigest()),
                         (EXPECTED_SIZE, EXPECTED_SHA256))
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        transport.validate_against_round213()
        rebuilt = transport.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(transport.canonical_bytes(rebuilt), self.raw)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (214, 220))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        self.assertEqual(metadata["round213_witness_sha256"], ROUND213_SHA256)
        self.assertEqual(metadata["round193_witness_sha256"], ROUND193_SHA256)

    def test_02_independent_standard_library_normal_optimized_and_read_only(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积三源纤维单填充饱和验证.py", optimized=optimized)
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
        for text in ("def path_from_partition", "def decode_area_four_signature",
                     "def area_three_record", "def area_four_record",
                     "sys.stdout.buffer.write"):
            self.assertIn(text, source)

    def test_03_fixed_155_base_inputs_match_round213(self) -> None:
        base = self.result["order_thirteen_fixed_base_census"]
        self.assertEqual((base["source_key_count"], base["source_path_count"]), (155, 155))
        self.assertEqual(base["source_family_counts"],
                         {"triple_corner": 147, "adjacent_two_one": 8})
        self.assertTrue(base["fixed_literal_input_used"])
        self.assertTrue(base["complete_area_three_decoder_checked"])
        graph = previous.base_reverse_graph()
        expected = []
        for row in graph["source_keys"]:
            family, parameters = previous.decode_area_three_signature(13, row["descent_positions"])
            expected.append((row["source_key_code"], family, tuple(parameters),
                             tuple(row["descent_positions"]), row["constructed_source_words"][0]))
        self.assertEqual(list(transport.BASE_INPUT), expected)
        self.assertEqual([row["source_key_code"] for row in base["source_keys"]],
                         [f"ts{index:03d}" for index in range(1, 156)])
        self.assertTrue(all(row["base_fiber_size"] == 1 for row in base["source_keys"]))

    def test_04_symbolic_Q_and_B_formulas_exclude_unique_collision(self) -> None:
        rows = self.result["symbolic_single_padding_certificates"]
        self.assertEqual(len(rows), 155)
        self.assertEqual(collections.Counter(row["lifted_family"] for row in rows),
                         {"four_corners": 147, "one_two_one": 8})
        for row in rows:
            self.assertTrue(row["exact_singleton_at_every_order"])
            self.assertFalse(row["unique_B_00101_collision_possible"])
            self.assertEqual(row["single_padding_count"], 1)
            if row["lifted_family"] == "four_corners":
                self.assertEqual(row["lifted_parameter_formula"], "(r,k+i,k+j,k+h)")
            else:
                self.assertEqual(row["lifted_parameter_formula"], "(r,k+i)")
                self.assertIn("r<=n-15", row["collision_exclusion"])
        theorem = self.result["arbitrary_order_theorem"]
        self.assertIn("n>=15", theorem["range"])
        self.assertIn("m>=2", theorem["scope_boundary"])

    def test_05_twenty_one_full_strict_inverse_units(self) -> None:
        rows = self.result["full_strict_inverse_replays"]
        self.assertEqual(len(rows), 21)
        self.assertEqual([row["order"] for row in rows],
                         [n for n in range(15, 21) for _r in range(n - 14)])
        for row in rows:
            self.assertEqual((row["padding_size"], row["source_area"]), (1, 4))
            self.assertEqual((row["selected_source_key_count"], row["selected_source_path_count"]),
                             (155, 155))
            self.assertEqual(row["source_family_counts"], {"four_corners": 147, "one_two_one": 8})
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
                self.assertTrue(fiber["complete_area_four_decoder_checked"])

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
        self.assertTrue(summary["single_padding_arbitrary_order_saturation_proved"])
        self.assertFalse(summary["all_positive_padding_saturation_claimed"])
        self.assertFalse(summary["m_at_least_two_classified"])

    def test_07_cross_unit_low_even_descents_and_global_replay_totals(self) -> None:
        rows = self.result["full_strict_inverse_replays"] + self.result["high_order_formula_replays"]
        self.assertEqual(len(rows), 30)
        self.assertEqual(sum(row["selected_source_key_count"] for row in rows), 4650)
        for n in range(15, 21):
            selected = [row for row in rows if row["order"] == n and row["all_strict_inverses_checked"]]
            signatures = [tuple(fiber["descent_positions"]) for row in selected
                          for fiber in row["fiber_certificates"]]
            self.assertEqual(len(signatures), 155 * (n - 14))
            self.assertEqual(len(set(signatures)), len(signatures))
            self.assertEqual({row["unique_low_even_descent"] for row in selected},
                             {2 * r + 2 for r in range(n - 14)})
        for row in rows:
            for fiber in row["fiber_certificates"]:
                low = [p for p in fiber["descent_positions"] if p % 2 == 0 and p <= 2 * row["k"]]
                self.assertEqual(low, [row["unique_low_even_descent"]])

    def test_08_all_99_lower_bounds_remain_exactly_unchanged(self) -> None:
        rows = self.result["unchanged_lower_bound_replays"]
        self.assertEqual(len(rows), 99)
        for row in rows:
            n, area = row["order"], row["area"]
            old = previous.improved_lower_bound(n, area)
            old_pair = (old["improved_collision_key_lower_bound"],
                        old["improved_cardinality_weighted_deficit_lower_bound"])
            pair = (row["round214_collision_key_lower_bound"],
                    row["round214_cardinality_weighted_deficit_lower_bound"])
            self.assertEqual(pair, old_pair)
            self.assertEqual(pair, transport.lower_bound_pair(n, area))
            self.assertEqual((row["round214_collision_key_increment"],
                              row["round214_deficit_increment"]), (0, 0))
            if area == 4:
                self.assertEqual(row["round213_z"], max(0, n - 14))
                self.assertEqual(row["single_padding_cell_count_at_area_four"], max(0, n - 14))
        self.assertEqual(transport.lower_bound_pair(13, 5), (12, 12))
        self.assertNotEqual(transport.lower_bound_pair(13, 5), (18, 18))

    def test_09_invalid_inputs_and_actual_unique_collision_separation(self) -> None:
        self.assertEqual([transport.single_padding_cell_count(n) for n in range(13, 19)],
                         [0, 0, 1, 2, 3, 4])
        for n, r in ((14, 0), (15, 1), (16, 2), (20, -1), (20, 6)):
            with self.subTest(n=n, r=r), self.assertRaises(Exception):
                transport.mapped_reading(n, r, "adjacent_two_one", (3,))
        with self.assertRaises(Exception):
            transport.single_padding_rows(True)
        with self.assertRaises(Exception):
            transport.mapped_reading(15, 0, "triple_corner", (0, 1, 13))
        for n in range(15, 21):
            pair = area_four.collision_pair_record(n, check_strict_inverse=False)
            collision_signature = tuple(pair["first"]["descent_positions"])
            selected_signatures = {tuple(fiber["descent_positions"])
                                   for row in self.result["full_strict_inverse_replays"]
                                   if row["order"] == n for fiber in row["fiber_certificates"]}
            self.assertNotIn(collision_signature, selected_signatures)
            self.assertEqual(pair["first"]["descent_positions"], pair["second"]["descent_positions"])
            self.assertEqual((pair["index_i"], pair["code_distances"]), (n - 5, [1, 3]))
            self.assertEqual(pair["odd_membership_code"], "00101")

    def test_10_overwrite_tamper_verify_and_fresh_write(self) -> None:
        before = hashlib.sha256(WITNESS.read_bytes()).hexdigest()
        done = run_python("-m", "typeb.transport.area_three_single_padding_saturation", "--verify")
        self.assertEqual(done.returncode, 0, done.stderr.decode("utf-8", "replace"))
        self.assertEqual(done.stderr, b"")
        report = json.loads(done.stdout)
        self.assertEqual((report["bytes"], report["sha256"], report["verified"]),
                         (EXPECTED_SIZE, EXPECTED_SHA256, True))
        with mock.patch.object(transport, "build_analysis", return_value=self.result):
            with self.assertRaises(Exception):
                transport.main(["--write-new"])
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), before)
        with tempfile.TemporaryDirectory(prefix="round214-test-") as temporary:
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
        self.assertEqual(registry["snapshot"]["through_round"], 215)
        self.assertEqual(len(registry["claims"]), 100)
        claims = {row["id"]: row for row in registry["claims"]}
        for number in range(379, 383):
            claim = claims[f"T{number}"]
            self.assertIn("第220", claim["proof"])
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
        self.assertEqual(registry["claims"][-1]["id"], "T386")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        for text in ("第214轮", "155", "400", "单 padding", "零新增"):
            self.assertIn(text, readme)
        for relative in ("成果02.md", "文档/路线图02.md", "文档/定理/README02.md",
                         "文档/复现02.md", "文档/定理/面积三源纤维单填充饱和.md",
                         "思维过程/第214轮-2026-12-09.md"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("214", text)
        for relative in ("成果02.md", "文档/复现02.md", "文档/定理/面积三源纤维单填充饱和.md",
                         "思维过程/第214轮-2026-12-09.md"):
            self.assertIn("area-three-single-padding-saturation.json",
                          (ROOT / relative).read_text(encoding="utf-8"))
        theorem = (ROOT / "文档/定理/面积三源纤维单填充饱和.md").read_text(encoding="utf-8")
        for text in ("147", "00101", "18／18", EXPECTED_SHA256):
            self.assertIn(text, theorem)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("T379", index)
        self.assertIn("T382", index)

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
            "src/typeb/transport/area_three_single_padding_saturation.py": MAIN_SHA256,
            "测试/只读面积三源纤维单填充饱和验证.py": INDEPENDENT_SHA256,
            "见证/运输/area-three-single-padding-saturation.json": EXPECTED_SHA256,
            "src/typeb/transport/area_three_source_reverse_transport.py":
                "5516c0815c62479e8956dee13f8b2c2a3c63623a9c2d46655edf0164c15ea81c",
            "测试/只读面积三源纤维逆向输运验证.py":
                "72a38d4bbea9ae8938ca290cb511896e5481b2a96acd4ee9ed04943a1b65b805",
            "见证/运输/area-three-source-reverse-transport.json": ROUND213_SHA256,
            "见证/运输/area-four-descent-set-collisions.json": ROUND193_SHA256,
        }
        for relative, digest in expected.items():
            with self.subTest(path=relative):
                self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main(verbosity=2)
