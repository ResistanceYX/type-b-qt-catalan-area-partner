#!/usr/bin/env python3
"""Round 217 focused acceptance for quadruple-padding source-fiber saturation."""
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

from typeb.transport import area_three_quadruple_padding_saturation as transport
from typeb.transport import area_three_triple_padding_saturation as previous
from typeb.transport import area_three_source_reverse_transport as round213

WITNESS = ROOT / "见证/运输/area-three-quadruple-padding-saturation.json"
INDEPENDENT = ROOT / "测试/只读面积三源纤维四填充饱和验证.py"
EXPECTED_SIZE = 9928510
EXPECTED_SHA256 = "4884933170e0eecb585bf1e6c6c7f350e65d746566d1aefdda33ecee870dfcdd"
MAIN_SHA256 = "e1a52c8b2d44f7f165f3ff5e7704251dbd447ed2335a3f5f4d38b7ed4607e50e"
INDEPENDENT_SHA256 = "706b5950d733dbe10c22fcc48b019b9d449e9ecf8aa4c1f9d347cdd36bfcd6f1"
ROUND216_SHA256 = "ea10bc6c48e451a6b904886da1c0efdd118de769416c7a8135c4a39d89d24c0f"
ROUND213_SHA256 = "80959e7f0f79c2231ff26681341693ed36621cd5f352903644db5987b41a9d00"
ROUND197_SHA256 = "e77e0ca58edc3babfb0d89872c32880a92b1def5cbfc9b6d8c37b9b417438f25"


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


class Round217QuadruplePaddingSaturationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_canonical_round_trip_and_complete_rebuild(self) -> None:
        self.assertEqual((len(self.raw), hashlib.sha256(self.raw).hexdigest()),
                         (EXPECTED_SIZE, EXPECTED_SHA256))
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        transport.validate_against_round216()
        rebuilt = transport.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(transport.canonical_bytes(rebuilt), self.raw)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (217, 223))
        for field in ("target_file_read", "saved_target_compared", "solver_used",
                      "old_formal_witnesses_modified", "github_uploaded",
                      "update_package_created", "next_round_started"):
            self.assertFalse(metadata[field], field)
        self.assertEqual(metadata["tentative_packaging_round"], 220)
        self.assertEqual(metadata["round216_witness_sha256"], ROUND216_SHA256)
        self.assertEqual(metadata["round213_witness_sha256"], ROUND213_SHA256)
        self.assertEqual(metadata["round197_witness_sha256"], ROUND197_SHA256)

    def test_02_independent_standard_library_normal_optimized_and_read_only(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积三源纤维四填充饱和验证.py", optimized=optimized)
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
        self.assertLessEqual(imported, {"__future__", "collections", "functools", "json", "math", "sys"})
        self.assertNotIn("typeb", imported)
        self.assertNotIn("pathlib", imported)
        for forbidden in ("open(", "Path(", "read_bytes(", "read_text(",
                          "write_bytes(", "write_text("):
            self.assertNotIn(forbidden, source)
        for text in ("def path_from_partition", "def area_seven_loss_partitions",
                     "def decode_area_seven_high_even_signature_slow",
                     "def decode_area_seven_high_even_signature", "def odd_zero_rows",
                     "def area_three_record", "def area_seven_record",
                     "def complete_area_seven_census", "sys.stdout.buffer.write"):
            self.assertIn(text, source)

    def test_03_fixed_155_inputs_partitions_and_cell_unranking(self) -> None:
        base = self.result["order_thirteen_fixed_base_census"]
        self.assertEqual((base["source_key_count"], base["source_path_count"]), (155, 155))
        self.assertEqual(base["source_family_counts"],
                         {"triple_corner": 147, "adjacent_two_one": 8})
        self.assertTrue(base["fixed_input_used"])
        self.assertTrue(base["complete_area_three_decoder_checked"])
        self.assertEqual(list(transport.BASE_INPUT), list(previous.BASE_INPUT))
        self.assertEqual(len(transport.BASE_INPUT), 155)
        graph = round213.base_reverse_graph()
        expected = []
        for row in graph["source_keys"]:
            family, parameters = round213.decode_area_three_signature(
                13, row["descent_positions"])
            expected.append((row["source_key_code"], family, tuple(parameters),
                             tuple(row["descent_positions"]),
                             row["constructed_source_words"][0]))
        self.assertEqual(list(transport.BASE_INPUT), expected)
        for source, fixed in zip(base["source_keys"], transport.BASE_INPUT):
            code, family, parameters, signature, word = fixed
            record = transport.area_three_record(13, family, parameters, True)
            self.assertEqual(source["source_key_code"], code)
            self.assertEqual(source["base_strict_partition"], record["strict_partition"])
            self.assertEqual(source["base_word"], word)
            self.assertEqual(source["base_descent_positions"], list(signature))
            self.assertEqual(source["base_fiber_size"], 1)
        self.assertEqual([transport.quadruple_padding_cell_count(n) for n in range(19, 27)],
                         [0, 0, 1, 5, 15, 35, 70, 126])
        for n in range(21, 26):
            cells = transport.quadruple_padding_cells(n)
            self.assertEqual(cells, tuple(transport.quadruple_padding_cell_by_index(n, i)
                                          for i in range(len(cells))))
        self.assertEqual(transport.quadruple_padding_cell_count(1000), 38667745095)
        for n, F in ((20, (0, 2, 4, 6)), (21, (0, 1, 3, 5)), (21, (0, 2, 4, 7)),
                     (22, (-1, 2, 4, 6)), (22, (0, 2, 4, 8)), (22, [0, 2, 4, 6])):
            with self.subTest(n=n, F=F), self.assertRaises(Exception):
                transport.mapped_reading(n, F, "adjacent_two_one", (3,))
        with self.assertRaises(Exception):
            transport.quadruple_padding_cells(True)
        with self.assertRaises(Exception):
            transport.quadruple_padding_cell_by_index(21, 1)
        with self.assertRaises(Exception):
            transport.mapped_reading(21, (0, 2, 4, 6), "adjacent_two_one", (2,))
        with self.assertRaises(Exception):
            transport.mapped_reading(21, (0, 2, 4, 6), "triple_corner", (0, 1, 13))

    def test_04_symbolic_Q_H_formulas_and_arbitrary_order_scope(self) -> None:
        rows = self.result["symbolic_quadruple_padding_certificates"]
        self.assertEqual(len(rows), 155)
        self.assertEqual(collections.Counter(row["lifted_family"] for row in rows),
                         {"seven_corners": 147, "two_one_four_singles": 8})
        for row in rows:
            self.assertTrue(row["exact_singleton_at_every_order"])
            self.assertEqual(row["quadruple_padding_count"], 4)
            if row["lifted_family"] == "seven_corners":
                self.assertEqual(row["lifted_parameter_formula"],
                                 "(r,s,t,u,k+i,k+j,k+h)")
                self.assertEqual(row["lifted_even_descent_count"], "six or seven")
            else:
                self.assertEqual(row["lifted_parameter_formula"], "(k+i,r,s,t,u)")
                self.assertEqual(row["heavy_row_minimum"], "n-10")
                self.assertEqual(row["lifted_even_descent_count"], 4)
                self.assertIn("forces the same start", row["collision_exclusion"])
        theorem = self.result["arbitrary_order_theorem"]
        self.assertIn("n>=21", theorem["range"])
        self.assertIn("m>=5", theorem["scope_boundary"])
        self.assertIn("binomial(n-17,4)", theorem["legal_unit_count"])
        self.assertIn("q is 0,1,2", theorem["loss_exhaustiveness"])
        self.assertIn("at least four even descents", theorem["high_even_classification"])
        self.assertIn("h'=h0", theorem["H_isolated_high_block"])
        self.assertIn("nine structured groups", theorem["old_family_separation"])
        self.assertIn("do not enumerate the full ballot sets", theorem["finite_census_scope"])

    def test_05_all_selected_slow_and_optimized_decoders_agree(self) -> None:
        rows = (self.result["full_strict_inverse_replays"] +
                self.result["high_order_formula_replays"])
        checked = 0
        parity = collections.Counter()
        for row in rows:
            n = row["order"]
            for fiber in row["fiber_certificates"]:
                signature = list(fiber["descent_positions"])
                reading = (fiber["lifted_family"], tuple(fiber["lifted_parameters"]))
                slow = transport.decode_area_seven_high_even_signature_slow(n, signature)
                fast = transport.decode_area_seven_high_even_signature(n, signature)
                self.assertEqual(slow, [reading])
                self.assertEqual(fast, slow)
                self.assertEqual(transport.area_seven_signature_fast(n, reading),
                                 tuple(signature))
                if fiber["lifted_family"] == "seven_corners":
                    parity[sum(position % 2 == 0 for position in signature)] += 1
                checked += 1
        self.assertEqual(checked, 10075)
        # Per-cell Q parity is 103 seven-even and 44 six-even; H always has four.
        self.assertEqual(parity, {6: 44 * 65, 7: 103 * 65})
        minimum = transport.unit_replay(21, (0, 2, 4, 6), True, optimized=False)
        optimized = transport.unit_replay(21, (0, 2, 4, 6), True, optimized=True)
        self.assertFalse(minimum["optimized_odd_zero_screen_used"])
        self.assertTrue(optimized["optimized_odd_zero_screen_used"])
        for left, right in zip(minimum["fiber_certificates"], optimized["fiber_certificates"]):
            self.assertEqual({k: v for k, v in left.items() if k != "optimized_odd_zero_screen_used"},
                             {k: v for k, v in right.items() if k != "optimized_odd_zero_screen_used"})

    def test_06_fifty_six_full_strict_inverse_units_and_nine_high_order_units(self) -> None:
        rows = self.result["full_strict_inverse_replays"]
        self.assertEqual(len(rows), 56)
        self.assertEqual([row["order"] for row in rows],
                         [n for n in range(21, 25)
                          for _F in transport.quadruple_padding_cells(n)])
        self.assertEqual(sum(row["selected_source_key_count"] for row in rows), 8680)
        for row in rows:
            self.assertEqual((row["padding_size"], row["source_area"]), (4, 7))
            self.assertEqual((row["selected_source_key_count"],
                              row["selected_source_path_count"]), (155, 155))
            self.assertEqual(row["source_family_counts"],
                             {"seven_corners": 147, "two_one_four_singles": 8})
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
                self.assertTrue(fiber["complete_area_seven_high_even_decoder_checked"])
        high = self.result["high_order_formula_replays"]
        self.assertEqual(len(high), 9)
        self.assertEqual({row["order"] for row in high}, {50, 100, 1000})
        self.assertEqual(sum(row["selected_source_key_count"] for row in high), 1395)
        for row in high:
            self.assertFalse(row["all_strict_inverses_checked"])
            self.assertTrue(row["all_155_fibers_exact_singletons"])
            self.assertEqual(row["additional_actual_source_word_count"], 0)
            self.assertEqual(len(row["fiber_certificates"]), 155)
            self.assertTrue(all(not fiber["strict_inverse_checked"]
                                for fiber in row["fiber_certificates"]))
        with mock.patch.object(transport, "quadruple_padding_cells",
                               side_effect=AssertionError("must not materialize high-order cells")):
            self.assertEqual(transport.high_order_replays(), high)

    def test_07_cross_unit_separation_and_global_replay_totals(self) -> None:
        rows = (self.result["full_strict_inverse_replays"] +
                self.result["high_order_formula_replays"])
        self.assertEqual(len(rows), 65)
        self.assertEqual(sum(row["selected_source_key_count"] for row in rows), 10075)
        for n in range(21, 25):
            selected = [row for row in self.result["full_strict_inverse_replays"]
                        if row["order"] == n]
            signatures = [tuple(fiber["descent_positions"]) for row in selected
                          for fiber in row["fiber_certificates"]]
            self.assertEqual(len(signatures), 155 * transport.quadruple_padding_cell_count(n))
            self.assertEqual(len(set(signatures)), len(signatures))
            self.assertEqual({tuple(row["padding_rows"]) for row in selected},
                             set(transport.quadruple_padding_cells(n)))
        for row in rows:
            F = tuple(row["padding_rows"])
            self.assertEqual(tuple(row["low_even_rows"]), F)
            self.assertEqual(row["low_even_descents"], [2 * value + 2 for value in F])
            for fiber in row["fiber_certificates"]:
                low = [p for p in fiber["descent_positions"]
                       if p % 2 == 0 and p <= 2 * row["k"]]
                self.assertEqual(low, row["low_even_descents"])
        summary = self.result["summary"]
        self.assertEqual((summary["full_strict_inverse_unit_count"],
                          summary["full_strict_inverse_fiber_count"]), (56, 8680))
        self.assertEqual((summary["high_order_unit_count"],
                          summary["high_order_fiber_count"]), (9, 1395))
        self.assertEqual((summary["total_replayed_unit_count"],
                          summary["total_replayed_fiber_count"]), (65, 10075))
        self.assertTrue(summary["quadruple_padding_arbitrary_order_saturation_proved"])
        self.assertTrue(summary["area_seven_high_even_decoder_proved"])
        self.assertFalse(summary["all_positive_padding_saturation_claimed"])
        self.assertFalse(summary["m_at_least_five_classified"])

    def test_08_two_complete_area_seven_censuses_and_loss_multisets(self) -> None:
        rows = self.result["complete_area_seven_strict_partition_censuses"]
        self.assertEqual([row["order"] for row in rows], [21, 22])
        expected_counts = {
            21: {"1^1^1^1^1^1^1": 116280, "2^1^1^1^1^1": 77520,
                 "2^2^1^1^1": 5814, "3^1^1^1^1": 969, "3^2^1^1": 378,
                 "2^2^2^1": 18, "3^3^1": 1},
            22: {"1^1^1^1^1^1^1": 170544, "2^1^1^1^1^1": 101745,
                 "2^2^1^1^1": 6840, "3^1^1^1^1": 1140, "3^2^1^1": 418,
                 "2^2^2^1": 19, "3^3^1": 1},
        }
        for row, expected_paths, expected_selected in zip(rows, (200980, 280707), (155, 775)):
            n = row["order"]
            self.assertEqual(row["complete_area_seven_actual_path_count"], expected_paths)
            self.assertEqual(row["complete_area_seven_strict_partition_count"], expected_paths)
            self.assertFalse(row["full_ballot_path_set_enumerated"])
            self.assertTrue(row["strict_partition_path_bijection_used"])
            self.assertTrue(row["finite_evidence_not_the_arbitrary_order_proof"])
            self.assertEqual(row["legal_quadruple_padding_unit_count"],
                             transport.quadruple_padding_cell_count(n))
            self.assertEqual(row["loss_family_path_counts"], expected_counts[n])
            self.assertEqual(sum(row["loss_family_path_counts"].values()), expected_paths)
            self.assertEqual(row["non_Q_H_maximum_even_descent_count"], 3)
            self.assertEqual(row["selected_key_count"], expected_selected)
            self.assertEqual(len(row["selected_fibers"]), expected_selected)
            self.assertEqual(row["selected_fiber_size_histogram"], {"1": expected_selected})
            self.assertEqual((row["selected_actual_collision_key_count"],
                              row["selected_actual_key_deficit"],
                              row["selected_additional_actual_word_count"]), (0, 0, 0))
            for fiber in row["selected_fibers"]:
                self.assertEqual(fiber["actual_global_fiber_size"], 1)
                self.assertEqual(fiber["additional_actual_source_words"], [])
        summary = self.result["summary"]
        self.assertEqual(summary["complete_census_order_count"], 2)
        self.assertEqual(summary["complete_census_area_seven_path_count"], 481687)
        self.assertEqual(summary["complete_census_selected_fiber_count"], 930)
        self.assertEqual(summary["complete_census_additional_actual_word_count"], 0)
        self.assertFalse(summary["complete_area_seven_classification_claimed"])
        self.assertFalse(summary["complete_area_seven_collision_classification_claimed"])
        # Independent low-order cross-check: the same loss enumerator agrees with Round 209.
        self.assertEqual(sum(1 for _ in transport.area_seven_loss_partitions(13)), 6972)
        self.assertEqual(sum(1 for _ in transport.area_seven_loss_partitions(8)), 299)

    def test_09_all_99_lower_bounds_remain_exactly_unchanged(self) -> None:
        rows = self.result["unchanged_lower_bound_replays"]
        self.assertEqual(len(rows), 99)
        for row in rows:
            n, area = row["order"], row["area"]
            pair = (row["round217_collision_key_lower_bound"],
                    row["round217_cardinality_weighted_deficit_lower_bound"])
            self.assertEqual(pair, previous.lower_bound_pair(n, area))
            self.assertEqual(pair, transport.lower_bound_pair(n, area))
            self.assertEqual(pair, (row["round216_collision_key_lower_bound"],
                                    row["round216_cardinality_weighted_deficit_lower_bound"]))
            self.assertEqual((row["round217_collision_key_increment"],
                              row["round217_deficit_increment"]), (0, 0))
            if area == 7:
                self.assertEqual(row["round213_z"], transport.quadruple_padding_cell_count(n))
                self.assertEqual(row["quadruple_padding_cell_count_at_area_seven"],
                                 transport.quadruple_padding_cell_count(n))
        self.assertEqual(transport.lower_bound_pair(13, 5), (12, 12))
        self.assertNotEqual(transport.lower_bound_pair(13, 5), (18, 18))
        self.assertFalse(self.result["summary"]["lower_bound_formula_changed"])

    def test_10_overwrite_tamper_verify_and_fresh_write(self) -> None:
        before = hashlib.sha256(WITNESS.read_bytes()).hexdigest()
        done = run_python("-m", "typeb.transport.area_three_quadruple_padding_saturation",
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
        with tempfile.TemporaryDirectory(prefix="round217-test-") as temporary:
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
        self.assertEqual(registry["snapshot"]["through_round"], 218)
        self.assertEqual(len(registry["claims"]), 112)
        claims = {row["id"]: row for row in registry["claims"]}
        for number in range(391, 395):
            claim = claims[f"T{number}"]
            self.assertIn("第223", claim["proof"])
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
        self.assertEqual(registry["claims"][-1]["id"], "T398")
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        for text in ("第217轮", "155", "412", "四 padding", "零新增"):
            self.assertIn(text, readme)
        for relative in ("成果02.md", "文档/路线图02.md", "文档/定理/README02.md",
                         "文档/复现02.md", "文档/定理/面积三源纤维四填充饱和.md",
                         "思维过程/第217轮-2026-12-09.md"):
            text = (ROOT / relative).read_text(encoding="utf-8")
            self.assertIn("217", text)
        for relative in ("成果02.md", "文档/复现02.md", "文档/定理/面积三源纤维四填充饱和.md",
                         "思维过程/第217轮-2026-12-09.md"):
            self.assertIn("area-three-quadruple-padding-saturation.json",
                          (ROOT / relative).read_text(encoding="utf-8"))
        theorem = (ROOT / "文档/定理/面积三源纤维四填充饱和.md").read_text(encoding="utf-8")
        for text in ("147", "481687", "18／18", EXPECTED_SHA256):
            self.assertIn(text, theorem)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("T391", index)
        self.assertIn("T394", index)
        log = (ROOT / "思维过程/第217轮-2026-12-09.md").read_text(encoding="utf-8")
        for text in ("偶数递降数", "低两阶面积3", "/usr/bin/time", "odd_zero_rows"):
            self.assertIn(text, log)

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
            "src/typeb/transport/area_three_quadruple_padding_saturation.py": MAIN_SHA256,
            "测试/只读面积三源纤维四填充饱和验证.py": INDEPENDENT_SHA256,
            "见证/运输/area-three-quadruple-padding-saturation.json": EXPECTED_SHA256,
            "src/typeb/transport/area_three_triple_padding_saturation.py":
                "7f2d15a41050ef82833c8ae5f0d5255d9f12a2e950b07ce7f83aee39fe2a6261",
            "测试/只读面积三源纤维三填充饱和验证.py":
                "02d2e0560b14c722b7292dbed25ea650771092137b7e191e37d743c4344ebb24",
            "见证/运输/area-three-triple-padding-saturation.json": ROUND216_SHA256,
            "见证/运输/area-three-source-reverse-transport.json": ROUND213_SHA256,
            "见证/运输/inert-corner-collision-propagation.json": ROUND197_SHA256,
        }
        for relative, digest in expected.items():
            with self.subTest(path=relative):
                self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(),
                                 digest)


if __name__ == "__main__":
    unittest.main(verbosity=2)
