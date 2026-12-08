#!/usr/bin/env python3
"""Focused Round 196 tests for exact area-six full-descent-set collisions."""
from __future__ import annotations

import ast
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.transport import area_six_descent_set_collisions as collisions
from typeb.transport import area_six_descent_set_nonbinary as nonbinary

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/area-six-descent-set-collisions.json"
INDEPENDENT = ROOT / "测试/只读面积六递降集碰撞验证.py"
EXPECTED_SIZE = 10587569
EXPECTED_SHA256 = "1f61479f28e024384e25d46364dbc8b620a6d3f9e3a012787fbb25d56d61be6b"
ROUND195_SHA256 = "d1f7b2e368d9fe7030564841cc4acb9a73e7c91fff83a0f66b034fe4a9990390"
ROUND194_SHA256 = "7f1e660783fe247841c09dc166429549786678d50b871f0d2f950c05ea1519bd"
ROUND193_SHA256 = "5d6e63a8859535fc282c4791ef86839507ec107b4ae8154f2064bf462f341a46"
ROUND192_SHA256 = "19c2f9899b5d78c2573676b536cfe55bf1c61feb5301644d17dd245b77b430f3"
ROUND191_SHA256 = "7cc2897a609fb904f2c95fcdcdef6f4dcc6e3447c33170bfb9b1842a7809f565"
ROUND190_SHA256 = "d771678e8a8599b1676bfbfbcf0a3f74c0f3edc125898dff0a3396665a7aa6fa"
ROUND189_MAIN_SHA256 = "de8aedae77304f2bee85a94e275d2b91c13d7ca554511650afd28254b3df388d"
ROUND189_AUDIT_SHA256 = "009e9ccfecc6d971103b945dec970d1c5fcc72447d08d8251e2498d33fe6e454"
ROUND188_SHA256 = "6106ee51ea0b294bb4f774af12b1f234c87fcbf7c0a48192c34572027e0c210a"
DURFEE_SHA256 = "773f08f52e3ce4d541ac3c9e2843f9dbfe075f7c83be32c88bd7caeb4a0c6c77"
BASE_REGISTRY_SHA256 = "7749a207ea2932e451196b3f84129224e599d7379cb0f77efa16a290489f641b"
BASE_OVERVIEW_SHA256 = "4c0fa68f7cb61d203c89eb2431b55d6e035c6f22351033cd1d655919a02dd503"


def run_python(relative: str, *args: str, optimized: bool = False,
               with_source: bool = True) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    if with_source:
        env["PYTHONPATH"] = str(ROOT / "src")
    else:
        env.pop("PYTHONPATH", None)
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend((str(ROOT / relative), *args))
    return subprocess.run(command, cwd=ROOT, env=env, capture_output=True, timeout=300)


class Round196AreaSixCollisionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_and_complete_rebuild(self) -> None:
        self.assertEqual(len(self.raw), EXPECTED_SIZE)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(self.raw, collisions.canonical_bytes(self.result))
        rebuilt = collisions.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(collisions.canonical_bytes(rebuilt), self.raw)
        self.assertEqual(collisions.verify_witness()["metadata"]["round"], 196)
        self.assertFalse(self.result["metadata"]["target_file_read"])
        self.assertFalse(self.result["metadata"]["saved_target_compared"])
        self.assertFalse(self.result["metadata"]["solver_used"])
        self.assertFalse(self.result["metadata"]["round_195_nonbinary_classification_modified"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积六递降集碰撞验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_complete_finite_censuses_binary_counts_and_keys(self) -> None:
        expected_counts = [0, 0, 2, 7, 20, 50, 113, 235, 456]
        expected_binary = [0, 0, 0, 0, 0, 3, 11, 21, 31]
        expected_total = [0, 0, 0, 0, 0, 3, 11, 21, 32]
        expected_keys = [0, 0, 2, 7, 20, 47, 102, 214, 423]
        totals = [0, 0, 0, 0]
        for n in range(1, 10):
            with self.subTest(order=n):
                row = collisions.collision_census_order(n)
                self.assertEqual(row["area_six_path_count"], expected_counts[n - 1])
                self.assertEqual(row["binary_collision_class_count"], expected_binary[n - 1])
                self.assertEqual(row["collision_class_count"], expected_total[n - 1])
                self.assertEqual(row["area_six_key_count"], expected_keys[n - 1])
                self.assertTrue(row["all_binary_collision_classes_match_the_proved_list"])
                self.assertTrue(row["exhaustive_for_this_order_only"])
                totals[0] += row["all_paths_checked"]
                totals[1] += row["area_six_path_count"]
                totals[2] += row["binary_collision_class_count"]
                totals[3] += row["collision_class_count"]
        self.assertEqual(totals, [66196, 883, 66, 67])

    def test_04_all_binary_specs_formulas_and_signature_uniqueness(self) -> None:
        expected_binary = [0, 0, 0, 0, 0, 3, 11, 21, 31, 47, 66, 88, 113, 141, 172, 206]
        expected_keys = [0, 0, 2, 7, 20, 47, 102, 214, 423, 786, 1388, 2345,
                         3813, 5997, 9161, 13639]
        for n in range(1, 17):
            with self.subTest(order=n):
                specs = collisions.expected_binary_specs(n)
                self.assertEqual(len(specs), expected_binary[n - 1])
                pairs = collisions.expected_binary_pairs(n)
                self.assertEqual(len(pairs), expected_binary[n - 1])
                self.assertEqual(collisions.area_six_binary_collision_class_count(n),
                                 expected_binary[n - 1])
                self.assertEqual(collisions.area_six_collision_class_count(n),
                                 expected_binary[n - 1] + int(n >= 9))
                self.assertEqual(collisions.area_six_key_count(n), expected_keys[n - 1])
                signatures = {tuple(pair["collision_class"]["descent_positions"])
                              for pair in pairs}
                self.assertEqual(len(signatures), len(pairs))
        expected_hh = [0, 0, 0, 0, 0, 0, 6, 15, 24, 39, 57, 78, 102]
        self.assertEqual([collisions.area_six_heavy_binary_class_count(n)
                          for n in range(1, 14)], expected_hh)

    def test_05_D_and_S_unique_terminal_absorption_suspensions(self) -> None:
        for n in (7, 8, 9, 12, 16):
            with self.subTest(order=n, family="D"):
                pair = collisions.binary_pair_record(n, "D_terminal_absorption")
                self.assertEqual(pair["first"]["parameters"], [n - 6, n - 7])
                self.assertEqual(pair["second"]["parameters"], [n - 3, n - 7])
                for member in (pair["first"], pair["second"]):
                    self.assertEqual(member["odd_zero_rows"], [n - 7, n - 6, n - 3])
                    self.assertEqual(member["even_descent_positions"], [2 * n - 12])
                self.assertEqual(pair["first"]["word"],
                                 "NE" * (n - 7) + nonbinary.double_word(7, 1, 0))
                self.assertEqual(pair["second"]["word"],
                                 "NE" * (n - 7) + nonbinary.double_word(7, 4, 0))
            with self.subTest(order=n, family="S"):
                pair = collisions.binary_pair_record(n, "S_terminal_absorption")
                self.assertEqual(pair["first"]["parameters"], [n - 6, n - 4])
                self.assertEqual(pair["second"]["parameters"], [n - 6, n - 2])
                for member in (pair["first"], pair["second"]):
                    self.assertEqual(member["odd_zero_rows"], [n - 6, n - 4, n - 2])
                    self.assertEqual(member["even_descent_positions"], [])
                self.assertEqual(pair["first"]["word"],
                                 "NE" * (n - 6) + nonbinary.separated_word(6, 0, 2))
                self.assertEqual(pair["second"]["word"],
                                 "NE" * (n - 6) + nonbinary.separated_word(6, 0, 4))

    def test_06_five_H_types_and_three_HHH_parameter_exclusions(self) -> None:
        names = ["H1_immediate_continuation", "H2_terminal_second_block",
                 "H3_chain_immediate_continuation", "H4_chain_terminal_absorption",
                 "H5_third_single_terminal_trigger"]
        expected = {
            7: [2, 1, 1, 1, 1], 8: [6, 3, 2, 2, 2], 9: [12, 6, 2, 2, 2],
        }
        for n, counts in expected.items():
            actual = Counter(row["kind"] for row in collisions.expected_binary_specs(n))
            self.assertEqual([actual[name] for name in names], counts)
        for n in (9, 10, 12, 16):
            excluded = n - 9
            specs = collisions.expected_binary_specs(n)
            for name in names[2:]:
                self.assertNotIn([excluded],
                                 [row["parameters"] for row in specs if row["kind"] == name])
        singles = (0, 3, 6)
        raw = [
            collisions._spec("raw_H3", (0,),
                             (collisions.HEAVY_FAMILY, (1, *singles)),
                             (collisions.HEAVY_FAMILY, (4, *singles))),
            collisions._spec("raw_H4", (0,),
                             (collisions.HEAVY_FAMILY, (4, *singles)),
                             (collisions.HEAVY_FAMILY, (7, *singles))),
            collisions._spec("raw_H5", (0,),
                             (collisions.HEAVY_FAMILY, (1, *singles)),
                             (collisions.HEAVY_FAMILY, (7, *singles))),
        ]
        for spec in raw:
            with self.subTest(raw=spec["kind"]):
                with self.assertRaises(collisions.VerificationError):
                    collisions.binary_pair_from_spec(9, spec)
        triple = nonbinary.unique_nonbinary_collision_record(9)
        self.assertEqual(triple["collision_class"]["fiber_size"], 3)
        self.assertEqual(triple["heavy_rows"], [1, 4, 7])

    def test_07_closed_form_totals_and_fixed_high_order_arithmetic(self) -> None:
        formulas = self.result["closed_form_area_six_replays"]
        self.assertEqual([row["order"] for row in formulas],
                         list(tuple(range(1, 13)) + (16,)))
        self.assertEqual(sum(row["area_six_path_count"] for row in formulas), 19456)
        self.assertEqual(sum(row["binary_collision_class_count"] for row in formulas), 473)
        self.assertEqual(sum(row["nonbinary_collision_class_count"] for row in formulas), 5)
        self.assertEqual(sum(row["collision_class_count"] for row in formulas), 478)
        binary = self.result["closed_form_binary_collision_replays"]
        self.assertEqual(len(binary), 473)
        self.assertEqual(sum(len((pair["first"], pair["second"])) for pair in binary), 946)
        high = self.result["high_order_boundary_replays"]
        self.assertEqual([row["order"] for row in high], [50, 1000])
        self.assertEqual([row["arithmetic_area_six_path_count"] for row in high],
                         [16742765, 1368338306807515])
        self.assertEqual([row["arithmetic_binary_collision_class_count"] for row in high],
                         [3147, 1487522])
        self.assertEqual([row["arithmetic_area_six_key_count"] for row in high],
                         [16739616, 1368338305319991])
        self.assertEqual(sum(len(row["representatives"]) for row in high), 72)
        for row in high:
            self.assertFalse(row["full_fiber_enumerated"])
            self.assertFalse(row["complete_binary_list_constructed_at_this_order"])

    def test_08_write_protection_tampering_and_optimized_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            collisions.write_new(self.result, path)
            with self.assertRaises(collisions.VerificationError):
                collisions.write_new(self.result, path)
            changed = json.loads(path.read_text(encoding="utf-8"))
            changed["summary"]["original_problem_solved"] = True
            path.write_bytes(collisions.canonical_bytes(changed))
            with self.assertRaises(collisions.VerificationError):
                collisions.verify_witness(path)
        optimized = run_python(
            "src/typeb/transport/area_six_descent_set_collisions.py", "--verify",
            optimized=True,
        )
        self.assertEqual(optimized.returncode, 2)

    def test_09_registry_combined_counts_and_witness_attribution(self) -> None:
        base_path = ROOT / "主张登记.yaml"
        overview_path = ROOT / "成果.md"
        self.assertEqual(hashlib.sha256(base_path.read_bytes()).hexdigest(),
                         BASE_REGISTRY_SHA256)
        self.assertEqual(hashlib.sha256(overview_path.read_bytes()).hexdigest(),
                         BASE_OVERVIEW_SHA256)
        base = yaml.safe_load(base_path.read_text(encoding="utf-8"))
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(base["snapshot"]["through_round"], 186)
        self.assertEqual(len(base["claims"]), 300)
        self.assertEqual(registry["snapshot"]["through_round"], 205)
        self.assertEqual(registry["snapshot"]["base_through_round"], 186)
        self.assertEqual([claim["id"] for claim in registry["claims"]],
                         [f"T{number}" for number in range(287, 347)])
        self.assertTrue(all(not claim["conditional_target"] for claim in registry["claims"]))
        for index, claim in enumerate(registry["claims"]):
            self.assertEqual(claim["reads_target_coefficients"], index == 7)
        for claim in registry["claims"][26:29]:
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
            self.assertFalse(claim["reads_target_coefficients"])
        self.assertEqual(registry["claims"][26]["depends_on"], ["T310", "T311"])
        self.assertEqual(registry["claims"][27]["depends_on"], ["T310", "T311"])
        self.assertEqual(registry["claims"][28]["depends_on"],
                         ["T310", "T311", "T312", "T313", "T314"])
        checked = run_python("测试/检查登记02.py")
        self.assertEqual(checked.returncode, 0, checked.stderr.decode())
        report = json.loads(checked.stdout)
        self.assertEqual((report["combined_claims"],
                          report["segment_witness_hash_records_checked"]), (360, 60))
        base_checked = run_python("测试/检查登记.py")
        self.assertEqual(base_checked.returncode, 0, base_checked.stderr.decode())
        base_report = json.loads(base_checked.stdout)
        self.assertEqual((base_report["claims_checked"],
                          base_report["witness_hash_records_checked"]), (300, 294))

    def test_10_documentation_navigation_and_quick_entries(self) -> None:
        document = (ROOT / "文档/定理/面积六递降集碰撞分类.md").read_text(encoding="utf-8")
        for text in (
            "第202节", "定理202.1", "定理202.4", "定理202.6", "K_6(n)",
            "最后一个逐面积清单轮", "不自动开始第197轮",
        ):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读面积六递降集碰撞验证.py")', quick)
        self.assertIn('run("src/typeb/transport/area_six_descent_set_collisions.py", "--verify")', quick)
        for path, text in (
            (ROOT / "README.md", "当前正式成果到第205轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第196轮"),
            (ROOT / "文档/路线图02.md", "当前全局路线裁决（第205轮）"),
            (ROOT / "文档/定理/README02.md", "面积六递降集碰撞分类.md"),
            (ROOT / "文档/复现02.md", "第196轮聚焦验收记录"),
            (ROOT / "思维过程/第196轮-2026-12-08.md", "第196轮"),
        ):
            self.assertIn(text, path.read_text(encoding="utf-8"), str(path))

    def test_11_target_separation_scope_and_old_witness_hashes(self) -> None:
        source = INDEPENDENT.read_text(encoding="utf-8")
        tree = ast.parse(source)
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.update(alias.name.split(".")[0] for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported.add(node.module.split(".")[0])
        self.assertLessEqual(imported,
                             {"__future__", "collections", "itertools", "json", "math", "sys"})
        self.assertNotIn("typeb", imported)
        self.assertNotIn("pathlib", imported)
        self.assertNotIn("open(", source)
        main_source = (ROOT /
                       "src/typeb/transport/area_six_descent_set_collisions.py").read_text(
                           encoding="utf-8")
        for text in (main_source, source):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("area_shape_low_order_target_audit", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["areas_proved_complete_at_every_order"], [0, 1, 2, 3])
        self.assertTrue(theorem["area_six_all_binary_fibers_classified"])
        self.assertTrue(theorem["area_six_exactly_classified_at_every_order"])
        self.assertFalse(theorem["area_six_complete_at_every_order"])
        self.assertFalse(theorem["area_seven_classified"])
        self.assertFalse(theorem["global_key_injective_claimed"])
        self.assertFalse(theorem["global_collision_classification_claimed"])
        for key in ("saved_target_coefficients_used", "solver_used",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])
        expected = {
            "area-six-descent-set-nonbinary.json": (9426804, ROUND195_SHA256),
            "area-five-descent-set-collisions.json": (10486517, ROUND194_SHA256),
            "area-four-descent-set-collisions.json": (2783564, ROUND193_SHA256),
            "area-three-descent-set-completeness.json": (907423, ROUND192_SHA256),
            "area-descent-set-completeness.json": (777463, ROUND191_SHA256),
            "durfee-square-fiber-obstruction.json": (30304, DURFEE_SHA256),
            "hawkes-self-conjugate-obstruction.json": (
                19376, "d52d0133943aeccbe2cd6bfedd9a66acedd4793fdf3ac8d192167f9282308f41"),
            "central-dyck-cell-fold.json": (
                413659, "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c"),
            "two-row-shape-partner-obstruction.json": (50341, ROUND188_SHA256),
            "area-shape-partner-obstruction.json": (58058, ROUND189_MAIN_SHA256),
            "area-shape-low-order-target-audit.json": (7128, ROUND189_AUDIT_SHA256),
            "area-shape-descent-partner-obstruction.json": (49720, ROUND190_SHA256),
        }
        for name, fixed in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual((len(raw), hashlib.sha256(raw).hexdigest()), fixed, name)

    def test_12_high_order_representatives_cover_every_binary_mechanism(self) -> None:
        expected_new = {"D_terminal_absorption", "S_terminal_absorption",
                        "H1_immediate_continuation", "H2_terminal_second_block",
                        "H3_chain_immediate_continuation", "H4_chain_terminal_absorption",
                        "H5_third_single_terminal_trigger"}
        for n in (50, 1000):
            with self.subTest(order=n):
                row = collisions.collision_high_order_boundary_replay(n)
                self.assertEqual(len(row["representatives"]), 36)
                self.assertEqual(len(row["representative_collision_classes"]), 11)
                self.assertEqual({pair["collision_kind"]
                                  for pair in row["selected_new_binary_pairs"]}, expected_new)
                self.assertEqual(len(row["selected_mixed_h_t_pairs"]), 3)
                self.assertEqual({member["family"] for member in row["representatives"]},
                                 set(nonbinary.FAMILIES))
                self.assertTrue(all(not member["strict_inverse_checked"]
                                    for member in row["representatives"]))


if __name__ == "__main__":
    unittest.main()
