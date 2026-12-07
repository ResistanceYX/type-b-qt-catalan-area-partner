#!/usr/bin/env python3
"""Focused Round 195 tests for area-six nonbinary full-descent-set fibers."""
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

from typeb.rowmotion import global_strict_partition as strict
from typeb.transport import area_six_descent_set_nonbinary as nonbinary

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/area-six-descent-set-nonbinary.json"
INDEPENDENT = ROOT / "测试/只读面积六非二元碰撞验证.py"
EXPECTED_SIZE = 9426804
EXPECTED_SHA256 = "d1f7b2e368d9fe7030564841cc4acb9a73e7c91fff83a0f66b034fe4a9990390"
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


class Round195AreaSixNonbinaryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)

    def test_01_fixed_witness_and_complete_rebuild(self) -> None:
        self.assertEqual(len(self.raw), EXPECTED_SIZE)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(self.raw, nonbinary.canonical_bytes(self.result))
        rebuilt = nonbinary.build_analysis()
        self.assertEqual(rebuilt, self.result)
        self.assertEqual(nonbinary.canonical_bytes(rebuilt), self.raw)
        self.assertEqual(nonbinary.verify_witness()["metadata"]["round"], 195)
        self.assertFalse(self.result["metadata"]["target_file_read"])
        self.assertFalse(self.result["metadata"]["saved_target_compared"])
        self.assertFalse(self.result["metadata"]["solver_used"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积六非二元碰撞验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_seven_families_and_complete_finite_censuses(self) -> None:
        expected_counts = [0, 0, 2, 7, 20, 50, 113, 235, 456]
        expected_keys = [0, 0, 2, 7, 20, 47, 102, 214, 423]
        total_paths = total_area_six = total_collisions = 0
        for n, expected_count in enumerate(expected_counts, 1):
            with self.subTest(order=n):
                rows = nonbinary.area_six_records(n)
                self.assertEqual(len(rows), nonbinary.area_six_path_count(n))
                self.assertEqual(len(rows), expected_count)
                self.assertEqual(nonbinary.family_counts(rows),
                                 nonbinary.expected_family_counts(n))
                census = nonbinary.census_order(n)
                self.assertEqual(census["area_six_path_count"], expected_count)
                self.assertEqual(census["area_six_key_count_in_this_replay"],
                                 expected_keys[n - 1])
                self.assertTrue(census["matches_complete_closed_form_classification"])
                self.assertTrue(census["exhaustive_for_this_order_only"])
                total_paths += census["all_paths_checked"]
                total_area_six += expected_count
                total_collisions += census["collision_class_count"]
        self.assertEqual((total_paths, total_area_six, total_collisions),
                         (66196, 883, 67))

    def test_04_uniform_words_strict_inverses_and_losses(self) -> None:
        checked = 0
        for n in (3, 4, 5, 6, 8, 12):
            for row in nonbinary.area_six_records(n):
                partition = tuple(row["strict_partition"])
                self.assertEqual(strict.path_from_partition(n, partition), row["word"])
                self.assertEqual(strict.root_filter_partition(n, row["word"]), partition)
                delta = nonbinary.staircase(n)
                expected_loss = [delta[i] - (partition[i] if i < len(partition) else 0)
                                 for i in range(n)]
                self.assertEqual(row["loss_vector"], expected_loss)
                self.assertEqual(sum(expected_loss), 6)
                checked += 1
        self.assertEqual(checked, sum(nonbinary.area_six_path_count(n)
                                      for n in (3, 4, 5, 6, 8, 12)))
        self.assertEqual(nonbinary.triple_word(3, 0), "NNNNEE")
        self.assertEqual(nonbinary.exceptional_word(3), "NNNENN")
        self.assertEqual(nonbinary.terminal_word(4, 0, 1), "NNENENNN")

    def test_05_zero_formulas_and_complete_decoder(self) -> None:
        for n in range(3, 13):
            for row in nonbinary.area_six_records(n):
                signature = row["descent_positions"]
                decoded = nonbinary.decode_area_six_signature(n, signature)
                self.assertLessEqual(len(decoded), 3)
                self.assertIn((row["family"], tuple(row["parameters"])), decoded)
                self.assertEqual(row["odd_zero_rows"],
                                 nonbinary.odd_zero_rows(n, signature))
                if row["family"] == "three_two_one":
                    i = row["parameters"][0]
                    self.assertEqual(row["even_descent_positions"], [2 * i + 4])
                    self.assertEqual(row["odd_zero_rows"],
                                     list(range(i, min(i + 3, n - 1) + 1)))
                if row["family"] == "terminal_two_three_one":
                    self.assertEqual(row["even_descent_positions"], [])
                    self.assertEqual(row["odd_zero_rows"], [n - 3, n - 1])
        terminal = nonbinary.terminal_signature(4, 0, 1)
        self.assertEqual(terminal, [2, 4])
        self.assertEqual(nonbinary.decode_area_six_signature(4, terminal),
                         [("terminal_three_one_two_singles", (0, 1))])

    def test_06_unique_triple_suspension_and_mixed_pairs(self) -> None:
        for n in (9, 10, 11, 12, 16, 50, 1000):
            triple = nonbinary.unique_nonbinary_collision_record(n)
            self.assertEqual(triple["collision_class"]["fiber_size"], 3)
            self.assertEqual(triple["ordinary_single_rows"], [n - 9, n - 6, n - 3])
            self.assertEqual(triple["heavy_rows"], [n - 8, n - 5, n - 2])
            for member in triple["members"]:
                base = nonbinary.heavy_word(9, member["heavy_row"] - (n - 9), (0, 3, 6))
                self.assertEqual(member["word"], "NE" * (n - 9) + base)
        base = nonbinary.unique_nonbinary_collision_record(9, True)
        self.assertEqual(base["collision_class"], {
            "descent_positions": [2, 5, 8, 11, 14, 17],
            "words": ["NNEENENNEENENNENNE", "NNEENENNENNEENEENE",
                      "NNENNEENEENENNEENE"],
            "fiber_size": 3,
        })
        total = 0
        for n in tuple(range(6, 13)) + (16,):
            pairs = nonbinary.expected_mixed_h_t_pairs(n)
            self.assertEqual(len(pairs), n - 4)
            self.assertEqual(sum(pair["collision_kind"] == "terminal_bridge"
                                 for pair in pairs), 1)
            self.assertEqual(sum(pair["collision_kind"] == "terminal_sweep"
                                 for pair in pairs), n - 5)
            total += len(pairs)
        self.assertEqual(total, 47)
        for n in (50, 1000):
            high = nonbinary.high_order_boundary_replay(n)
            self.assertEqual(len(high["representatives"]), 22)
            self.assertEqual(len(high["selected_mixed_h_t_pairs"]), 3)

    def test_07_decoder_rejects_invalid_or_non_area_six_signatures(self) -> None:
        valid_h = nonbinary.heavy_signature(7, 1, (3, 4, 6))
        valid_d = nonbinary.double_signature(6, 1, 4)
        valid_q = nonbinary.six_corner_signature(6, (0, 1, 2, 3, 4, 5))
        valid_t = nonbinary.terminal_signature(4, 0, 1)
        invalid = [
            (5, []), (5, [2]), (5, [2, 8]), (6, [0, 2, 4]),
            (6, [1, 3, 9]), (6, [2, 4, 6, 8, 10, 12]), (6, valid_d[:-2]),
            (7, sorted(valid_h + [9])), (7, list(reversed(valid_h))),
            (6, valid_q + [9]), (6, valid_q + [1, 1]),
            (4, valid_t[:-1]), (5, [1, 3, 5, 7, 9]),
        ]
        for n, signature in invalid:
            with self.subTest(order=n, signature=signature):
                with self.assertRaises(nonbinary.VerificationError):
                    nonbinary.decode_area_six_signature(n, signature)
        with self.assertRaises(nonbinary.VerificationError):
            nonbinary.decode_area_six_signature(2, [])

    def test_08_formula_totals_and_high_order_boundary_scope(self) -> None:
        formulas = self.result["closed_form_area_six_replays"]
        self.assertEqual([row["order"] for row in formulas],
                         list(tuple(range(1, 13)) + (16,)))
        self.assertEqual(sum(row["area_six_path_count"] for row in formulas), 19456)
        self.assertEqual(sum(row["collision_class_count"] for row in formulas), 478)
        self.assertEqual(sum(row["nonbinary_collision_class_count"]
                             for row in formulas), 5)
        self.assertTrue(all(row["closed_form_replay_not_full_path_enumeration"] and
                            row["closed_form_replay_not_the_arbitrary_order_proof"]
                            for row in formulas))
        self.assertEqual(len(self.result["mixed_h_t_collision_replays"]), 47)
        high = self.result["high_order_boundary_replays"]
        self.assertEqual([row["order"] for row in high], [50, 1000])
        self.assertEqual([row["arithmetic_area_six_path_count"] for row in high],
                         [16742765, 1368338306807515])
        self.assertEqual(sum(len(row["representatives"]) for row in high), 44)
        for row in high:
            self.assertFalse(row["full_fiber_enumerated"])
            self.assertFalse(row["strict_partition_bijection_replayed_at_this_order"])
            self.assertFalse(row["arbitrary_order_total_key_count_computed"])
            self.assertTrue(all(not item["strict_inverse_checked"]
                                for item in row["representatives"]))

    def test_09_write_protection_tampering_and_optimized_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            nonbinary.write_new(self.result, path)
            with self.assertRaises(nonbinary.VerificationError):
                nonbinary.write_new(self.result, path)
            changed = json.loads(path.read_text(encoding="utf-8"))
            changed["summary"]["original_problem_solved"] = True
            path.write_bytes(nonbinary.canonical_bytes(changed))
            with self.assertRaises(nonbinary.VerificationError):
                nonbinary.verify_witness(path)
        optimized = run_python(
            "src/typeb/transport/area_six_descent_set_nonbinary.py", "--verify",
            optimized=True,
        )
        self.assertEqual(optimized.returncode, 2)

    def test_10_registry_combined_counts_and_witness_attribution(self) -> None:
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
        self.assertEqual(registry["snapshot"]["through_round"], 195)
        self.assertEqual(registry["snapshot"]["base_through_round"], 186)
        self.assertEqual([claim["id"] for claim in registry["claims"]],
                         [f"T{number}" for number in range(287, 313)])
        self.assertTrue(all(not claim["conditional_target"] for claim in registry["claims"]))
        for index, claim in enumerate(registry["claims"]):
            self.assertEqual(claim["reads_target_coefficients"], index == 7)
        for claim in registry["claims"][23:26]:
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
            self.assertFalse(claim["reads_target_coefficients"])
        self.assertEqual(registry["claims"][23]["depends_on"], ["T302", "T307"])
        self.assertEqual(registry["claims"][24]["depends_on"], ["T310"])
        self.assertEqual(registry["claims"][25]["depends_on"],
                         ["T300", "T307", "T310", "T311"])
        checked = run_python("测试/检查登记02.py")
        self.assertEqual(checked.returncode, 0, checked.stderr.decode())
        report = json.loads(checked.stdout)
        self.assertEqual((report["combined_claims"],
                          report["segment_witness_hash_records_checked"]), (326, 26))
        base_checked = run_python("测试/检查登记.py")
        self.assertEqual(base_checked.returncode, 0, base_checked.stderr.decode())
        base_report = json.loads(base_checked.stdout)
        self.assertEqual((base_report["claims_checked"],
                          base_report["witness_hash_records_checked"]), (300, 294))

    def test_11_documentation_navigation_and_quick_entries(self) -> None:
        document = (ROOT / "文档/定理/面积六非二元碰撞分类.md").read_text(encoding="utf-8")
        for text in (
            "第201节", "定理201.1", "引理201.5", "定理201.8", "n-4",
            "不是 partner 不存在证明", "不自动开始第196轮",
        ):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读面积六非二元碰撞验证.py")', quick)
        self.assertIn('run("src/typeb/transport/area_six_descent_set_nonbinary.py", "--verify")', quick)
        for path, text in (
            (ROOT / "README.md", "当前正式成果到第195轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第195轮"),
            (ROOT / "文档/路线图02.md", "当前全局路线裁决（第195轮）"),
            (ROOT / "文档/定理/README02.md", "面积六非二元碰撞分类.md"),
            (ROOT / "文档/复现02.md", "第195轮聚焦验收记录"),
            (ROOT / "思维过程/第195轮-2026-12-07.md", "第195轮"),
        ):
            self.assertIn(text, path.read_text(encoding="utf-8"), str(path))

    def test_12_target_separation_scope_and_old_witness_hashes(self) -> None:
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
                       "src/typeb/transport/area_six_descent_set_nonbinary.py").read_text(
                           encoding="utf-8")
        for text in (main_source, source):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("area_shape_low_order_target_audit", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["areas_proved_complete_at_every_order"], [0, 1, 2, 3])
        self.assertTrue(theorem["area_six_nonbinary_fibers_exactly_classified_at_every_order"])
        self.assertFalse(theorem["area_six_all_binary_fibers_classified"])
        self.assertFalse(theorem["area_six_complete_at_every_order"])
        self.assertFalse(theorem["global_key_injective_claimed"])
        self.assertFalse(theorem["global_collision_classification_claimed"])
        for key in ("saved_target_coefficients_used", "solver_used",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])
        expected = {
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


if __name__ == "__main__":
    unittest.main()
