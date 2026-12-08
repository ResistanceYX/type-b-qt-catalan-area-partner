#!/usr/bin/env python3
"""Focused Round 194 tests for exact area-five full-descent-set collisions."""
from __future__ import annotations

import ast
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

from typeb.rowmotion import global_strict_partition as strict
from typeb.transport import area_five_descent_set_collisions as collisions

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/area-five-descent-set-collisions.json"
INDEPENDENT = ROOT / "测试/只读面积五递降集碰撞验证.py"
EXPECTED_SIZE = 10486517
EXPECTED_SHA256 = "7f1e660783fe247841c09dc166429549786678d50b871f0d2f950c05ea1519bd"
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


class Round194AreaFiveDescentSetCollisionTests(unittest.TestCase):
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
        self.assertEqual(collisions.verify_witness()["metadata"]["round"], 194)
        self.assertFalse(self.result["metadata"]["target_file_read"])
        self.assertFalse(self.result["metadata"]["saved_target_compared"])
        self.assertFalse(self.result["metadata"]["solver_used"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积五递降集碰撞验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_complete_classification_and_exact_finite_censuses(self) -> None:
        expected_counts = [0, 0, 2, 7, 19, 44, 91, 173]
        expected_keys = [0, 0, 2, 7, 18, 40, 85, 165]
        total_paths = total_area_five = total_collisions = 0
        for n, expected_count in enumerate(expected_counts, 1):
            with self.subTest(order=n):
                rows = collisions.area_five_records(n)
                self.assertEqual(len(rows), collisions.area_five_path_count(n))
                self.assertEqual(len(rows), expected_count)
                self.assertEqual(collisions.family_counts(rows), {
                    "five_corners": collisions.binomial(n, 5),
                    "two_one_one_one": 3 * collisions.binomial(n - 1, 3),
                    "two_two_one": max(0, n - 2),
                    "terminal_three_one_one": max(0, n - 2),
                })
                census = collisions.census_order(n)
                self.assertEqual(census["area_five_path_count"], expected_count)
                self.assertEqual(census["area_five_key_count"], expected_keys[n - 1])
                self.assertTrue(census["matches_complete_closed_form_classification"])
                self.assertTrue(census["exhaustive_for_this_order_only"])
                total_paths += census["all_paths_checked"]
                total_area_five += expected_count
                total_collisions += census["area_five_collision_class_count"]
        self.assertEqual((total_paths, total_area_five, total_collisions), (17576, 336, 19))

    def test_04_uniform_words_strict_inverses_and_losses(self) -> None:
        checked = 0
        for n in (3, 4, 5, 6, 8, 12, 20):
            for row in collisions.area_five_records(n):
                partition = tuple(row["strict_partition"])
                self.assertEqual(strict.path_from_partition(n, partition), row["word"])
                self.assertEqual(strict.root_filter_partition(n, row["word"]), partition)
                delta = collisions.staircase(n)
                expected_loss = [delta[i] - (partition[i] if i < len(partition) else 0)
                                 for i in range(n)]
                self.assertEqual(row["loss_vector"], expected_loss)
                self.assertEqual(sum(expected_loss), 5)
                checked += 1
        self.assertEqual(checked, sum(collisions.area_five_path_count(n)
                                      for n in (3, 4, 5, 6, 8, 12, 20)))
        self.assertEqual(collisions.double_word(3, 0), "NNNENE")
        self.assertEqual(collisions.terminal_word(3, 0), "NNENNN")
        self.assertEqual(collisions.terminal_word(5, 2), "NENENNENNN")

    def test_05_zero_formulas_and_complete_decoder(self) -> None:
        for n in range(3, 13):
            for row in collisions.area_five_records(n):
                signature = row["descent_positions"]
                decoded = collisions.decode_area_five_signature(n, signature)
                self.assertLessEqual(len(decoded), 2)
                self.assertIn((row["family"], tuple(row["parameters"])), decoded)
                zeros = collisions.odd_zero_rows(n, signature)
                if row["family"] == "two_two_one":
                    i = row["parameters"][0]
                    self.assertEqual(row["even_descent_positions"], [])
                    self.assertEqual(zeros, [n - 3] if i == n - 3 else [i, i + 3])
                if row["family"] == "terminal_three_one_one":
                    k = row["parameters"][0]
                    self.assertEqual(row["even_descent_positions"], [2 * k + 2])
                    self.assertEqual(zeros, [n - 3, n - 2, n - 1] if k == n - 3
                                     else [k, k + 1, n - 2, n - 1])

    def test_06_exact_collision_families_and_suspension(self) -> None:
        total = 0
        for n in tuple(range(5, 13)) + (20,):
            pairs = collisions.expected_collision_pairs(n)
            self.assertEqual(len(pairs), collisions.area_five_collision_class_count(n))
            self.assertTrue(all(pair["collision_class"]["fiber_size"] == 2 for pair in pairs))
            self.assertEqual(sum(pair["collision_kind"] == "mixed" for pair in pairs), 1)
            self.assertEqual(sum(pair["collision_kind"] == "moving_pair" for pair in pairs),
                             max(0, n - 5))
            self.assertEqual(sum(pair["collision_kind"] == "terminal_sweep" for pair in pairs),
                             max(0, n - 5))
            self.assertEqual(sum(pair["collision_kind"] == "terminal_exception" for pair in pairs),
                             int(n >= 6))
            total += len(pairs)
            mixed = collisions.collision_pair_record(n, "mixed")
            self.assertEqual(mixed["first"]["word"],
                             "NE" * (n - 5) + "NNEENENNNN")
            self.assertEqual(mixed["second"]["word"],
                             "NE" * (n - 5) + "NNENNEEENN")
        self.assertEqual(total, 103)
        base = collisions.collision_pair_record(5, "mixed", check_strict_inverse=True)
        self.assertEqual(base["collision_class"], {
            "descent_positions": [2, 5],
            "words": ["NNEENENNNN", "NNENNEEENN"], "fiber_size": 2,
        })
        for n in (50, 1000):
            high = collisions.high_order_boundary_replay(n)
            self.assertEqual(len(high["representative_collision_classes"]), 6)

    def test_07_decoder_rejects_invalid_or_non_area_five_signatures(self) -> None:
        valid_h = collisions.heavy_signature(6, 1, (3, 4))
        valid_d = collisions.double_signature(5, 2)
        valid_q = collisions.five_corner_signature(5, (0, 1, 2, 3, 4))
        invalid = [
            (5, []), (5, [2]), (5, [2, 4]), (5, [0, 2, 4, 6]),
            (5, [2, 4, 6, 12]), (5, valid_d[:-1]), (6, sorted(valid_h + [3])),
            (6, list(reversed(valid_h))), (5, valid_q + [9]),
            (5, valid_q + [1, 1]), (5, [1, 3, 5, 7, 9]),
        ]
        for n, signature in invalid:
            with self.subTest(order=n, signature=signature):
                with self.assertRaises(collisions.VerificationError):
                    collisions.decode_area_five_signature(n, signature)
        with self.assertRaises(collisions.VerificationError):
            collisions.decode_area_five_signature(2, [])

    def test_08_formula_totals_and_high_order_boundary_scope(self) -> None:
        formulas = self.result["closed_form_area_five_replays"]
        self.assertEqual([row["order"] for row in formulas],
                         list(tuple(range(1, 13)) + (20,)))
        self.assertEqual(sum(row["area_five_path_count"] for row in formulas), 21758)
        self.assertEqual(sum(row["collision_class_count"] for row in formulas), 103)
        self.assertTrue(all(row["closed_form_replay_not_full_path_enumeration"] and
                            row["closed_form_replay_not_the_arbitrary_order_proof"]
                            for row in formulas))
        pairs = self.result["closed_form_collision_replays"]
        self.assertEqual(len(pairs), 103)
        high = self.result["high_order_boundary_replays"]
        self.assertEqual([row["order"] for row in high], [50, 1000])
        self.assertEqual([row["arithmetic_area_five_path_count"] for row in high],
                         [2174128, 8250788257693])
        self.assertEqual([row["arithmetic_area_five_key_count"] for row in high],
                         [2174036, 8250788255701])
        self.assertEqual(sum(len(row["representatives"]) for row in high), 40)
        for row in high:
            self.assertFalse(row["full_fiber_enumerated"])
            self.assertFalse(row["strict_partition_bijection_replayed_at_this_order"])
            self.assertTrue(all(not item["strict_inverse_checked"]
                                for item in row["representatives"]))

    def test_09_write_protection_tampering_and_optimized_refusal(self) -> None:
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
            "src/typeb/transport/area_five_descent_set_collisions.py", "--verify",
            optimized=True,
        )
        self.assertEqual(optimized.returncode, 2)

    def test_10_registry_combined_counts_and_witness_attribution(self) -> None:
        base_path = ROOT / "主张登记.yaml"
        overview_path = ROOT / "成果.md"
        self.assertEqual(hashlib.sha256(base_path.read_bytes()).hexdigest(), BASE_REGISTRY_SHA256)
        self.assertEqual(hashlib.sha256(overview_path.read_bytes()).hexdigest(), BASE_OVERVIEW_SHA256)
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
        for claim in registry["claims"][20:23]:
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
            self.assertFalse(claim["reads_target_coefficients"])
        self.assertEqual(registry["claims"][20]["depends_on"], ["T302", "T304"])
        self.assertEqual(registry["claims"][21]["depends_on"], ["T302", "T307"])
        self.assertEqual(registry["claims"][22]["depends_on"], ["T300", "T307", "T308"])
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

    def test_11_documentation_navigation_and_quick_entries(self) -> None:
        document = (ROOT / "文档/定理/面积五递降集碰撞分类.md").read_text(encoding="utf-8")
        for text in (
            "第200节", "定理200.1", "引理200.4", "定理200.6", "2n-8",
            "不是 partner 不存在证明", "不自动开始第195轮",
        ):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读面积五递降集碰撞验证.py")', quick)
        self.assertIn('run("src/typeb/transport/area_five_descent_set_collisions.py", "--verify")', quick)
        for path, text in (
            (ROOT / "README.md", "当前正式成果到第205轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第194轮"),
            (ROOT / "文档/路线图02.md", "当前全局路线裁决（第205轮）"),
            (ROOT / "文档/定理/README02.md", "面积五递降集碰撞分类.md"),
            (ROOT / "文档/复现02.md", "第194轮聚焦验收记录"),
            (ROOT / "思维过程/第194轮-2026-12-07.md", "第194轮"),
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
        self.assertLessEqual(imported, {"__future__", "collections", "itertools", "json", "math", "sys"})
        self.assertNotIn("typeb", imported)
        self.assertNotIn("pathlib", imported)
        self.assertNotIn("open(", source)
        main_source = (ROOT /
                       "src/typeb/transport/area_five_descent_set_collisions.py").read_text(
                           encoding="utf-8")
        for text in (main_source, source):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("area_shape_low_order_target_audit", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["areas_proved_complete_at_every_order"], [0, 1, 2, 3])
        self.assertTrue(theorem["area_five_exactly_classified_at_every_order"])
        self.assertFalse(theorem["area_five_complete_at_every_order"])
        self.assertFalse(theorem["global_key_injective_claimed"])
        self.assertFalse(theorem["global_collision_classification_claimed"])
        for key in ("saved_target_coefficients_used", "solver_used",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])
        expected = {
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
