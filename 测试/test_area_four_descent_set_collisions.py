#!/usr/bin/env python3
"""Focused Round 193 tests for exact area-four full-descent-set collisions."""
from __future__ import annotations

import ast
import hashlib
import itertools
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
from typeb.transport import area_four_descent_set_collisions as collisions

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/area-four-descent-set-collisions.json"
INDEPENDENT = ROOT / "测试/只读面积四递降集碰撞验证.py"
EXPECTED_SIZE = 2783564
EXPECTED_SHA256 = "5d6e63a8859535fc282c4791ef86839507ec107b4ae8154f2064bf462f341a46"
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


class Round193AreaFourDescentSetCollisionTests(unittest.TestCase):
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
        self.assertEqual(collisions.verify_witness()["metadata"]["round"], 193)
        self.assertFalse(self.result["metadata"]["target_file_read"])
        self.assertFalse(self.result["metadata"]["saved_target_compared"])
        self.assertFalse(self.result["metadata"]["solver_used"])

    def test_02_independent_standard_library_normal_and_optimized(self) -> None:
        for optimized in (False, True):
            with self.subTest(optimized=optimized):
                done = run_python("测试/只读面积四递降集碰撞验证.py",
                                  optimized=optimized, with_source=False)
                self.assertEqual(done.returncode, 0, done.stderr.decode())
                self.assertEqual(done.stderr, b"")
                self.assertEqual(done.stdout, self.raw)

    def test_03_complete_classification_and_exact_finite_censuses(self) -> None:
        expected_counts = [0, 1, 3, 8, 18, 36, 66, 113]
        total_paths = total_area_four = total_collisions = 0
        for n, expected_count in enumerate(expected_counts, 1):
            with self.subTest(order=n):
                rows = collisions.area_four_records(n)
                self.assertEqual(len(rows), collisions.area_four_path_count(n))
                self.assertEqual(len(rows), expected_count)
                self.assertEqual(sum(row["family"] == "four_corners" for row in rows),
                                 math.comb(n, 4))
                self.assertEqual(sum(row["family"] == "two_one_one" for row in rows),
                                 math.comb(n - 1, 2))
                self.assertEqual(sum(row["family"] == "one_two_one" for row in rows),
                                 math.comb(n - 1, 2))
                self.assertEqual(sum(row["family"] == "terminal_three_one" for row in rows),
                                 int(n >= 2))
                census = collisions.census_order(n)
                self.assertEqual(census["area_four_path_count"], expected_count)
                self.assertEqual(census["area_four_key_count"],
                                 expected_count - int(n >= 5))
                self.assertEqual(census["area_four_collision_class_count"], int(n >= 5))
                self.assertTrue(census["matches_complete_closed_form_classification"])
                self.assertTrue(census["exhaustive_for_this_order_only"])
                total_paths += census["all_paths_checked"]
                total_area_four += expected_count
                total_collisions += census["area_four_collision_class_count"]
        self.assertEqual((total_paths, total_area_four, total_collisions), (17576, 245, 4))

    def test_04_four_corner_A_and_terminal_words_and_inverses(self) -> None:
        checked = 0
        for n in (4, 5, 8, 12, 20):
            samples = sorted(set(itertools.combinations(range(min(n, 5)), 4)) |
                             ({(0, 1, 2, n - 1), (n - 4, n - 3, n - 2, n - 1)}
                              if n >= 4 else set()))
            for rows in samples:
                row = collisions.four_corner_record(n, rows)
                self.assertEqual(row["even_descent_positions"],
                                 [2 * r + 2 for r in rows if r < n - 1])
                self.assertEqual(collisions.decode_area_four_signature(
                    n, row["descent_positions"]), [("four_corners", rows)])
                checked += 1
        self.assertGreaterEqual(checked, 10)
        self.assertEqual(collisions.a_word(3, 0, 2), "NNNEEN")
        self.assertEqual(collisions.a_word(4, 0, 2), "NNNEENEE")
        self.assertEqual(collisions.a_word(6, 0, 4), "NNNEEENENNEE")
        self.assertEqual(collisions.b_word(3, 0, 1), "NNENNE")
        self.assertEqual(collisions.b_word(5, 0, 3), "NNEENENNNE")
        for n in tuple(range(2, 13)) + (20, 50):
            row = collisions.terminal_record(n, n <= 20)
            self.assertEqual(row["word"], "NE" * (n - 2) + "NNNN")
            self.assertEqual(row["descent_positions"],
                             collisions.odd_positions(1, 2 * n - 5))
            self.assertEqual(row["strict_partition"],
                             list(collisions.terminal_partition(n)))
        self.assertEqual(collisions.path_record("NNNN")["area"], 4)
        self.assertEqual(collisions.path_record("NNEE")["area"], 1)

    def test_05_A_and_B_signatures_codes_and_strict_inverse(self) -> None:
        checked_a = checked_b = 0
        for n in tuple(range(3, 13)) + (20, 50):
            for i in range(n - 2):
                for k in range(i + 2, n):
                    row = collisions.a_record(n, i, k, n <= 20)
                    self.assertEqual(row["descent_positions"],
                                     collisions.a_signature(n, i, k))
                    self.assertEqual(row["first_missing_odd_position"], 2 * i + 1)
                    self.assertIn(("two_one_one", (i, k)),
                                  collisions.decode_area_four_signature(
                                      n, row["descent_positions"]))
                    checked_a += 1
                for j in range(i + 1, n - 1):
                    row = collisions.b_record(n, i, j, n <= 20)
                    self.assertEqual(row["descent_positions"],
                                     collisions.b_signature(n, i, j))
                    self.assertEqual(row["odd_membership_code"],
                                     collisions.code_from_length_distance(n - i, j - i))
                    self.assertIn(("one_two_one", (i, j)),
                                  collisions.decode_area_four_signature(
                                      n, row["descent_positions"]))
                    if n <= 20:
                        self.assertEqual(strict.path_from_partition(
                            n, tuple(row["strict_partition"])), row["word"])
                    checked_b += 1
        self.assertEqual((checked_a, checked_b),
                         (sum(math.comb(n - 1, 2)
                              for n in tuple(range(3, 13)) + (20, 50)),) * 2)
        self.assertEqual(collisions.code_from_length_distance(3, 1), "001")
        self.assertEqual(collisions.code_from_length_distance(4, 1), "0010")
        self.assertEqual(collisions.code_from_length_distance(4, 2), "0001")
        self.assertEqual(collisions.code_from_length_distance(5, 1), "00101")
        self.assertEqual(collisions.code_from_length_distance(5, 2), "00010")
        self.assertEqual(collisions.code_from_length_distance(5, 3), "00101")

    def test_06_unique_collision_pair_and_suspension(self) -> None:
        for n in tuple(range(5, 21)) + (50, 1000):
            with self.subTest(order=n):
                pair = collisions.collision_pair_record(n)
                i = n - 5
                self.assertEqual(pair["index_i"], i)
                self.assertEqual(pair["odd_membership_code"], "00101")
                self.assertEqual(pair["code_distances"], [1, 3])
                self.assertEqual(pair["first"]["word"], "NE" * i + "NNENNEEENE")
                self.assertEqual(pair["second"]["word"], "NE" * i + "NNEENENNNE")
                expected = sorted(collisions.odd_positions(1, 2 * i - 1) +
                                  [2 * i + 2, 2 * i + 5, 2 * i + 9])
                self.assertEqual(pair["first"]["descent_positions"], expected)
                self.assertEqual(pair["second"]["descent_positions"], expected)
                self.assertEqual(pair["collision_class"]["fiber_size"], 2)
                self.assertEqual(collisions.decode_area_four_signature(n, expected),
                                 [("one_two_one", (i, i + 1)),
                                  ("one_two_one", (i, n - 2))])
        base = collisions.collision_pair_record(5, True)
        self.assertEqual(base["collision_class"], {
            "descent_positions": [2, 5, 9],
            "words": ["NNEENENNNE", "NNENNEEENE"], "fiber_size": 2,
        })
        for n in range(1, 5):
            self.assertEqual(collisions.collision_classes(collisions.area_four_records(n)), [])

    def test_07_decoder_rejects_invalid_or_non_area_four_signatures(self) -> None:
        valid_b = collisions.b_signature(6, 0, 2)
        valid_q = collisions.four_corner_record(5, (0, 1, 2, 3))["descent_positions"]
        invalid = [
            (5, []), (5, [2]), (5, [2, 4]), (5, [0, 2, 4, 6]),
            (5, [2, 4, 6, 12]), (6, valid_b[:-1]), (6, valid_b + [3]),
            (6, list(reversed(valid_b))), (5, valid_q + [9]),
            (5, valid_q + [1, 1]), (5, [1, 3, 5, 7, 9]),
        ]
        for n, signature in invalid:
            with self.subTest(order=n, signature=signature):
                with self.assertRaises(collisions.VerificationError):
                    collisions.decode_area_four_signature(n, signature)
        with self.assertRaises(collisions.VerificationError):
            collisions.decode_area_four_signature(1, [])
        for n in range(2, 13):
            rows = collisions.area_four_records(n)
            for row in rows:
                decoded = collisions.decode_area_four_signature(n, row["descent_positions"])
                self.assertLessEqual(len(decoded), 2)
                self.assertIn((row["family"], tuple(row["parameters"])), decoded)

    def test_08_formula_totals_and_high_order_boundary_scope(self) -> None:
        formulas = self.result["closed_form_area_four_replays"]
        self.assertEqual([row["order"] for row in formulas],
                         list(tuple(range(1, 13)) + (20,)))
        self.assertEqual(sum(row["area_four_path_count"] for row in formulas), 6926)
        self.assertEqual(sum(row["collision_class_count"] for row in formulas), 9)
        self.assertTrue(all(row["closed_form_replay_not_full_path_enumeration"] and
                            row["closed_form_replay_not_the_arbitrary_order_proof"]
                            for row in formulas))
        pairs = self.result["closed_form_collision_replays"]
        self.assertEqual([row["order"] for row in pairs],
                         list(tuple(range(5, 13)) + (20, 50, 1000)))
        self.assertEqual(sum(2 for _ in pairs), 22)
        high = self.result["high_order_boundary_replays"]
        self.assertEqual([row["order"] for row in high], [50, 1000])
        self.assertEqual([row["arithmetic_area_four_path_count"] for row in high],
                         [232653, 41418121753])
        self.assertEqual([row["arithmetic_area_four_key_count"] for row in high],
                         [232652, 41418121752])
        self.assertEqual(sum(len(row["representatives"]) for row in high), 28)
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
            "src/typeb/transport/area_four_descent_set_collisions.py", "--verify",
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
        for claim in registry["claims"][17:20]:
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_SHA256)
            self.assertFalse(claim["reads_target_coefficients"])
        self.assertEqual(registry["claims"][17]["depends_on"], ["T059", "T302"])
        self.assertEqual(registry["claims"][18]["depends_on"], ["T302", "T304"])
        self.assertEqual(registry["claims"][19]["depends_on"],
                         ["T300", "T303", "T304", "T305"])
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
        document = (ROOT / "文档/定理/面积四递降集碰撞分类.md").read_text(encoding="utf-8")
        for text in (
            "第199节", "定理199.1", "引理199.4", "定理199.7", "00101",
            "不是 partner 不存在证明", "不自动开始第194轮",
        ):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读面积四递降集碰撞验证.py")', quick)
        self.assertIn('run("src/typeb/transport/area_four_descent_set_collisions.py", "--verify")', quick)
        for path, text in (
            (ROOT / "README.md", "当前正式成果到第205轮"),
            (ROOT / "README.md", "当前正式成果到第186轮"),
            (ROOT / "成果02.md", "第193轮"),
            (ROOT / "文档/路线图02.md", "当前全局路线裁决（第205轮）"),
            (ROOT / "文档/定理/README02.md", "面积四递降集碰撞分类.md"),
            (ROOT / "文档/复现02.md", "第193轮聚焦验收记录"),
            (ROOT / "思维过程/第193轮-2026-12-07.md", "第193轮"),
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
                       "src/typeb/transport/area_four_descent_set_collisions.py").read_text(
                           encoding="utf-8")
        for text in (main_source, source):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("area_shape_low_order_target_audit", text)
            self.assertNotRegex(text, r"\b(?:z3|sympy|scipy|pysat)\b")
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["areas_proved_complete_at_every_order"], [0, 1, 2, 3])
        self.assertTrue(theorem["area_four_exactly_classified_at_every_order"])
        self.assertFalse(theorem["area_four_complete_at_every_order"])
        self.assertFalse(theorem["global_key_injective_claimed"])
        self.assertFalse(theorem["global_collision_classification_claimed"])
        for key in ("saved_target_coefficients_used", "solver_used",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(self.result["summary"][key])
        expected = {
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
