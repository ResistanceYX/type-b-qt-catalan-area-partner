#!/usr/bin/env python3
"""第174轮聚焦验收：Simion 对角布尔块面积、秩与覆盖差分。"""
from __future__ import annotations

import hashlib
import importlib.util
import itertools
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import simion_diagonal_boolean_area as sb

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "simion-diagonal-boolean-area.json"
INDEPENDENT = ROOT / "测试" / "只读Simion对角布尔面积验证.py"
EXPECTED_HASH = "26d0a4fa74bca42787bb2ce566ede6bc8d20820804d8e3748eb04b05cb15d802"


def environment() -> dict[str, str]:
    env = os.environ.copy()
    old = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(ROOT / "src") + (os.pathsep + old if old else "")
    return env


def independent_module():
    spec = importlib.util.spec_from_file_location("round174_independent", INDEPENDENT)
    if spec is None or spec.loader is None:
        raise RuntimeError("cannot load independent verifier")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Round174Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.saved = json.loads(WITNESS.read_bytes())
        cls.orders = [sb.verify_order(n) for n in range(1, 7)]
        cls.diagonal_orders = [sb.verify_diagonal_order(n) for n in range(1, 11)]

    def test_01_compact_area_hand_examples_and_negative_descent(self) -> None:
        examples = {
            (2, 3, -1): 3,
            (3, 2, -1): 4,
            (2, -1, 3): 2,
            (1, -2, 3): 3,
            (-1, 2, 3): 1,
            (1, 2, 3): 0,
        }
        for w, expected in examples.items():
            self.assertTrue(kd.is_noncrossing(w))
            self.assertEqual(sb.transported_area(w), expected)
            self.assertEqual(sb.compact_area(w), expected)
        for n in range(1, 7):
            for w in kd.nc_elements(n):
                negative = sb.negative_absolute_values(w)
                self.assertEqual(negative, tuple(sorted(negative, reverse=True)))
                self.assertEqual(sb.compact_area(w), sb.transported_area(w))

    def test_02_bracket_root_zero_block_and_inverse_extraction(self) -> None:
        independent = independent_module()
        self.assertEqual(sb.pair_to_element(1, (), ()), (-1,))
        self.assertEqual(sb.pair_to_element(1, (1,), (1,)), (1,))
        for n in range(1, 6):
            universe = tuple(range(1, n + 1))
            seen = set()
            for size in range(n + 1):
                for L in itertools.combinations(universe, size):
                    for R in itertools.combinations(universe, size):
                        w = sb.pair_to_element(n, L, R)
                        self.assertTrue(kd.is_noncrossing(w))
                        self.assertEqual(independent.extract_pair(w), (L, R))
                        self.assertEqual(kd.reflection_length(w), n - size)
                        seen.add(w)
            self.assertEqual(len(seen), math.comb(2 * n, n))

    def test_03_diagonal_one_line_and_arbitrary_order_area_replay(self) -> None:
        for n in range(1, 51):
            for rank in range(1, n + 1):
                for maximum in range(rank, n + 1):
                    T = tuple(range(maximum - rank + 1, maximum + 1))
                    w = sb.diagonal_element_from_complement(n, T)
                    self.assertEqual(w[-1] if maximum == n and rank == 1 else w[maximum - 1],
                                     -T[0])
                    self.assertEqual(sb.diagonal_area_from_complement(T), 2 * maximum - rank)
                    self.assertEqual(sb.transported_area(w), 2 * maximum - rank)
                    self.assertEqual(kd.reflection_length(w), rank)
            self.assertEqual(sb.diagonal_element(n, tuple(range(1, n + 1))),
                             tuple(range(1, n + 1)))

    def test_04_cover_delta_cases_and_top_two_signs(self) -> None:
        self.assertEqual(sb.diagonal_cover_delta((1,), 1), -1)
        self.assertEqual(sb.diagonal_cover_delta((3,), 3), -5)
        self.assertEqual(sb.diagonal_cover_delta((1, 3, 5), 1), 1)
        self.assertEqual(sb.diagonal_cover_delta((1, 3, 5), 3), 1)
        self.assertEqual(sb.diagonal_cover_delta((1, 3, 5), 5), -3)
        for n in range(2, 51):
            T = frozenset(range(1, n + 1))
            coarse = sb.diagonal_element(n, set())
            self.assertEqual(sb.transported_area(coarse), n)
            for i in range(1, n + 1):
                fine = sb.diagonal_element(n, {i})
                expected = 1 if i < n else -1
                self.assertEqual(sb.diagonal_cover_delta(T, i), expected)
                self.assertEqual(sb.transported_area(fine) - sb.transported_area(coarse), expected)

    def test_05_joint_generating_function_and_rank_marginals(self) -> None:
        for n in range(1, 101):
            formula = sb.joint_formula_histogram(n)
            self.assertEqual(sum(formula.values()), 2 ** n)
            for rank in range(n + 1):
                coefficient = sum(count for (area, r), count in formula.items() if r == rank)
                self.assertEqual(coefficient, math.comb(n, rank))
            for maximum in range(1, n + 1):
                for rank in range(1, maximum + 1):
                    self.assertGreaterEqual(math.comb(maximum - 1, rank - 1), 0)
        expected_n3 = {(0, 0): 1, (1, 1): 1, (3, 1): 1, (5, 1): 1,
                       (2, 2): 1, (4, 2): 2, (3, 3): 1}
        self.assertEqual(dict(sb.joint_formula_histogram(3)), expected_n3)

    def test_06_order_three_records_and_order_four_top_records(self) -> None:
        rows = self.saved["order_three_diagonal_records"]
        self.assertEqual([row["area"] for row in rows], [3, 4, 4, 2, 5, 3, 1, 0])
        self.assertEqual([row["rank"] for row in rows], [3, 2, 2, 2, 1, 1, 1, 0])
        self.assertEqual(rows[0]["w"], [2, 3, -1])
        self.assertEqual(rows[2]["w"], [3, 2, -1])
        self.assertEqual(rows[3]["w"], [2, -1, 3])
        top = self.saved["order_four_top_cover_records"]
        self.assertEqual([row["coarse_area"] for row in top], [4] * 4)
        self.assertEqual([row["fine_area"] for row in top], [5, 5, 5, 3])
        self.assertEqual([row["fine_minus_coarse"] for row in top], [1, 1, 1, -1])

    def test_07_exhaustive_nc_pair_and_compact_area_census(self) -> None:
        self.assertEqual([row["nc_count"] for row in self.orders], [2, 6, 20, 70, 252, 924])
        self.assertEqual([row["signed_permutations_scanned"] for row in self.orders],
                         [2, 8, 48, 384, 3840, 46080])
        for row in self.orders:
            self.assertEqual(row["pair_nc_bijection_checks"], row["nc_count"])
            self.assertEqual(row["pair_rank_checks"], row["nc_count"])
            self.assertEqual(row["negative_absolute_value_strict_descent_checks"], row["nc_count"])
            self.assertEqual(row["compact_area_matches_direct_rev_checks"], row["nc_count"])
            self.assertEqual(row["diagonal_pair_interface_checks"], 2 ** row["order"])
        self.assertEqual(sum(row["nc_count"] for row in self.orders), 1274)
        self.assertEqual(sum(row["signed_permutations_scanned"] for row in self.orders), 50362)

    def test_08_diagonal_exhaustive_census_and_cover_counts(self) -> None:
        self.assertEqual(sum(row["diagonal_elements_checked"] for row in self.diagonal_orders), 2046)
        self.assertEqual(sum(row["cover_edges_checked"] for row in self.diagonal_orders), 9217)
        for n, row in enumerate(self.diagonal_orders, 1):
            self.assertEqual(row["diagonal_elements_checked"], 2 ** n)
            self.assertEqual(row["cover_edges_checked"], n * 2 ** (n - 1))
            self.assertTrue(row["joint_formula_matches"])
            self.assertEqual(row["zero_delta_cover_edges"], 0)
            self.assertEqual(sum(count for area, rank, count in row["joint_histogram"]), 2 ** n)
            self.assertEqual(sum(count for delta, count in row["cover_delta_histogram"]),
                             n * 2 ** (n - 1))
        replay = self.saved["formula_replay"]
        self.assertEqual(replay["representative_cells_checked"], 22100)
        self.assertEqual(replay["top_edges_checked"], 1275)
        self.assertEqual(replay["joint_total_identity_checks"], 50)
        self.assertEqual(replay["rank_marginal_identity_checks"], 1325)

    def test_09_scope_refinement_is_not_a_general_parent_theorem(self) -> None:
        self.assertFalse(self.saved["summary"]["general_parent_block_law_promoted_to_theorem"])
        self.assertIn("not promoted", self.saved["arbitrary_order_results"]["scope"])
        self.assertIn("two-point", self.saved["evidence_boundary"]["scope_refinement"])
        self.assertIn("only 2^n", self.saved["evidence_boundary"]["not_a_partner_result"])
        for key in ("natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed",
                    "original_problem_solved"):
            self.assertFalse(self.saved["evidence_boundary"][key])

    def test_10_independent_direct_area_and_reiner_extraction(self) -> None:
        independent = independent_module()
        for n in range(1, 51):
            for rank in range(1, n + 1):
                maximum = n
                T = tuple(range(maximum - rank + 1, maximum + 1))
                w = independent.diagonal_element_from_complement(n, T)
                self.assertEqual(independent.area(w), 2 * n - rank)
                self.assertEqual(independent.compact_area(w), 2 * n - rank)
                self.assertEqual(independent.reflection_length(w), rank)
        for w in kd.nc_elements(5):
            L, R = independent.extract_pair(w)
            self.assertEqual(sb.pair_to_element(5, L, R), w)
            self.assertEqual(independent.area(w), sb.transported_area(w))

    def test_11_main_witness_rebuild_hash_and_summary(self) -> None:
        result = sb.verify_witness()
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, sb.canonical_bytes(result))
        self.assertEqual(len(raw), 12466)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(result["summary"]["diagonal_elements_checked"], 2046)
        self.assertEqual(result["summary"]["diagonal_cover_edges_checked"], 9217)
        self.assertEqual(result["summary"]["representative_cells_checked"], 22100)
        self.assertFalse(result["summary"]["saved_target_coefficients_used"])
        self.assertFalse(result["summary"]["original_problem_solved"])

    def test_12_independent_stdlib_normal_and_optimized_byte_replays(self) -> None:
        outputs = []
        for option in ([], ["-O"]):
            completed = subprocess.run([sys.executable, *option, str(INDEPENDENT)], cwd=ROOT,
                                       env=environment(), check=True, capture_output=True)
            self.assertEqual(completed.stdout, WITNESS.read_bytes())
            outputs.append(completed.stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(hashlib.sha256(outputs[0]).hexdigest(), EXPECTED_HASH)

    def test_13_main_cli_optimized_refusal_overwrite_and_tampering(self) -> None:
        script = ROOT / "src/typeb/transport/simion_diagonal_boolean_area.py"
        subprocess.run([sys.executable, str(script), "--verify"], cwd=ROOT,
                       env=environment(), check=True, capture_output=True, text=True)
        refused = subprocess.run([sys.executable, "-O", str(script), "--verify"], cwd=ROOT,
                                 env=environment(), capture_output=True, text=True)
        self.assertEqual(refused.returncode, 2)
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "new.json"
            sb.write_new({"round": 174}, output)
            with self.assertRaises(sb.VerificationError):
                sb.write_new({"round": 175}, output)
            tampered_data = json.loads(WITNESS.read_bytes())
            tampered_data["summary"]["nc_elements_checked"] += 1
            tampered = Path(folder) / "tampered.json"
            tampered.write_bytes(sb.canonical_bytes(tampered_data))
            with mock.patch.object(sb, "build_analysis", return_value=self.saved):
                with self.assertRaises(sb.VerificationError):
                    sb.verify_witness(tampered)

    def test_14_no_saved_target_solver_assert_or_candidate_side_file(self) -> None:
        for path in (ROOT / "src/typeb/transport/simion_diagonal_boolean_area.py", INDEPENDENT):
            text = path.read_text()
            self.assertNotIn("data/polynomials.json", text)
            self.assertNotIn("load_targets", text)
            self.assertNotIn("gurobi", text.lower())
            self.assertNotIn("z3", text.lower())
            self.assertNotIn("assert ", text)
        self.assertFalse(self.saved["metadata"]["target_file_read"])
        self.assertFalse(self.saved["metadata"]["saved_target_compared"])
        self.assertFalse(self.saved["metadata"]["solver_used"])
        self.assertIn("Not run", self.saved["evidence_boundary"]["saved_target_audit"])
        self.assertFalse((ROOT / "见证/运输/simion-diagonal-boolean-area.candidate.json").exists())

    def test_15_registry_documentation_quick_entry_and_old_witnesses(self) -> None:
        import yaml
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text())
        self.assertEqual(registry["snapshot"]["through_round"], 185)
        self.assertEqual(len(registry["claims"]), 297)
        claims = {row["id"]: row for row in registry["claims"]}
        for identifier in ("T248", "T249", "T250"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/Simion对角布尔面积闭式.md").read_text()
        for phrase in ("明确文献复现", "公开未检出", "不构成外部首创", "不开始第175轮"):
            self.assertIn(phrase, theorem)
        quick = (ROOT / "测试/快速检查.py").read_text()
        self.assertIn("只读Simion对角布尔面积验证.py", quick)
        self.assertIn("simion_diagonal_boolean_area.py", quick)
        expected = {
            "见证/运输/kreweras-dual-area.json":
                "b171400c1882e0362b37e18681670cc458783607c3d3490acae41468febe780f",
            "见证/运输/self-conjugate-successor.json":
                "38b37ac4edebac6fa9e422c6f7b2de9e5099b2d8c43e3f01b0901263e00f46c8",
            "见证/运输/stump-reverse-major.json":
                "cfc8149f170cbb0360acbc2d96fac2a466b41f3ccf9d88f60b2d17712cf0df8e",
            "见证/运输/reiner-block-type-area.json":
                "d94b5484f6f540e95fb309813a76c261ec5205111fb61eddc42cfd932beeaa37",
        }
        for relative, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
