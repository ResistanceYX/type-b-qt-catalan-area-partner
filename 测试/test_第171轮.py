#!/usr/bin/env python3
"""第171轮聚焦验收：自共轭 successor 闭包、面积奇偶性与无两步链障碍。"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from typeb.core import research
from typeb.transport import self_conjugate_successor as scs


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "self-conjugate-successor.json"
INDEPENDENT = ROOT / "测试" / "只读自共轭successor验证.py"
EXPECTED_HASH = "38b37ac4edebac6fa9e422c6f7b2de9e5099b2d8c43e3f01b0901263e00f46c8"


def environment() -> dict[str, str]:
    env = os.environ.copy()
    old = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(ROOT / "src") + (os.pathsep + old if old else "")
    return env


def independent_module():
    spec = importlib.util.spec_from_file_location("round171_independent", INDEPENDENT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def ordinary_partitions(size: int, largest: int | None = None):
    if size == 0:
        yield ()
        return
    largest = size if largest is None else min(size, largest)
    for first in range(largest, 0, -1):
        for rest in ordinary_partitions(size - first, first):
            yield (first,) + rest


class Round171Tests(unittest.TestCase):
    def test_01_successor_definition_domain_and_zero_trimming(self) -> None:
        self.assertEqual(scs.successor(()), (1,))
        self.assertEqual(scs.successor((1,)), (2,))
        self.assertEqual(scs.successor((5, 4, 1, 1, 1)), (6, 4, 3))
        self.assertFalse(scs.in_successor_domain((6, 4, 3)))
        with self.assertRaises(scs.VerificationError):
            scs.successor((6, 4, 3))
        for gamma in [(), (1,), (2, 1), (2, 2), (3, 2, 1), (4, 4, 2, 2)]:
            image = scs.successor(gamma)
            self.assertEqual(sum(image), sum(gamma) + 1)
            self.assertEqual(scs.dinv(image), scs.dinv(gamma) + 1)
            self.assertEqual(scs.deficit(image), scs.deficit(gamma))

    def test_02_small_partition_census_matches_complete_closure_classification(self) -> None:
        expected = {(): 0}
        for m in range(1, 4):
            expected[scs.even_pair_staircase(m)] = m
        actual = {}
        for size in range(25):
            for gamma in ordinary_partitions(size):
                if not scs.self_conjugate(gamma) or not scs.in_successor_domain(gamma):
                    continue
                if scs.self_conjugate(scs.successor(gamma)):
                    actual[gamma] = 0 if not gamma else len(gamma) // 2
        self.assertEqual(actual, expected)

    def test_03_explicit_paired_staircases_and_strict_coordinates(self) -> None:
        expected = [
            ((2, 2), (3, 1, 1), (2, 1), (3,)),
            ((4, 4, 2, 2), (5, 3, 3, 1, 1), (4, 3), (5, 2, 1)),
            ((6, 6, 4, 4, 2, 2), (7, 5, 5, 3, 3, 1, 1), (6, 5, 2, 1), (7, 4, 3)),
        ]
        for m, row in enumerate(expected, 1):
            e, o, mu, rho = row
            self.assertEqual(scs.even_pair_staircase(m), e)
            self.assertEqual(scs.odd_pair_staircase(m), o)
            self.assertEqual(scs.successor(e), o)
            self.assertEqual(scs.strict_source(m), mu)
            self.assertEqual(scs.strict_target(m), rho)
            self.assertTrue(scs.self_conjugate(e) and scs.self_conjugate(o))
            self.assertFalse(scs.self_conjugate(scs.successor(o)))

    def test_04_size_length_dinv_and_deficit_formulas(self) -> None:
        for m in range(1, 51):
            row = scs.family_certificate(m)
            self.assertEqual(row["gamma_size"], 2 * m * (m + 1))
            self.assertEqual(row["successor_gamma_size"], 2 * m * (m + 1) + 1)
            self.assertEqual(row["mu_size"], m * (m + 1) + (m + 1) // 2)
            self.assertEqual(row["rho_size"], m * (m + 1) + 1 + m // 2)
            self.assertEqual(row["mu_length"], 2 * ((m + 1) // 2))
            self.assertEqual(row["rho_length"], 1 + 2 * (m // 2))
            self.assertEqual(row["dinv"], 3 * m * (m + 1) // 2)
            self.assertEqual(row["successor_dinv"], row["dinv"] + 1)
            self.assertEqual(row["deficit"], m * (m + 1) // 2)
            self.assertEqual(row["successor_deficit"], row["deficit"])

    def test_05_actual_minimal_paths_and_area_parity(self) -> None:
        for m in range(1, 51):
            row = scs.family_certificate(m)
            self.assertEqual(row["minimal_type_b_order"], m + 1)
            self.assertEqual(row["source_word"], scs.minimal_source_word(m))
            self.assertEqual(row["area"], 1 + m // 2)
            self.assertEqual(row["area_drop"], int(m % 2 == 0))
            self.assertEqual(row["successor_area"], row["area"] - row["area_drop"])
            self.assertEqual(row["area_compatible"], m % 2 == 0)
        for n in range(1, 81):
            row = scs.empty_arrow_certificate(n)
            self.assertEqual((row["area"], row["successor_area"]), (n * n, n * n - 1))
            self.assertEqual((row["dinv"], row["successor_dinv"]), (0, 1))
            self.assertEqual(row["second_successor_gamma"], [2])

    def test_06_exact_fitting_threshold_and_triangle_distinction(self) -> None:
        for m in range(1, 31):
            e = scs.even_pair_staircase(m)
            o = scs.odd_pair_staircase(m)
            self.assertFalse(scs.fits_triangle(e, 2 * m))
            self.assertFalse(scs.fits_triangle(o, 2 * m))
            for n in range(m + 1, m + 5):
                self.assertTrue(scs.fits_triangle(e, 2 * n))
                self.assertTrue(scs.fits_triangle(o, 2 * n))
        # Fitting in a Dyck triangle does not imply self-conjugate closure.
        self.assertTrue(scs.fits_triangle((1,), 2))
        self.assertFalse(scs.self_conjugate(scs.successor((1,))))

    def test_07_order_two_complete_records(self) -> None:
        rows = [scs.path_successor_record(2, word) for word in research.enumerate_paths(2)]
        self.assertEqual([row["source_word"] for row in rows],
                         ["NNNN", "NNNE", "NNEN", "NNEE", "NENN", "NENE"])
        self.assertEqual([row["successor_gamma"] for row in rows], [
            [1], [2], [3, 1], [3, 1, 1], [4, 2], [4, 2, 1],
        ])
        self.assertEqual([row["successor_self_conjugate"] for row in rows],
                         [True, False, False, True, False, False])
        transported = [row for row in rows if row["transported_arrow"]]
        self.assertEqual([(row["source_word"], row["target_word"], row["area_drop"])
                          for row in transported],
                         [("NNNN", "NNNE", 1), ("NNEE", "NENN", 0)])

    def test_08_exhaustive_counts_through_order_seven(self) -> None:
        expected_triangle = [1, 4, 14, 50, 182, 672, 2508]
        for n in range(1, 8):
            row = scs.verify_order(n)
            self.assertEqual(row["paths_checked"], math.comb(2 * n, n))
            self.assertEqual(row["successor_images_in_same_triangle"], expected_triangle[n - 1])
            self.assertEqual(row["self_conjugate_successor_arrows"], n)
            self.assertEqual(row["area_decreasing_arrows"], (n + 1) // 2)
            self.assertEqual(row["area_stationary_arrows"], n // 2)
            self.assertEqual(row["two_step_self_conjugate_chains"], 0)
            self.assertEqual({record["m"] for record in row["transported_records"]},
                             set(range(n)))

    def test_09_no_second_arrow_and_no_partner_promotion(self) -> None:
        for n in range(1, 8):
            for row in scs.verify_order(n)["transported_records"]:
                self.assertFalse(row["second_image_self_conjugate"])
                self.assertFalse(scs.self_conjugate(tuple(row["second_successor_gamma"])))
        saved = json.loads(WITNESS.read_bytes())
        self.assertFalse(saved["metadata"]["successor_dinv_proposed_as_partner"])
        self.assertEqual(saved["summary"]["partner_candidates_constructed"], 0)
        for key in ("natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed",
                    "original_problem_solved"):
            self.assertFalse(saved["evidence_boundary"][key])

    def test_10_independent_mathematical_cross_check(self) -> None:
        independent = independent_module()
        for m in range(1, 11):
            self.assertEqual(scs.family_certificate(m), independent.family_certificate(m))
        for n in range(1, 5):
            main = [scs.path_successor_record(n, word) for word in research.enumerate_paths(n)]
            replay = [independent.path_record(n, word) for word in independent.paths(n)]
            self.assertEqual(main, replay)
        self.assertEqual(independent.dinv((5, 4, 1, 1, 1)), 8)
        self.assertEqual(independent.deficit((5, 4, 1, 1, 1)), 4)

    def test_11_main_witness_rebuild_hash_and_summary(self) -> None:
        result = scs.verify_witness()
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, scs.canonical_bytes(result))
        self.assertEqual(len(raw), 97447)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(result["summary"], {
            "exhaustive_order_range": [1, 7],
            "paths_checked": 4706,
            "successor_size_dinv_deficit_checks": 4706,
            "successor_images_in_same_triangle": 3431,
            "self_conjugate_successor_arrows": 28,
            "area_decreasing_arrows": 16,
            "area_stationary_arrows": 12,
            "two_step_self_conjugate_chains": 0,
            "empty_arrow_formula_orders": 50,
            "paired_staircase_formula_families": 50,
            "area_compatible_formula_families": 25,
            "partner_candidates_constructed": 0,
        })

    def test_12_independent_stdlib_replays(self) -> None:
        for option in ([], ["-O"]):
            completed = subprocess.run([sys.executable, *option, str(INDEPENDENT)], cwd=ROOT,
                                       env=environment(), check=True, capture_output=True,
                                       text=True)
            result = json.loads(completed.stdout)
            self.assertEqual(result["status"], "ok")
            self.assertEqual(result["sha256"], EXPECTED_HASH)
            self.assertEqual(result["bytes"], 97447)

    def test_13_main_rebuild_optimized_refusal_and_tampering(self) -> None:
        script = ROOT / "src/typeb/transport/self_conjugate_successor.py"
        subprocess.run([sys.executable, str(script), "--verify"], cwd=ROOT,
                       env=environment(), check=True, capture_output=True, text=True)
        refused = subprocess.run([sys.executable, "-O", str(script), "--verify"], cwd=ROOT,
                                 env=environment(), capture_output=True, text=True)
        self.assertEqual(refused.returncode, 2)
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "new.json"
            scs.write_new({"round": 171}, output)
            with self.assertRaises(scs.VerificationError):
                scs.write_new({"round": 172}, output)
            saved = json.loads(WITNESS.read_bytes())
            saved["summary"]["paths_checked"] += 1
            tampered = Path(folder) / "tampered.json"
            tampered.write_bytes(scs.canonical_bytes(saved))
            with self.assertRaises(scs.VerificationError):
                scs.verify_witness(tampered)

    def test_14_no_saved_target_or_solver_dependency(self) -> None:
        for path in (ROOT / "src/typeb/transport/self_conjugate_successor.py", INDEPENDENT):
            text = path.read_text()
            self.assertNotIn("data/polynomials.json", text)
            self.assertNotIn("load_targets", text)
            self.assertNotIn("gurobi", text.lower())
            self.assertNotIn("z3", text.lower())
        saved = json.loads(WITNESS.read_bytes())
        self.assertFalse(saved["metadata"]["target_file_read"])
        self.assertFalse(saved["metadata"]["saved_target_compared"])
        self.assertFalse(saved["metadata"]["solver_used"])
        self.assertIn("Not run", saved["evidence_boundary"]["saved_target_audit"])

    def test_15_registry_documentation_and_old_witnesses(self) -> None:
        import yaml
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text())
        self.assertEqual(registry["snapshot"]["through_round"], 185)
        self.assertEqual(len(registry["claims"]), 297)
        claims = {row["id"]: row for row in registry["claims"]}
        for identifier in ("T239", "T240", "T241"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/自共轭successor链运输障碍.md").read_text()
        self.assertIn("明确文献复现", theorem)
        self.assertIn("公开未检出", theorem)
        self.assertIn("不构成外部首创", theorem)
        self.assertIn("不开始第172轮", theorem)
        expected = {
            "见证/运输/central-dyck-cell-fold.json":
                "ca4ae6a0baa933e43e02b727097f8fc202161c56a8a2a13dda1c344cdd4f2c0c",
            "见证/运输/nesting-chord-forest.json":
                "6dd3e6d6f157ef4d3027461f8676ccd5ffd210e837cdcb42f8c71f22a627269d",
            "见证/运输/kreweras-dual-area.json":
                "b171400c1882e0362b37e18681670cc458783607c3d3490acae41468febe780f",
        }
        for name, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
