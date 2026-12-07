#!/usr/bin/env python3
"""第166轮聚焦验收；只复验本轮及明确列出的旧边界，不执行全仓测试。"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import dual_diagonal_area_rank as dual

WITNESS = ROOT / "见证/运输/dual-diagonal-area-rank.json"
INDEPENDENT = ROOT / "测试/只读双对角面积秩验证.py"
EXPECTED_HASH = "f6ed2173d5d0cdb5aa8697b72fba0334c1c0977b6eed6bfba3de9f00c3cdbb5a"
OLD_HASHES = {
    "见证/运输/astb-zero-return-three-pattern.json":
        "fe747f18c8aff6c4ed5490162c6d7b4912a8aabcdb405635b68f0ea498b73b14",
    "见证/运输/astb-zero-return-block-obstruction.json":
        "e4394a4ed123c91bcf32411c83c6db0b3b8906c771a448857cff79495a288ed7",
    "见证/运输/astb-zero-return-major-boundary.json":
        "70867b673df85e4724eccccc9f8f9f0f8b99781635cfb0409df5442b6120c39f",
    "见证/运输/astb-zero-return-inversion-pairing.json":
        "7101bac21896002a816eeb9798596e6fa9d9e01cd2dfec3745d5e9cb3efc2b84",
}


def run_python(*args: object, optimized: bool = False) -> subprocess.CompletedProcess[str]:
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(ROOT / "src")
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(str(arg) for arg in args)
    return subprocess.run(command, cwd=ROOT, env=environment, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=240)


class Round166Tests(unittest.TestCase):
    maxDiff = None

    def test_01_direct_area_coordinates_and_examples(self) -> None:
        expected = [
            ("NENENE", (0, 0, 0, 0, 9, 9, 9)),
            ("NNEENN", (1, 1, 1, 2, 6, 8, 7)),
            ("NENNEN", (1, 1, 1, 2, 6, 8, 7)),
            ("NNNNEN", (2, 3, 4, 7, 1, 3, 2)),
        ]
        for word, values in expected:
            row = dual.check_path_record(3, word)
            actual = tuple(row[key] for key in
                           ("k", "lower_area", "upper_area", "area",
                            "lower_statistic", "upper_statistic", "coarea"))
            self.assertEqual(actual, values)
            self.assertEqual(row["area_vector"], [dual.raw_data(3, word)["area_vector"][i]
                                                  for i in range(len(row["area_vector"]))])
        w = dual.check_path_record(3, "NNENEN")
        self.assertEqual((w["k"], w["lower_area"], w["upper_area"], w["area"]),
                         (1, 2, 1, 3))
        self.assertEqual((w["lower_statistic"], w["upper_statistic"], w["coarea"]),
                         (4, 8, 6))

    def test_02_all_orders_one_through_eight(self) -> None:
        rows = [dual.verify_order(n) for n in range(1, 9)]
        self.assertEqual(sum(row["paths_checked"] for row in rows), 17576)
        self.assertEqual(sum(row["cover_edges_checked"] for row in rows), 67071)
        self.assertEqual(sum(row["valley_lower_edges"] for row in rows), 45226)
        self.assertEqual(sum(row["valley_upper_edges"] for row in rows), 13057)
        self.assertEqual(sum(row["terminal_edges"] for row in rows), 8788)
        for n, row in zip(range(2, 9), rows[1:]):
            self.assertEqual(row["near_top_area_paths"], 1)
            self.assertEqual(row["high_cell_area_n2_minus_2_s_low_1"], 1)
            self.assertEqual(row["transposed_cell_area_1_s_low_n2_minus_2"], n - 1)

    def test_03_closed_formulas_two_through_fifty(self) -> None:
        rows = [dual.closed_form_certificate(n) for n in range(2, 51)]
        self.assertEqual(len(rows), 49)
        self.assertEqual(sum(row["fixed_layers_checked"] for row in rows), 1323)
        for n, row in zip(range(2, 51), rows):
            self.assertEqual(row["area_one"]["regular_paths"], n - 1)
            self.assertEqual(row["area_one"]["regular_s_low"], n * n - 2)
            self.assertEqual(row["area_one"]["terminal_s_low"], n * n - 1)
            self.assertEqual(row["endpoints_and_separation"]["w1"]["lower_statistic"],
                             (n - 1) ** 2)

    def test_04_cover_two_color_and_terminal_law(self) -> None:
        for n in range(1, 6):
            for word in dual.research.enumerate_paths(n):
                for edge in dual.cover_law(n, word):
                    source = dual.check_path_record(n, edge["source"])
                    target = dual.check_path_record(n, edge["cover"])
                    delta = (target["k"] - source["k"],
                             target["lower_area"] - source["lower_area"],
                             target["upper_area"] - source["upper_area"])
                    expected = ((1, 0, 1) if edge["kind"] == "terminal" else
                                (0, 1, 0) if edge["kind"] == "valley_lower" else (0, 0, 1))
                    self.assertEqual(tuple(edge["delta_k_lower_upper"]), expected)
                    self.assertEqual(delta, expected)

    def test_05_affine_endpoints_and_arbitrary_order_separation(self) -> None:
        for n in range(2, 31):
            words = dual.endpoint_words(n)
            for lam in (Fraction(-2), Fraction(0), Fraction(1, 2),
                        Fraction(1), Fraction(3)):
                self.assertEqual(dual.affine_statistic(n, words["zero"], lam), n * n)
                self.assertEqual(dual.affine_statistic(n, words["full"], lam), 0)
                self.assertEqual(dual.affine_statistic(n, words["high"], lam), 1)
                self.assertEqual(dual.affine_statistic(n, words["w1"], lam),
                                 n * n - 1 - 2 * lam * (n - 1))
            low = dual.lower_statistic(n, words["w1"])
            up = dual.upper_statistic(n, words["w1"])
            coarea = n * n - dual.research.area(words["w1"])
            self.assertEqual((low, up, coarea),
                             ((n - 1) ** 2, n * n - 1, n * n - n))
            if n >= 3:
                self.assertEqual(len({low, up, coarea}), 3)

    def test_06_order_two_unique_symmetric_affine_member(self) -> None:
        audit = dual.order_two_symmetry_audit()
        self.assertEqual(audit["unique_order_two_symmetric_member"], "s_low=n^2-2*A_--k")
        self.assertEqual(audit["s_low_pairs"],
                         [[0, 4], [4, 0], [3, 1], [2, 1], [1, 2], [1, 3]])
        # The residual pair equations give lambda=1; separate fixed points
        # would require incompatible lambda=1/2 and lambda=3/2.
        residual = [(2, 3), (1, 4)]
        solutions = []
        for lam in (Fraction(j, 2) for j in range(-4, 9)):
            pairs = [(a, b - 2 * lam) for a, b in residual]
            if pairs[0] == pairs[1][::-1]:
                solutions.append(lam)
        self.assertEqual(solutions, [Fraction(1)])

    def test_07_unique_survivor_fails_every_order_at_least_three(self) -> None:
        audit = dual.isolated_audit()
        obstruction = audit["survivor_arbitrary_order_obstruction"]
        self.assertEqual(obstruction["symmetry_requires"], "1=n-1")
        self.assertEqual(obstruction["fails_exactly_for"], "every n>=3")
        self.assertEqual(audit["partner_candidates_constructed"], 0)
        # Quantifier closure for order-dependent coefficients: order three
        # alone admits no real lambda, independently of the lambda=1 argument.
        three = dual.order_three_real_affine_obstruction()
        self.assertEqual(three["forced_parameter"], "1/2")
        self.assertEqual(three["at_forced_parameter"]["area_4_s_5_multiplicity"], 3)
        self.assertEqual(three["at_forced_parameter"]["area_5_s_4_multiplicity"], 2)
        self.assertEqual(three["area_five_words"], ["NNNENE", "NNENNN"])
        for n in range(2, 31):
            words = dual.endpoint_words(n)
            second = dual.check_path_record(n, words["second_high"])
            self.assertEqual((second["area"], second["lower_statistic"]),
                             (n * n - 2, 1))
            regular = [dual.check_path_record(n, word)
                       for word in dual.area_one_words(n)[:-1]]
            self.assertEqual(len(regular), n - 1)
            self.assertTrue(all(row["area"] == 1 and
                                row["lower_statistic"] == n * n - 2
                                for row in regular))

    def test_08_witness_hash_canonical_form_and_old_hashes(self) -> None:
        raw = WITNESS.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(len(raw), 70823)
        saved = json.loads(raw)
        self.assertEqual(raw, dual.canonical_bytes(saved))
        self.assertEqual(saved["summary"]["whole_affine_class_survivors"], 0)
        self.assertEqual(saved["summary"]["partner_candidates_constructed"], 0)
        self.assertFalse(saved["metadata"]["target_file_read"])
        self.assertFalse(saved["metadata"]["solver_used"])
        self.assertFalse(saved["evidence_boundary"]["original_problem_solved"])
        for relative, expected in OLD_HASHES.items():
            self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), expected)

    def test_09_registration_theorem_and_navigation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 186)
        self.assertFalse(registry["snapshot"]["original_problem_solved"])
        self.assertFalse(registry["snapshot"]["natural_target_independent_partner_found"])
        claims = {claim["id"]: claim for claim in registry["claims"]}
        self.assertIn("T226", claims)
        self.assertIn("T227", claims)
        self.assertFalse(claims["T226"]["reads_target_coefficients"])
        self.assertFalse(claims["T227"]["reads_target_coefficients"])
        theorem = (ROOT / "文档/定理/双对角面积秩与仿射障碍.md").read_text(encoding="utf-8")
        for marker in ("定理172.1", "定理172.2", "定理172.3", "定理172.4",
                       "s_{\\mathrm{low}}", "实仿射类", "公开未检出"):
            self.assertIn(marker, theorem)
        log = (ROOT / "思维过程/第166轮-2026-12-06.md").read_text(encoding="utf-8")
        self.assertIn("第166轮研究日志", log)
        for relative in ("README.md", "成果.md", "文档/路线图.md", "文档/定理/README.md",
                         "文档/复现.md", "测试/README.md", "文档/记号.md", "文档/文献.md"):
            self.assertIn("166", (ROOT / relative).read_text(encoding="utf-8"), relative)

    def test_10_main_formal_verification(self) -> None:
        result = run_python("src/typeb/transport/dual_diagonal_area_rank.py", "--verify")
        self.assertEqual(result.returncode, 0, result.stderr)
        payload = json.loads(result.stdout)
        self.assertEqual(payload["status"], "ok")
        self.assertEqual(payload["sha256"], EXPECTED_HASH)

    def test_11_independent_ordinary_rebuild(self) -> None:
        result = run_python(INDEPENDENT)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["sha256"], EXPECTED_HASH)

    def test_12_independent_optimized_rebuild(self) -> None:
        result = run_python(INDEPENDENT, optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["sha256"], EXPECTED_HASH)

    def test_13_overwrite_refusal_and_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "new.json"
            dual.write_new({"round": 166}, output)
            original = output.read_bytes()
            with self.assertRaises(dual.VerificationError):
                dual.write_new({"round": 167}, output)
            self.assertEqual(output.read_bytes(), original)
            tampered = Path(directory) / "tampered.json"
            saved = json.loads(WITNESS.read_bytes())
            saved["summary"]["cover_edges_checked"] += 1
            tampered.write_bytes(dual.canonical_bytes(saved))
            with self.assertRaises(dual.VerificationError):
                dual.verify_witness(tampered)

    def test_14_optimized_main_refusal_and_source_isolation(self) -> None:
        result = run_python("-m", "typeb.transport.dual_diagonal_area_rank",
                            "--verify", optimized=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn("optimized mode is refused", result.stderr)
        source = (ROOT / "src/typeb/transport/dual_diagonal_area_rank.py").read_text(
            encoding="utf-8")
        independent = INDEPENDENT.read_text(encoding="utf-8")
        for text in (source, independent):
            self.assertNotIn("data/polynomials", text)
            self.assertNotIn("scipy", text)
            self.assertNotIn("sympy", text)
        self.assertNotIn("from typeb", independent)
        self.assertNotIn("import typeb", independent)
        self.assertNotIn("write_text(", independent)
        self.assertNotIn("write_bytes(", independent)


if __name__ == "__main__":
    unittest.main(verbosity=2)
