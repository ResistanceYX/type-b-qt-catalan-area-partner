#!/usr/bin/env python3
"""第172轮聚焦验收：Stump 反向 major 的 Gaussian 边际与一次纤维障碍。"""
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
from typeb.transport import stump_reverse_major as srm


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "stump-reverse-major.json"
INDEPENDENT = ROOT / "测试" / "只读Stump反向major验证.py"
EXPECTED_HASH = "cfc8149f170cbb0360acbc2d96fac2a466b41f3ccf9d88f60b2d17712cf0df8e"


def environment() -> dict[str, str]:
    env = os.environ.copy()
    old = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(ROOT / "src") + (os.pathsep + old if old else "")
    return env


def independent_module():
    spec = importlib.util.spec_from_file_location("round172_independent", INDEPENDENT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Round172Tests(unittest.TestCase):
    def test_01_fixed_definition_en_positions_and_reverse_major_identity(self) -> None:
        self.assertEqual(srm.en_descent_positions("NENNEN"), [2, 5])
        self.assertEqual(srm.direct_statistic("NENNEN"), 7)
        self.assertEqual(srm.reverse_major("NENNEN"), 7)
        for n in range(1, 6):
            for word in research.enumerate_paths(n):
                row = srm.path_record(word)
                self.assertEqual(row["statistic"], row["reverse_major"])
                self.assertEqual(row["weighted_ne_major"] - row["weighted_en_major"],
                                 word.count("E"))

    def test_02_arbitrary_order_endpoint_formulas_and_order_one_degeneracy(self) -> None:
        for n in range(1, 51):
            row = srm.endpoint_certificate(n)
            endpoints = row["endpoints"]
            self.assertEqual(endpoints["zero"]["statistic"], n * n)
            self.assertEqual(endpoints["full"]["statistic"], 0)
            self.assertEqual(endpoints["high"]["statistic"], 1)
            self.assertEqual([endpoints[name]["area"] for name in ("zero", "full", "high")],
                             [0, n * n, n * n - 1])
        one = srm.endpoint_words(1)
        self.assertEqual(one["zero"], one["high"])
        self.assertEqual(one["zero"], "NE")
        self.assertNotEqual(one["full"], one["high"])

    def test_03_statistic_one_fiber_is_unique(self) -> None:
        for n in range(1, 8):
            words = research.enumerate_paths(n)
            level = [word for word in words if srm.statistic(word) == 1]
            self.assertEqual(level, ["N" * (2 * n - 1) + "E"])
            row = srm.verify_order(n)
            self.assertEqual(row["level_one_words"], level)
            self.assertEqual(row["statistic_marginal"][1], [1, 1])

    def test_04_complete_area_one_classification_and_closed_formulas(self) -> None:
        for n in range(2, 51):
            row = srm.area_one_certificate(n)
            self.assertEqual(row["classified_path_count"], n)
            expected = [(n - 1) ** 2 + 1 + 2 * j for j in range(n - 1)] + [n * n - 1]
            self.assertEqual(row["statistic_values"], expected)
            self.assertTrue(row["B_n_realizes_near_full_transpose"])
        for n in range(2, 8):
            actual = sorted(word for word in research.enumerate_paths(n)
                            if research.area(word) == 1)
            self.assertEqual(actual, sorted(srm.area_one_word(n, j) for j in range(n)))

    def test_05_order_two_explicit_records_and_first_asymmetric_cell(self) -> None:
        rows = [srm.path_record(word) for word in research.enumerate_paths(2)]
        self.assertEqual([(row["word"], row["area"], row["statistic"]) for row in rows], [
            ("NNNN", 4, 0), ("NNNE", 3, 1), ("NNEN", 2, 2),
            ("NNEE", 1, 2), ("NENN", 1, 3), ("NENE", 0, 4),
        ])
        order = srm.verify_order(2)
        self.assertEqual(order["first_asymmetric_cells"], [[1, 2, 1, 0], [2, 1, 0, 1]])
        self.assertEqual(order["joint_cells"], 6)
        self.assertFalse(order["joint_symmetric"])

    def test_06_exhaustive_counts_and_gaussian_marginals(self) -> None:
        expected_gaussian = {
            1: [1, 1],
            2: [1, 1, 2, 1, 1],
            3: [1, 1, 2, 3, 3, 3, 3, 2, 1, 1],
        }
        for n in range(1, 8):
            row = srm.verify_order(n)
            self.assertEqual(row["paths_checked"], math.comb(2 * n, n))
            self.assertTrue(row["gaussian_marginal_matches"])
            coefficients = [count for _, count in row["statistic_marginal"]]
            self.assertEqual(coefficients, list(srm.gaussian_binomial(2 * n, n)))
            self.assertEqual(sum(coefficients), math.comb(2 * n, n))
            if n in expected_gaussian:
                self.assertEqual(coefficients, expected_gaussian[n])

    def test_07_joint_symmetry_and_area_marginal_only_survive_order_one(self) -> None:
        cells = [2, 6, 17, 50, 141, 340, 706]
        asymmetric = [0, 2, 10, 42, 146, 354, 780]
        l1 = [0, 2, 10, 44, 190, 778, 3166]
        for n in range(1, 8):
            row = srm.verify_order(n)
            self.assertEqual(row["joint_cells"], cells[n - 1])
            self.assertEqual(row["asymmetric_cell_count"], asymmetric[n - 1])
            self.assertEqual(row["asymmetry_l1"], l1[n - 1])
            self.assertEqual(row["joint_symmetric"], n == 1)
            self.assertEqual(row["area_marginal_matches"], n == 1)
            self.assertEqual(row["area_marginal"][1], [1, n])

    def test_08_arbitrary_order_once_fiber_obstruction_without_saved_target(self) -> None:
        saved = json.loads(WITNESS.read_bytes())
        audit = saved["isolated_audit"]
        self.assertEqual(audit["level_one_candidate_fiber_size"], 1)
        self.assertEqual(audit["area_one_fiber_size"], "n")
        self.assertFalse(audit["saved_target_coefficients_used"])
        for n in range(2, 201):
            self.assertNotEqual(1, n)
            row = saved["closed_form_area_one"][n - 2] if n <= 50 else None
            if row is not None:
                self.assertEqual(row["classified_path_count"], n)
        self.assertIn("for every n>=2", saved["evidence_boundary"]["arbitrary_order_results"][-1])
        for key in ("natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed",
                    "original_problem_solved"):
            self.assertFalse(saved["evidence_boundary"][key])

    def test_09_independent_balanced_word_major_reproduces_gaussian(self) -> None:
        independent = independent_module()
        for n in range(1, 8):
            direct = independent.balanced_gaussian_coefficients(n)
            self.assertEqual(direct, list(srm.gaussian_binomial(2 * n, n)))
            self.assertEqual(sum(direct), math.comb(2 * n, n))
            row = srm.verify_order(n)
            self.assertEqual(direct, [count for _, count in row["statistic_marginal"]])
        self.assertEqual(independent.balanced_gaussian_coefficients(3),
                         [1, 1, 2, 3, 3, 3, 3, 2, 1, 1])

    def test_10_independent_mathematical_cross_check(self) -> None:
        independent = independent_module()
        for n in range(1, 5):
            main = [srm.path_record(word) for word in research.enumerate_paths(n)]
            replay = [independent.path_record(word) for word in independent.paths(n)]
            self.assertEqual(main, replay)
        for n in range(1, 11):
            self.assertEqual(srm.endpoint_certificate(n), independent.endpoint_certificate(n))
        for n in range(2, 11):
            self.assertEqual(srm.area_one_certificate(n), independent.area_one_certificate(n))
        for n in range(1, 4):
            self.assertEqual(srm.verify_order(n), independent.verify_order(n))

    def test_11_main_witness_rebuild_hash_and_summary(self) -> None:
        result = srm.verify_witness()
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, srm.canonical_bytes(result))
        self.assertEqual(len(raw), 456732)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(result["summary"], {
            "exhaustive_order_range": [1, 7],
            "paths_checked": 4706,
            "transition_identity_checks": 4706,
            "reverse_major_checks": 4706,
            "gaussian_marginal_checks": 7,
            "joint_cells_checked": 1262,
            "joint_symmetric_orders": [1],
            "area_marginal_match_orders": [1],
            "closed_form_endpoint_orders": 50,
            "closed_form_area_one_orders": 49,
            "area_one_paths_checked": 1274,
            "marginal_obstructions": 49,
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
            self.assertEqual(result["bytes"], 456732)

    def test_13_main_rebuild_optimized_refusal_and_tampering(self) -> None:
        script = ROOT / "src/typeb/transport/stump_reverse_major.py"
        subprocess.run([sys.executable, str(script), "--verify"], cwd=ROOT,
                       env=environment(), check=True, capture_output=True, text=True)
        refused = subprocess.run([sys.executable, "-O", str(script), "--verify"], cwd=ROOT,
                                 env=environment(), capture_output=True, text=True)
        self.assertEqual(refused.returncode, 2)
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "new.json"
            srm.write_new({"round": 172}, output)
            with self.assertRaises(srm.VerificationError):
                srm.write_new({"round": 173}, output)
            saved = json.loads(WITNESS.read_bytes())
            saved["summary"]["paths_checked"] += 1
            tampered = Path(folder) / "tampered.json"
            tampered.write_bytes(srm.canonical_bytes(saved))
            with self.assertRaises(srm.VerificationError):
                srm.verify_witness(tampered)

    def test_14_no_saved_target_or_solver_dependency(self) -> None:
        for path in (ROOT / "src/typeb/transport/stump_reverse_major.py", INDEPENDENT):
            text = path.read_text()
            self.assertNotIn("data/polynomials.json", text)
            self.assertNotIn("load_targets", text)
            self.assertNotIn("gurobi", text.lower())
            self.assertNotIn("z3", text.lower())
        saved = json.loads(WITNESS.read_bytes())
        self.assertFalse(saved["metadata"]["target_file_read"])
        self.assertFalse(saved["metadata"]["saved_target_compared"])
        self.assertFalse(saved["metadata"]["solver_used"])
        self.assertIn("No saved target", saved["evidence_boundary"]["saved_target_audit"])
        self.assertFalse((ROOT / "见证/运输/stump-reverse-major.candidate.json").exists())

    def test_15_registry_documentation_quick_entry_and_old_witnesses(self) -> None:
        import yaml
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text())
        self.assertEqual(registry["snapshot"]["through_round"], 186)
        self.assertEqual(len(registry["claims"]), 300)
        claims = {row["id"]: row for row in registry["claims"]}
        for identifier in ("T242", "T243", "T244"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/Stump反向major一次纤维障碍.md").read_text()
        self.assertIn("明确文献复现", theorem)
        self.assertIn("公开未检出", theorem)
        self.assertIn("不构成外部首创", theorem)
        self.assertIn("不开始第173轮", theorem)
        quick = (ROOT / "测试/快速检查.py").read_text()
        self.assertIn("只读Stump反向major验证.py", quick)
        self.assertIn("stump_reverse_major.py", quick)
        expected = {
            "见证/运输/nesting-chord-forest.json":
                "6dd3e6d6f157ef4d3027461f8676ccd5ffd210e837cdcb42f8c71f22a627269d",
            "见证/运输/kreweras-dual-area.json":
                "b171400c1882e0362b37e18681670cc458783607c3d3490acae41468febe780f",
            "见证/运输/self-conjugate-successor.json":
                "38b37ac4edebac6fa9e422c6f7b2de9e5099b2d8c43e3f01b0901263e00f46c8",
        }
        for name, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
