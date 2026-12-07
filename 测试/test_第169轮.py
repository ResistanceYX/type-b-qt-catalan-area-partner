#!/usr/bin/env python3
"""第169轮聚焦验收：栈匹配弦森林、面积一闭式与任意阶转置障碍。"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.transport import nesting_chord_forest as forest

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "nesting-chord-forest.json"
INDEPENDENT = ROOT / "测试" / "只读嵌套弦森林验证.py"
EXPECTED_HASH = "6dd3e6d6f157ef4d3027461f8676ccd5ffd210e837cdcb42f8c71f22a627269d"


def environment() -> dict[str, str]:
    env = os.environ.copy()
    old = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(ROOT / "src") + (os.pathsep + old if old else "")
    return env


class Round169Tests(unittest.TestCase):
    def test_01_order_two_explicit_certificate(self) -> None:
        expected = {
            "NENE": (0, 0, 4), "NENN": (1, 0, 3), "NNEE": (1, 1, 4),
            "NNEN": (2, 0, 2), "NNNE": (3, 0, 1), "NNNN": (4, 0, 0),
        }
        for word, values in expected.items():
            row = forest.analyze_path(word)
            self.assertEqual((row["area"], row["nesting_pair_count"], row["statistic"]),
                             values)
        nested = forest.analyze_path("NNEE")
        self.assertEqual(nested["chords"], [[0, 3], [1, 2]])
        self.assertEqual(nested["parents"], [None, 0])
        self.assertEqual(nested["depths"], [0, 1])
        self.assertEqual(nested["nested_pairs"], [[1, 0]])
        self.assertEqual(forest.analyze_path("NENN")["chords"], [[0, 1]])

    def test_02_three_forest_counts_agree_on_exhaustive_small_orders(self) -> None:
        for n in range(1, 6):
            for word in research.enumerate_paths(n):
                row = forest.analyze_path(word)
                self.assertEqual(row["nesting_pair_count"], row["depth_regrouping"])
                self.assertEqual(row["nesting_pair_count"], row["descendant_regrouping"])
                self.assertEqual(row["chord_count"], word.count("E"))
                self.assertEqual(row["noncrossing_pair_checks"],
                                 row["chord_count"] * (row["chord_count"] - 1) // 2)

    def test_03_deep_chain_and_unmatched_north_steps(self) -> None:
        deep = forest.analyze_path("NNNEEE")
        self.assertEqual(deep["chords"], [[0, 5], [1, 4], [2, 3]])
        self.assertEqual(deep["parents"], [None, 0, 1])
        self.assertEqual(deep["depths"], [0, 1, 2])
        self.assertEqual(deep["descendant_counts"], [2, 1, 0])
        self.assertEqual(deep["nested_pairs"], [[1, 0], [2, 0], [2, 1]])
        self.assertEqual(deep["nesting_pair_count"], 3)
        partial = forest.analyze_path("NNEENN")
        self.assertEqual(partial["chords"], [[0, 3], [1, 2]])
        self.assertEqual(partial["parents"], [None, 0])
        self.assertEqual(partial["unmatched_north_positions"], [4, 5])
        self.assertEqual((partial["area"], partial["statistic"]), (2, 8))

    def test_04_endpoint_closed_formulas(self) -> None:
        for n in range(1, 81):
            row = forest.endpoint_certificate(n)["endpoints"]
            self.assertEqual(row["zero"]["statistic"], n * n)
            self.assertEqual(row["full"]["statistic"], 0)
            self.assertEqual(row["high"]["statistic"], 1)
            self.assertTrue(all(item["nesting_pair_count"] == 0 for item in row.values()))

    def test_05_area_one_complete_classification(self) -> None:
        for n in range(2, 9):
            expected = {forest.area_one_word(n, i) for i in range(n)}
            actual = {word for word in research.enumerate_paths(n)
                      if research.area(word) == 1}
            self.assertEqual(expected, actual)
            for i in range(n):
                row = forest.analyze_path(forest.area_one_word(n, i))
                self.assertEqual(row["nesting_pair_count"], int(i < n - 1))

    def test_06_area_one_nesting_census_and_values(self) -> None:
        for n in range(2, 81):
            row = forest.area_one_certificate(n)
            self.assertEqual(row["nesting_pair_counts"], [1] * (n - 1) + [0])
            self.assertEqual(row["statistic_values"],
                             [n * n] * (n - 1) + [n * n - 1])
            self.assertEqual(row["minimum_statistic"], n * n - 1)
            self.assertEqual(row["W_n_joint_cell"], [1, n * n])
            self.assertEqual(row["B_n_joint_cell"], [1, n * n - 1])

    def test_07_full_area_transpose_obstruction_every_order(self) -> None:
        for n in range(2, 101):
            word = "NNEE" + "NE" * (n - 2)
            row = forest.path_record(word)
            self.assertEqual((row["area"], row["statistic"]), (1, n * n))
            self.assertEqual(forest.statistic("N" * (2 * n)), 0)
            # Symmetry would require (n^2,1); the unique full-area path gives (n^2,0).

    def test_08_near_full_transpose_is_realized_not_an_obstruction(self) -> None:
        for n in range(2, 81):
            high = forest.path_record("N" * (2 * n - 1) + "E")
            self.assertEqual((high["area"], high["statistic"]), (n * n - 1, 1))
            area_one = forest.area_one_certificate(n)
            self.assertEqual(area_one["B_n_joint_cell"], [1, n * n - 1])
            self.assertEqual(area_one["statistic_values"].count(n * n - 1), 1)

    def test_09_main_witness_rebuild_and_hash(self) -> None:
        result = forest.verify_witness()
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), 65554)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(result["summary"]["paths_checked"], 4706)
        self.assertEqual(result["summary"]["forest_regrouping_checks"], 4706)
        self.assertEqual(result["summary"]["noncrossing_pair_checks"], 47302)
        self.assertEqual(result["summary"]["joint_cells_checked"], 672)
        self.assertEqual(result["summary"]["area_one_paths_checked"], 1274)
        self.assertEqual(result["summary"]["full_transpose_obstructions"], 49)
        self.assertEqual(result["summary"]["partner_candidates_constructed"], 0)

    def test_10_independent_stdlib_replays(self) -> None:
        for option in ([], ["-O"]):
            subprocess.run([sys.executable, *option, str(INDEPENDENT)], cwd=ROOT,
                           env=environment(), check=True, capture_output=True, text=True)

    def test_11_main_rebuild_and_optimized_refusal(self) -> None:
        command = [sys.executable,
                   str(ROOT / "src/typeb/transport/nesting_chord_forest.py"), "--verify"]
        subprocess.run(command, cwd=ROOT, env=environment(), check=True,
                       capture_output=True, text=True)
        refused = subprocess.run([sys.executable, "-O", *command[1:]], cwd=ROOT,
                                 env=environment(), capture_output=True, text=True)
        self.assertEqual(refused.returncode, 2)

    def test_12_refuses_overwrite_and_tampering(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "new.json"
            forest.write_new({"round": 169}, output)
            with self.assertRaises(forest.VerificationError):
                forest.write_new({"round": 170}, output)
            saved = json.loads(WITNESS.read_bytes())
            saved["summary"]["paths_checked"] += 1
            tampered = Path(folder) / "tampered.json"
            tampered.write_bytes(forest.canonical_bytes(saved))
            with self.assertRaises(forest.VerificationError):
                forest.verify_witness(tampered)

    def test_13_no_saved_target_or_solver_dependency(self) -> None:
        for path in (ROOT / "src/typeb/transport/nesting_chord_forest.py", INDEPENDENT):
            text = path.read_text()
            self.assertNotIn("data/polynomials.json", text)
            self.assertNotIn("load_targets", text)
            self.assertNotIn("gurobi", text.lower())
            self.assertNotIn("z3", text.lower())
        result = forest.verify_witness()
        self.assertFalse(result["metadata"]["target_file_read"])
        self.assertFalse(result["metadata"]["saved_target_compared"])
        self.assertFalse(result["metadata"]["solver_used"])

    def test_14_isolated_saved_target_audit(self) -> None:
        targets = research.load_targets(ROOT / "data/polynomials.json")
        for n in range(1, 5):
            candidate = Counter()
            for word in research.enumerate_paths(n):
                row = forest.path_record(word)
                candidate[(row["area"], row["statistic"])] += 1
            self.assertEqual(candidate == targets[n], n == 1)
            self.assertEqual(len(candidate), [2, 6, 16, 39][n - 1])
            self.assertEqual(len(targets[n]), [2, 6, 20, 55][n - 1])
            if n == 2:
                differences = [(key, candidate[key], targets[n][key])
                               for key in sorted(set(candidate) | set(targets[n]))
                               if candidate[key] != targets[n][key]]
                self.assertEqual(differences, [((1, 1), 0, 1), ((1, 4), 1, 0)])

    def test_15_registry_documentation_and_old_witnesses(self) -> None:
        import yaml
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text())
        self.assertEqual(registry["snapshot"]["through_round"], 186)
        self.assertEqual(len(registry["claims"]), 300)
        claims = {row["id"]: row for row in registry["claims"]}
        for identifier in ("T233", "T234", "T235"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/嵌套弦森林转置障碍.md").read_text()
        self.assertIn("公开未检出", theorem)
        self.assertIn("不开始第170轮", theorem)
        self.assertIn("不构成外部首创", theorem)
        expected = {
            "见证/运输/mixed-filter-chain.json":
                "5d2329ba03bba78e8f308aab148475922ba3df867600d5f57c13af3ba2354ff8",
            "见证/运输/signed-diagonal-dinv.json":
                "ab59814d5d7ab4a1c8ff2c8d7d741511d90c6e9bf901c53e01bf61b7ee9eb498",
            "见证/运输/dual-diagonal-area-rank.json":
                "f6ed2173d5d0cdb5aa8697b72fba0334c1c0977b6eed6bfba3de9f00c3cdbb5a",
            "见证/运输/astb-zero-return-three-pattern.json":
                "fe747f18c8aff6c4ed5490162c6d7b4912a8aabcdb405635b68f0ea498b73b14",
            "见证/运输/astb-zero-return-block-obstruction.json":
                "e4394a4ed123c91bcf32411c83c6db0b3b8906c771a448857cff79495a288ed7",
            "见证/运输/astb-zero-return-major-boundary.json":
                "70867b673df85e4724eccccc9f8f9f0f8b99781635cfb0409df5442b6120c39f",
            "见证/运输/astb-zero-return-inversion-pairing.json":
                "7101bac21896002a816eeb9798596e6fa9d9e01cd2dfec3745d5e9cb3efc2b84",
        }
        for name, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
