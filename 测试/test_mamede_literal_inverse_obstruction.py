#!/usr/bin/env python3
"""第179轮聚焦验收：字面逆算法的任意阶障碍与独立双模式重放。"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from typeb.transport import mamede_arbitrary_rank_area as ar
from typeb.transport import mamede_literal_inverse_obstruction as obstacle

ROOT = Path(__file__).resolve().parents[1]
WITNESS = obstacle.DEFAULT_WITNESS
INDEPENDENT = ROOT / "测试" / "只读Mamede字面逆算法障碍验证.py"
EXPECTED_HASH = "0b4291f1a17301c51af55137a2eb897eb922666ddc965c3ef7580b0ff4f5e2a4"


def environment() -> dict[str, str]:
    env = os.environ.copy()
    old = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(ROOT / "src") + (os.pathsep + old if old else "")
    return env


class MamedeLiteralInverseObstructionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.saved = json.loads(cls.raw)

    def test_01_formal_witness_rebuild_hash_and_summary(self) -> None:
        result = obstacle.verify_witness()
        self.assertEqual(self.raw, obstacle.canonical_bytes(result))
        self.assertEqual(len(self.raw), 7552)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_HASH)
        summary = result["summary"]
        self.assertEqual(summary["nn_antichains_checked"], 4706)
        self.assertEqual(summary["successful_literal_roundtrips"], 4705)
        self.assertEqual(summary["invalid_literal_inverse_outputs"], 1)
        self.assertEqual(summary["arbitrary_order_failure_proved_for_all_n_at_least"], 7)
        self.assertTrue(summary["literal_inverse_interface_adjudicated_negatively"])
        self.assertFalse(summary["original_problem_solved"])

    def test_02_independent_standard_library_verifier(self) -> None:
        completed = subprocess.run(
            [sys.executable, str(INDEPENDENT)], cwd=ROOT, check=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        self.assertEqual(completed.stdout, self.raw)
        self.assertEqual(hashlib.sha256(completed.stdout).hexdigest(), EXPECTED_HASH)

    def test_03_independent_optimized_verifier(self) -> None:
        completed = subprocess.run(
            [sys.executable, "-O", str(INDEPENDENT)], cwd=ROOT, check=True,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        self.assertEqual(completed.stdout, self.raw)
        self.assertEqual(hashlib.sha256(completed.stdout).hexdigest(), EXPECTED_HASH)

    def test_04_complete_roundtrip_census_and_minimality(self) -> None:
        counts = [2, 6, 20, 70, 252, 924, 3432]
        rows = self.saved["finite_roundtrip_census"]
        self.assertEqual([row["nn_antichains_checked"] for row in rows], counts)
        for row in rows:
            total = row["nn_antichains_checked"]
            self.assertEqual(row["nc_images_checked"], total)
            self.assertEqual(row["distinct_nc_images"], total)
            self.assertEqual(row["successful_literal_roundtrips"]
                             + row["invalid_literal_inverse_outputs"], total)
            expected_failures = 1 if row["order"] == 7 else 0
            self.assertEqual(row["invalid_literal_inverse_outputs"], expected_failures)
            self.assertEqual(len(row["failures"]), expected_failures)
            for rank, count in row["rank_antichain_counts"]:
                self.assertEqual(count, obstacle.previous.choose(row["order"], rank) ** 2)
        failure = rows[-1]["failures"][0]
        self.assertEqual(failure["rank"], 4)
        self.assertEqual(failure["invalid_pair"], [4, 3])
        self.assertEqual(failure["w"], [5, 3, 4, 2, 1, -7, -6])

    def test_05_fixed_point_family_and_literal_trace(self) -> None:
        replays = self.saved["fixed_point_family_replays"]
        self.assertEqual([row["order"] for row in replays], [7, 8, 50])
        for row in replays:
            n = row["order"]
            self.assertEqual(row["w"], list(obstacle.embedded_permutation(n)))
            self.assertEqual(row["fixed_points_added"], list(range(8, n + 1)))
            self.assertEqual(row["literal_trace"]["T_descending"], [4])
            self.assertEqual(row["literal_trace"]["F_st_ascending"], [2, 3, 4])
            self.assertEqual(row["literal_trace"]["L_st_ascending"], [3, 5, 6, 7])
            self.assertEqual(row["literal_trace"]["sum_root_pairs_t_l"], [[4, 3]])
            self.assertTrue(row["forward_image_is_nc"])
            self.assertEqual(row["input_area_sum"], row["output_area"])
            self.assertEqual(row["output_area"], 33)
        theorem = self.saved["arbitrary_order_theorem"]
        self.assertTrue(theorem["proved_without_finite_enumeration"])
        self.assertFalse(theorem["literal_inverse_is_well_defined_for_every_order"])
        self.assertFalse(theorem["inverse_repair_constructed"])
        self.assertFalse(theorem["mamede_forward_bijection_refuted"])
        self.assertFalse(theorem["round_178_area_theorem_refuted"])

    def test_06_round_178_seam_is_same_non_area_counterexample(self) -> None:
        seam = ar.literal_inverse_seam()
        self.assertEqual(seam["invalid_first_sum_root_pair_t_less_than_last_required"], [4, 3])
        self.assertEqual(seam["w"], [5, 3, 4, 2, 1, -7, -6])
        self.assertEqual(seam["input_area_sum"], seam["output_area"])
        self.assertFalse(seam["area_counterexample"])
        old_raw = ar.DEFAULT_WITNESS.read_bytes()
        self.assertEqual(hashlib.sha256(old_raw).hexdigest(),
                         "f30fd333293f3503cdd88cb66261cdc07439edf5e4aeb4c1f7b04fbce18a5c0f")
        old = json.loads(old_raw)
        self.assertFalse(old["summary"]["literal_inverse_interface_closed"])
        self.assertTrue(old["summary"]["arbitrary_rank_area_additivity_proved"])

    def test_07_optimized_main_overwrite_and_tampering_are_refused(self) -> None:
        script = ROOT / "src/typeb/transport/mamede_literal_inverse_obstruction.py"
        refused = subprocess.run(
            [sys.executable, "-O", str(script), "--verify"], cwd=ROOT,
            env=environment(), capture_output=True, text=True,
        )
        self.assertEqual(refused.returncode, 2)
        self.assertIn("optimized mode is refused", refused.stderr)
        with self.assertRaises(obstacle.VerificationError):
            obstacle.write_new({}, WITNESS)
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "new.json"
            obstacle.write_new({"round": 179}, output)
            with self.assertRaises(obstacle.VerificationError):
                obstacle.write_new({"round": 180}, output)
            tampered_data = json.loads(self.raw)
            tampered_data["summary"]["invalid_literal_inverse_outputs"] += 1
            tampered = Path(folder) / "tampered.json"
            tampered.write_bytes(obstacle.canonical_bytes(tampered_data))
            with mock.patch.object(obstacle, "build_analysis", return_value=self.saved):
                with self.assertRaises(obstacle.VerificationError):
                    obstacle.verify_witness(tampered)

    def test_08_round_175_to_178_witnesses_unchanged(self) -> None:
        expected = {
            "mamede-rank-one-area.json":
                "20eb6307381b30b863c5eee4ffcf36b263bc6fa75a9b769e1e685d72ad468e2b",
            "mamede-rank-two-area.json":
                "1de3e0d9dffd43e6f7344bd4a417682adff2209432aa675eb2eeb8aae0b21a06",
            "mamede-rank-three-area.json":
                "2938acd0c99718611f6aca505607efe5861e382cff411799f109f7969f1cc973",
            "mamede-arbitrary-rank-area.json":
                "f30fd333293f3503cdd88cb66261cdc07439edf5e4aeb4c1f7b04fbce18a5c0f",
        }
        for name, digest in expected.items():
            raw = (ROOT / "见证" / "运输" / name).read_bytes()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), digest)

    def test_09_registry_documentation_quick_entry_and_no_target(self) -> None:
        import yaml
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text())
        self.assertEqual(registry["snapshot"]["through_round"], 185)
        self.assertEqual(len(registry["claims"]), 297)
        self.assertFalse(registry["snapshot"]["original_problem_solved"])
        claims = {row["id"]: row for row in registry["claims"]}
        for identifier in ("T263", "T264", "T265"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertFalse(claims[identifier]["conditional_target"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/Mamede字面逆算法任意阶障碍.md").read_text()
        for phrase in ("每个 \\(n\\ge7\\)", "不动点嵌入", "不是面积反例",
                       "不自动开始第180轮"):
            self.assertIn(phrase, theorem)
        quick = (ROOT / "测试/快速检查.py").read_text()
        self.assertIn("只读Mamede字面逆算法障碍验证.py", quick)
        self.assertIn("mamede_literal_inverse_obstruction.py", quick)
        for path in (ROOT / "src/typeb/transport/mamede_literal_inverse_obstruction.py", INDEPENDENT):
            text = path.read_text()
            self.assertNotIn("data/polynomials.json", text)
            self.assertNotIn("load_targets", text)
            self.assertNotIn("gurobi", text.lower())
            self.assertNotIn("z3", text.lower())
            self.assertNotIn("assert ", text)
        metadata = self.saved["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])


if __name__ == "__main__":
    unittest.main()
