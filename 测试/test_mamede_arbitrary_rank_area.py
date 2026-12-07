#!/usr/bin/env python3
"""第178轮聚焦验收：任意秩 Mamede 面积运输与独立双模式重放。"""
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

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ar.DEFAULT_WITNESS
INDEPENDENT = ROOT / "测试" / "只读Mamede任意秩面积验证.py"
EXPECTED_HASH = "f30fd333293f3503cdd88cb66261cdc07439edf5e4aeb4c1f7b04fbce18a5c0f"


def environment() -> dict[str, str]:
    env = os.environ.copy()
    old = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(ROOT / "src") + (os.pathsep + old if old else "")
    return env


class MamedeArbitraryRankAreaTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.saved = json.loads(cls.raw)

    def test_01_formal_witness_rebuild_hash_and_summary(self) -> None:
        result = ar.verify_witness()
        self.assertEqual(self.raw, ar.canonical_bytes(result))
        self.assertEqual(len(self.raw), 12517)
        self.assertEqual(hashlib.sha256(self.raw).hexdigest(), EXPECTED_HASH)
        summary = result["summary"]
        self.assertEqual(summary["nn_antichains_checked"], 4706)
        self.assertEqual(summary["full_nc_elements_matched"], 4706)
        self.assertEqual(summary["signed_permutations_scanned_for_full_comparison"], 695482)
        self.assertTrue(summary["arbitrary_rank_area_additivity_proved"])
        self.assertTrue(summary["arbitrary_rank_type_height_law_proved"])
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

    def test_04_complete_order_census_and_all_area_checks(self) -> None:
        counts = [2, 6, 20, 70, 252, 924, 3432]
        scans = [2, 8, 48, 384, 3840, 46080, 645120]
        self.assertEqual([row["nn_antichains_checked"] for row in self.saved["exhaustive_orders"]], counts)
        self.assertEqual([row["signed_permutations_scanned_for_full_comparison"]
                          for row in self.saved["exhaustive_orders"]], scans)
        for row in self.saved["exhaustive_orders"]:
            total = row["nn_antichains_checked"]
            self.assertEqual(row["nc_images_checked"], total)
            self.assertEqual(row["distinct_nc_images"], total)
            self.assertEqual(row["full_nc_elements_matched"], total)
            for key in ("direct_rev_brenti_area_checks", "compact_area_checks",
                        "nn_block_functional_checks", "nc_block_functional_checks",
                        "triple_preservation_checks", "input_singleton_area_additivity_checks",
                        "output_singleton_area_additivity_checks", "type_height_area_law_checks",
                        "nc_rank_checks"):
                self.assertEqual(row[key], total)
            for rank, count in row["rank_antichain_counts"]:
                self.assertEqual(count, ar.choose(row["order"], rank) ** 2)

    def test_05_literal_inverse_seam_is_isolated_not_an_area_counterexample(self) -> None:
        seam = ar.literal_inverse_seam()
        self.assertEqual((seam["order"], seam["rank"]), (7, 4))
        self.assertEqual(seam["literal_T_descending"], [4])
        self.assertEqual(seam["literal_F_st_ascending"], [2, 3, 4])
        self.assertEqual(seam["literal_L_st_ascending"], [3, 5, 6, 7])
        self.assertEqual(seam["invalid_first_sum_root_pair_t_less_than_last_required"], [4, 3])
        self.assertEqual(seam["input_area_sum"], seam["output_area"])
        self.assertEqual(seam["output_area"], 33)
        self.assertTrue(seam["forward_image_is_nc"])
        self.assertFalse(seam["area_counterexample"])
        self.assertFalse(seam["used_by_arbitrary_rank_proof"])
        summary = self.saved["summary"]
        self.assertFalse(summary["literal_inverse_interface_closed"])
        self.assertFalse(summary["seven_order_four_root_area_counterexample"])
        self.assertFalse(summary["inverse_algorithm_used_in_proof"])
        self.assertFalse(summary["inverse_algorithm_used_in_area_or_bijection_checks"])

    def test_06_published_example_and_count_formula_replay(self) -> None:
        published = ar.published_example_regression()
        self.assertEqual(published["area"], 65)
        self.assertFalse(published["inverse_used"])
        replay = ar.verify_count_formula_replay()
        self.assertEqual(replay["order_range"], [1, 50])
        self.assertEqual(replay["orders_checked"], 50)
        self.assertIn("no finite count is used as the arbitrary-order proof", replay["scope"])

    def test_07_optimized_main_overwrite_and_tampering_are_refused(self) -> None:
        script = ROOT / "src/typeb/transport/mamede_arbitrary_rank_area.py"
        refused = subprocess.run(
            [sys.executable, "-O", str(script), "--verify"], cwd=ROOT,
            env=environment(), capture_output=True, text=True,
        )
        self.assertEqual(refused.returncode, 2)
        self.assertIn("optimized mode is refused", refused.stderr)
        with self.assertRaises(ar.VerificationError):
            ar.write_new({}, WITNESS)
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "new.json"
            ar.write_new({"round": 178}, output)
            with self.assertRaises(ar.VerificationError):
                ar.write_new({"round": 179}, output)
            tampered_data = json.loads(self.raw)
            tampered_data["summary"]["nn_antichains_checked"] += 1
            tampered = Path(folder) / "tampered.json"
            tampered.write_bytes(ar.canonical_bytes(tampered_data))
            with mock.patch.object(ar, "build_analysis", return_value=self.saved):
                with self.assertRaises(ar.VerificationError):
                    ar.verify_witness(tampered)

    def test_08_round_175_to_177_witnesses_unchanged(self) -> None:
        expected = {
            "mamede-rank-one-area.json":
                "20eb6307381b30b863c5eee4ffcf36b263bc6fa75a9b769e1e685d72ad468e2b",
            "mamede-rank-two-area.json":
                "1de3e0d9dffd43e6f7344bd4a417682adff2209432aa675eb2eeb8aae0b21a06",
            "mamede-rank-three-area.json":
                "2938acd0c99718611f6aca505607efe5861e382cff411799f109f7969f1cc973",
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
        for identifier in ("T260", "T261", "T262"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertFalse(claims[identifier]["conditional_target"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/Mamede任意秩面积可加性.md").read_text()
        for phrase in ("任意阶、任意秩总证明", "共同块泛函", "不需要先构造",
                       "逆映射指标重配引理没有被提升", "不自动开始第179轮"):
            self.assertIn(phrase, theorem)
        quick = (ROOT / "测试/快速检查.py").read_text()
        self.assertIn("只读Mamede任意秩面积验证.py", quick)
        self.assertIn("mamede_arbitrary_rank_area.py", quick)
        for path in (ROOT / "src/typeb/transport/mamede_arbitrary_rank_area.py", INDEPENDENT):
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
