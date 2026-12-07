"""第180轮聚焦验收：正循环代表、旋转及并列排序的任意阶无修复闭环。"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import mamede_cycle_variant_closure as cycle
from typeb.transport import mamede_literal_inverse_obstruction as obstacle
from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import mamede_rank_three_area as previous

WITNESS = ROOT / "见证/运输/mamede-cycle-variant-closure.json"
EXPECTED_SHA256 = "38e131bf6ea0a0326cef9d2985a02b9a1e69b43a5528926db88a1b38eeac92c5"
EXPECTED_BYTES = 12129


def run_python(*args: str, optimized: bool = False) -> subprocess.CompletedProcess[bytes]:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(args)
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(ROOT / "src")
    return subprocess.run(command, cwd=ROOT, env=environment,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)


class Round180CycleVariantClosureTests(unittest.TestCase):
    def test_01_main_rebuild_fixed_size_and_hash(self) -> None:
        result = run_python("src/typeb/transport/mamede_cycle_variant_closure.py", "--verify")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        report = json.loads(result.stdout)
        raw = WITNESS.read_bytes()
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["round"], 180)
        self.assertEqual(len(raw), EXPECTED_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(report["sha256"], EXPECTED_SHA256)
        self.assertEqual(raw, cycle.canonical_bytes(cycle.build_analysis()))

    def test_02_independent_euclidean_verifier_byte_identity(self) -> None:
        result = run_python("测试/只读Mamede循环变体闭环验证.py")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        self.assertEqual(result.stdout, cycle.canonical_bytes(cycle.build_analysis()))

    def test_03_independent_optimized_mode_byte_identity(self) -> None:
        result = run_python("测试/只读Mamede循环变体闭环验证.py", optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        source = (ROOT / "测试/只读Mamede循环变体闭环验证.py").read_text(encoding="utf-8")
        self.assertNotRegex(source, r"(?m)^\s*assert\s")

    def test_04_complete_cycle_rotation_and_tied_sort_census(self) -> None:
        for n in (7, 8, 50):
            w, variants, choices, ordered = cycle.enumerate_root_sequences(n)
            self.assertEqual(w, obstacle.embedded_permutation(n))
            self.assertEqual((choices, ordered, len(variants)), (12, 16, 4))
            self.assertTrue(all(row["occurrences"] == 4 for row in variants))
            self.assertEqual(set(variant["roots"] for variant in variants),
                             set(cycle.expected_root_sequences()))
            self.assertEqual(cycle.admissible_rotations([1, 5]), [[1, 5], [5, 1]])
            self.assertEqual(cycle.admissible_rotations([2, 3, 4]),
                             [[2, 3, 4], [3, 4, 2], [4, 2, 3]])
            self.assertEqual(cycle.admissible_rotations([6, -7]), [[6, -7], [7, -6]])

    def test_05_exact_four_branch_classification(self) -> None:
        row = cycle.family_replay(7)
        variants = {item["branch"]: item for item in row["variants"]}
        self.assertEqual(list(variants), [
            "rotation_product_reversed", "standard_illegal_pair",
            "tied_order_non_antichain", "tied_swap_product_reversed",
        ])
        standard = variants["standard_illegal_pair"]
        self.assertTrue(standard["product_equals_input"])
        self.assertEqual(standard["invalid_pairs"], [[4, 3]])
        self.assertEqual(standard["literal_trace"]["T_descending"], [4])
        self.assertEqual(standard["literal_trace"]["F_st_ascending"], [2, 3, 4])
        self.assertEqual(standard["literal_trace"]["L_st_ascending"], [3, 5, 6, 7])

        legal = variants["tied_order_non_antichain"]
        self.assertTrue(legal["product_equals_input"])
        self.assertEqual(legal["literal_trace"]["sum_root_pairs_t_l"], [[3, 4]])
        self.assertEqual(legal["literal_trace"]["invalid_pairs_t_must_be_less_than_l"], [])
        self.assertEqual(legal["literal_output"],
                         ["e4+e3", "e5-e1", "e6-e2", "e7-e2"])
        self.assertFalse(legal["literal_output_is_nn_antichain"])
        self.assertEqual(legal["comparable_output_pair"], ["e6-e2", "e7-e2"])

        for branch in ("rotation_product_reversed", "tied_swap_product_reversed"):
            self.assertFalse(variants[branch]["product_equals_input"])
            self.assertEqual(variants[branch]["product"], [5, 4, 2, 3, 1, -7, -6])
        self.assertEqual(row["product_preserving_root_sequences"], 2)
        self.assertEqual(row["successful_inverse_sequences"], 0)

    def test_06_fixed_point_family_area_and_round_179_seam(self) -> None:
        result = cycle.build_analysis()
        self.assertEqual([row["order"] for row in result["fixed_point_family_replays"]],
                         [7, 8, 50])
        for n, row in zip((7, 8, 50), result["fixed_point_family_replays"]):
            w = obstacle.embedded_permutation(n)
            self.assertEqual(row["fixed_points_added"], list(range(8, n + 1)))
            self.assertTrue(previous.kd.is_noncrossing(w))
            self.assertEqual(previous.kd.reflection_length(w), 4)
            self.assertEqual(rank1.transported_area(w), 33)
            self.assertEqual(row["old_round_179_trace_confirmed"]["sum_root_pairs_t_l"], [[4, 3]])
            self.assertEqual(row["cycle_representative_rotation_choices"], 12)
            self.assertEqual(row["ordered_sort_variants_before_deduplication"], 16)
            self.assertEqual(row["distinct_root_sequences"], 4)
            self.assertEqual(row["successful_inverse_sequences"], 0)

    def test_07_arbitrary_order_theorem_and_evidence_boundary(self) -> None:
        result = cycle.build_analysis()
        theorem = result["arbitrary_order_theorem"]
        summary = result["summary"]
        self.assertIn("every NC element", theorem["general_fixed_point_functoriality"])
        self.assertIn("not numerical extrapolation", theorem["local_exact_classification"])
        self.assertFalse(theorem["cycle_variant_repair_exists_within_adjudicated_interface"])
        self.assertFalse(theorem["mamede_forward_bijection_refuted"])
        self.assertFalse(theorem["round_178_area_theorem_refuted"])
        self.assertFalse(theorem["round_179_obstruction_refuted"])
        self.assertEqual(summary["cycle_variant_closure_proved_for_all_n_at_least"], 7)
        self.assertEqual(summary["product_preserving_root_sequences_per_order"], 2)
        self.assertEqual(summary["invalid_standard_sequences_per_order"], 1)
        self.assertEqual(summary["non_nesting_output_sequences_per_order"], 1)
        self.assertEqual(summary["product_reversing_sequences_per_order"], 2)
        for key in ("paper_native_cycle_variant_repair_found", "inverse_repair_constructed",
                    "area_counterexample", "mamede_forward_bijection_refuted",
                    "saved_target_coefficients_used", "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(summary[key], key)
        self.assertFalse(result["metadata"]["target_file_read"])
        self.assertFalse(result["metadata"]["solver_used"])
        self.assertFalse(result["metadata"]["github_uploaded"])

    def test_08_optimized_refusal_overwrite_refusal_and_tamper_rejection(self) -> None:
        refused = run_python("src/typeb/transport/mamede_cycle_variant_closure.py", "--verify",
                             optimized=True)
        self.assertEqual(refused.returncode, 2)
        self.assertIn(b"optimized mode is refused", refused.stderr)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            path.write_bytes(b"do not overwrite\n")
            with self.assertRaises(cycle.VerificationError):
                cycle.write_new(cycle.build_analysis(), path)
            self.assertEqual(path.read_bytes(), b"do not overwrite\n")
            path.write_bytes(WITNESS.read_bytes())
            changed = json.loads(path.read_text(encoding="utf-8"))
            changed["summary"]["successful_inverse_sequences_per_order"] = 1
            path.write_bytes(cycle.canonical_bytes(changed))
            with self.assertRaises(cycle.VerificationError):
                cycle.verify_witness(path)

    def test_09_rounds_175_to_179_formal_witnesses_unchanged(self) -> None:
        expected = {
            "mamede-rank-one-area.json": (15997, "20eb6307381b30b863c5eee4ffcf36b263bc6fa75a9b769e1e685d72ad468e2b"),
            "mamede-rank-two-area.json": (26768, "1de3e0d9dffd43e6f7344bd4a417682adff2209432aa675eb2eeb8aae0b21a06"),
            "mamede-rank-three-area.json": (11425, "2938acd0c99718611f6aca505607efe5861e382cff411799f109f7969f1cc973"),
            "mamede-arbitrary-rank-area.json": (12517, "f30fd333293f3503cdd88cb66261cdc07439edf5e4aeb4c1f7b04fbce18a5c0f"),
            "mamede-literal-inverse-obstruction.json": (7552, "0b4291f1a17301c51af55137a2eb897eb922666ddc965c3ef7580b0ff4f5e2a4"),
        }
        for name, (size, digest) in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual(len(raw), size, name)
            self.assertEqual(hashlib.sha256(raw).hexdigest(), digest, name)

    def test_10_registry_documentation_quick_entry_and_no_target(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text(encoding="utf-8"))
        claims = {claim["id"]: claim for claim in registry["claims"]}
        self.assertEqual(registry["snapshot"]["through_round"], 186)
        self.assertEqual(len(claims), 300)
        for claim_id in ("T266", "T267", "T268"):
            claim = claims[claim_id]
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(claim["witnesses"], [{
                "path": "见证/运输/mamede-cycle-variant-closure.json",
                "sha256": EXPECTED_SHA256,
            }])
        document = (ROOT / "文档/定理/Mamede正循环变体任意阶闭环.md").read_text(encoding="utf-8")
        for text in ("第186节", "12", "16", "四种", "(4,3)", "e_6-e_2", "e_7-e_2",
                     "每个 $n\\ge7$", "不宣称", "不自动开始第181轮"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读Mamede循环变体闭环验证.py")', quick)
        self.assertIn('run("src/typeb/transport/mamede_cycle_variant_closure.py", "--verify")', quick)
        for path in (ROOT / "src/typeb/transport/mamede_cycle_variant_closure.py",
                     ROOT / "测试/只读Mamede循环变体闭环验证.py"):
            source = path.read_text(encoding="utf-8")
            self.assertNotIn("保存目标多项式", source)
            self.assertNotRegex(source, r"\b(?:z3|sympy|scipy|pysat)\b")


if __name__ == "__main__":
    unittest.main()
