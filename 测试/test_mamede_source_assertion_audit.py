"""第181轮聚焦验收：坐标方向与源文逆证明断言的任意阶反例。"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.transport import mamede_source_assertion_audit as audit
from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import mamede_rank_three_area as previous

WITNESS = ROOT / "见证/运输/mamede-source-assertion-audit.json"
EXPECTED_SHA256 = "3fdbb8b3d98e16ccea1144639ee0e7d56be7f6f82ce21e5624d98afe660633a4"
EXPECTED_BYTES = 10456


def run_python(*args: str, optimized: bool = False) -> subprocess.CompletedProcess[bytes]:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(args)
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(ROOT / "src")
    return subprocess.run(command, cwd=ROOT, env=environment,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)


class Round181SourceAssertionAuditTests(unittest.TestCase):
    def test_01_main_rebuild_fixed_size_and_hash(self) -> None:
        result = run_python("src/typeb/transport/mamede_source_assertion_audit.py", "--verify")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        report = json.loads(result.stdout)
        raw = WITNESS.read_bytes()
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["round"], 181)
        self.assertEqual(len(raw), EXPECTED_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(report["sha256"], EXPECTED_SHA256)
        self.assertEqual(raw, audit.canonical_bytes(audit.build_analysis()))

    def test_02_independent_euclidean_verifier_byte_identity(self) -> None:
        result = run_python("测试/只读Mamede源文断言审计验证.py")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        self.assertEqual(result.stdout, audit.canonical_bytes(audit.build_analysis()))

    def test_03_independent_optimized_mode_byte_identity(self) -> None:
        result = run_python("测试/只读Mamede源文断言审计验证.py", optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        source = (ROOT / "测试/只读Mamede源文断言审计验证.py").read_text(encoding="utf-8")
        self.assertNotRegex(source, r"(?m)^\s*assert\s")
        self.assertNotIn("import typeb", source)
        self.assertNotIn("from typeb", source)

    def test_04_coordinate_orientation_and_formal_expression(self) -> None:
        orientation = audit.coordinate_orientation_audit()
        self.assertTrue(orientation["code_output_order_matches_paper"])
        self.assertFalse(orientation["previous_rounds_transposed_t_and_l"])
        self.assertFalse(orientation["coordinate_transposition_explains_round_179_failure"])
        self.assertFalse(orientation["rounds_179_and_180_require_correction_for_this_reason"])
        self.assertFalse(orientation["editorial_inequality_note"]["used_to_establish_the_counterexample"])
        legal = audit.formal_sum_coordinates(7, 3, 4)
        self.assertEqual(legal, rank1.simple_coordinates(7, previous.sum_root(3, 4)))
        illegal = audit.formal_sum_coordinates(7, 4, 3)
        self.assertEqual(illegal, (2, 2, 2, 2, 0, 0, 0))
        vector = rank1.coordinate_vector(7, illegal)
        self.assertEqual(vector, (0, 0, 0, 2, 0, 0, 0))
        self.assertIsNone(audit.positive_root_label(7, vector))

    def test_05_closed_family_nc_trace_area_and_remaining_roots(self) -> None:
        for n in (7, 8, 50):
            row = audit.family_replay(n)
            self.assertEqual(row["w"][:7], [5, 3, 4, 2, 1, -7, -6])
            self.assertEqual(row["fixed_points_added"], list(range(8, n + 1)))
            self.assertTrue(row["forward_image_is_nc"])
            self.assertEqual((row["rank"], row["input_area_sum"], row["output_area"]), (4, 33, 33))
            self.assertEqual(row["nontrivial_positive_cycles"], ["(1,5)", "(2,3,4)", "(6,-7)"])
            self.assertEqual(row["printed_pair_t_1_l_1"], [4, 3])
            self.assertFalse(row["intended_positive_sum_inequality_t_1_less_than_l_1"])
            expression = row["printed_first_sum_expression"]
            self.assertTrue(expression["terminal_interval_is_empty"])
            self.assertEqual(expression["written_terminal_interval_start_and_end"], [5, 3])
            self.assertEqual(expression["nonzero_simple_root_coordinates"],
                             [[1, 2], [2, 2], [3, 2], [4, 2]])
            self.assertEqual(expression["nonzero_euclidean_coordinates"], [[4, 2]])
            self.assertEqual(expression["formal_value"], "2e4")
            self.assertFalse(expression["is_positive_root"])
            self.assertEqual(row["remaining_printed_output_roots"], ["e5-e1", "e6-e2", "e7-e3"])
            self.assertTrue(row["contradicts_printed_antichain_assertion"])
            self.assertEqual(row["local_coordinate_swap_would_give"], "e4+e3")
            self.assertFalse(row["local_coordinate_swap_is_a_printed_rule"])
            self.assertFalse(row["general_coordinate_swap_repair_proved"])

    def test_06_arbitrary_order_theorem_and_evidence_boundary(self) -> None:
        result = audit.build_analysis()
        theorem = result["arbitrary_order_theorem"]
        summary = result["summary"]
        self.assertTrue(theorem["source_assertion_counterexample"])
        self.assertTrue(theorem["proved_without_finite_enumeration"])
        self.assertIn("every n>=7", theorem["fixed_point_embedding"])
        self.assertIn("2e4", theorem["statement"])
        self.assertTrue(theorem["printed_inverse_proof_gap_located"])
        self.assertFalse(theorem["mamede_forward_bijection_refuted"])
        self.assertFalse(theorem["round_178_area_theorem_refuted"])
        self.assertEqual(summary["source_assertion_counterexample_proved_for_all_n_at_least"], 7)
        self.assertEqual(summary["source_versions_directly_compared"], 2)
        self.assertFalse(summary["coordinate_transposition_of_previous_rounds_detected"])
        self.assertFalse(summary["rounds_179_180_require_correction_for_coordinate_orientation"])
        for key in ("inverse_repair_constructed", "area_counterexample",
                    "mamede_forward_bijection_refuted", "round_178_area_theorem_refuted",
                    "saved_target_coefficients_used", "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(summary[key], key)
        self.assertFalse(result["metadata"]["target_file_read"])
        self.assertFalse(result["metadata"]["solver_used"])
        self.assertFalse(result["metadata"]["github_uploaded"])

    def test_07_correction_search_is_not_a_nonexistence_claim(self) -> None:
        result = audit.build_analysis()
        search = result["metadata"]["targeted_public_correction_search"]
        self.assertFalse(search["formal_correction_for_this_inverse_construction_located"])
        self.assertIn("not a proof that none exists", search["scope"])
        self.assertIn("not an exhaustive bibliographic theorem",
                      result["evidence_boundary"]["source_search"])
        self.assertIn("logically distinct", result["evidence_boundary"]["not_a_forward_counterexample"])
        self.assertFalse(result["summary"]["formal_correction_located_in_targeted_search"])

    def test_08_optimized_refusal_overwrite_refusal_and_tamper_rejection(self) -> None:
        refused = run_python("src/typeb/transport/mamede_source_assertion_audit.py", "--verify",
                             optimized=True)
        self.assertEqual(refused.returncode, 2)
        self.assertIn(b"optimized mode is refused", refused.stderr)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            path.write_bytes(b"do not overwrite\n")
            with self.assertRaises(audit.VerificationError):
                audit.write_new(audit.build_analysis(), path)
            self.assertEqual(path.read_bytes(), b"do not overwrite\n")
            path.write_bytes(WITNESS.read_bytes())
            changed = json.loads(path.read_text(encoding="utf-8"))
            changed["summary"]["printed_first_expression_is_positive_root"] = True
            path.write_bytes(audit.canonical_bytes(changed))
            with self.assertRaises(audit.VerificationError):
                audit.verify_witness(path)

    def test_09_rounds_175_to_180_formal_witnesses_unchanged(self) -> None:
        expected = {
            "mamede-rank-one-area.json": (15997, "20eb6307381b30b863c5eee4ffcf36b263bc6fa75a9b769e1e685d72ad468e2b"),
            "mamede-rank-two-area.json": (26768, "1de3e0d9dffd43e6f7344bd4a417682adff2209432aa675eb2eeb8aae0b21a06"),
            "mamede-rank-three-area.json": (11425, "2938acd0c99718611f6aca505607efe5861e382cff411799f109f7969f1cc973"),
            "mamede-arbitrary-rank-area.json": (12517, "f30fd333293f3503cdd88cb66261cdc07439edf5e4aeb4c1f7b04fbce18a5c0f"),
            "mamede-literal-inverse-obstruction.json": (7552, "0b4291f1a17301c51af55137a2eb897eb922666ddc965c3ef7580b0ff4f5e2a4"),
            "mamede-cycle-variant-closure.json": (12129, "38e131bf6ea0a0326cef9d2985a02b9a1e69b43a5528926db88a1b38eeac92c5"),
        }
        for name, (size, digest) in expected.items():
            raw = (ROOT / "见证/运输" / name).read_bytes()
            self.assertEqual(len(raw), size, name)
            self.assertEqual(hashlib.sha256(raw).hexdigest(), digest, name)

    def test_10_registry_documentation_quick_entry_and_no_target(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text(encoding="utf-8"))
        claims = {claim["id"]: claim for claim in registry["claims"]}
        self.assertEqual(registry["snapshot"]["through_round"], 185)
        self.assertEqual(len(claims), 297)
        for claim_id in ("T269", "T270", "T271"):
            claim = claims[claim_id]
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(claim["witnesses"], [{
                "path": "见证/运输/mamede-source-assertion-audit.json",
                "sha256": EXPECTED_SHA256,
            }])
        document = (ROOT / "文档/定理/Mamede源文逆证明断言审计.md").read_text(encoding="utf-8")
        for text in ("第187节", "定理187.1", "定理187.2", "2e_4", "(4,3)",
                     "每个整数 \\(n\\ge7\\)", "不证明不存在勘误", "不自动开始第182轮"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读Mamede源文断言审计验证.py")', quick)
        self.assertIn('run("src/typeb/transport/mamede_source_assertion_audit.py", "--verify")', quick)
        for path in (ROOT / "src/typeb/transport/mamede_source_assertion_audit.py",
                     ROOT / "测试/只读Mamede源文断言审计验证.py"):
            source = path.read_text(encoding="utf-8")
            self.assertNotIn("保存目标多项式", source)
            self.assertNotRegex(source, r"\b(?:z3|sympy|scipy|pysat)\b")


if __name__ == "__main__":
    unittest.main()
