"""第182轮聚焦验收：坐标接口、配置唯一性与不依赖 g 的双射证明。"""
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

from typeb.transport import mamede_rubey_stump_bijection as bijection

WITNESS = ROOT / "见证/运输/mamede-rubey-stump-bijection.json"
INDEPENDENT = ROOT / "测试/只读MamedeRubeyStump独立双射验证.py"
EXPECTED_SHA256 = "0000943549a9c029273df5de7eab6d26258c8c77741757ac71b031d66c2bb643"
EXPECTED_BYTES = 11441


def run_python(*args: str, optimized: bool = False) -> subprocess.CompletedProcess[bytes]:
    command = [sys.executable]
    if optimized:
        command.append("-O")
    command.extend(args)
    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(ROOT / "src")
    return subprocess.run(command, cwd=ROOT, env=environment,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)


class Round182RubeyStumpBijectionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = bijection.build_analysis()

    def test_01_main_rebuild_fixed_size_and_hash(self) -> None:
        result = run_python("src/typeb/transport/mamede_rubey_stump_bijection.py", "--verify")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        report = json.loads(result.stdout)
        raw = WITNESS.read_bytes()
        self.assertEqual(report["status"], "ok")
        self.assertEqual(report["round"], 182)
        self.assertEqual(len(raw), EXPECTED_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_SHA256)
        self.assertEqual(report["sha256"], EXPECTED_SHA256)
        self.assertEqual(report["summary"], self.result["summary"])
        self.assertEqual(raw, bijection.canonical_bytes(self.result))

    def test_02_independent_euclidean_verifier_byte_identity(self) -> None:
        result = run_python("测试/只读MamedeRubeyStump独立双射验证.py")
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        self.assertEqual(result.stdout, bijection.canonical_bytes(self.result))
        source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("import typeb", source)
        self.assertNotIn("from typeb", source)

    def test_03_independent_optimized_mode_byte_identity(self) -> None:
        result = run_python("测试/只读MamedeRubeyStump独立双射验证.py", optimized=True)
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, WITNESS.read_bytes())
        source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotRegex(source, r"(?m)^\s*assert\s")

    def test_04_root_order_partition_orders_and_block_identity(self) -> None:
        self.assertEqual(bijection.athanasiadis_root(4, ("short", 1, 0)),
                         ("short", 4, 0))
        self.assertEqual(bijection.athanasiadis_root(4, ("difference", 2, 1)),
                         ("difference", 3, 4))
        self.assertEqual(bijection.athanasiadis_coordinates(4, ("short", 4, 0)),
                         (0, 0, 0, 1))
        self.assertEqual(bijection.athanasiadis_coordinates(4, ("difference", 3, 4)),
                         (0, 0, 1, 0))
        replay = bijection.coordinate_formula_replay(4)
        self.assertEqual(replay["positive_roots"], 16)
        self.assertEqual(replay["root_order_pairs_checked"], 256)
        self.assertTrue(replay["nn_order_sent_to_rs_order"])
        self.assertTrue(replay["nc_order_sent_to_reversed_rs_order"])
        warning = self.result["literal_coordinate_warning"]
        u = tuple(warning["input_signed_permutation"])
        key = bijection.triple_predicted_rs_configuration(3, u)
        self.assertEqual(key, (frozenset({1, 2}), frozenset({3})))
        theorem = self.result["arbitrary_order_theorem"]
        self.assertIn("unique type B NC", theorem["uniqueness_premise"])
        self.assertIn("so uniqueness gives", theorem["injectivity"])
        self.assertIn("NC uniqueness gives", theorem["surjectivity"])

    def test_05_arbitrary_order_theorem_does_not_use_or_repair_g(self) -> None:
        theorem = self.result["arbitrary_order_theorem"]
        self.assertEqual(theorem["proved_for_all_n_at_least"], 1)
        self.assertFalse(theorem["uses_printed_inverse_g"])
        self.assertFalse(theorem["repairs_printed_inverse_g"])
        self.assertFalse(theorem["finite_enumeration_used_in_proof"])
        self.assertIn("For every n>=1", theorem["statement"])
        self.assertIn("Rubey--Stump", theorem["coincidence"])
        metadata = self.result["metadata"]
        self.assertFalse(metadata["printed_inverse_g_called"])
        self.assertFalse(metadata["inverse_repair_constructed"])
        self.assertFalse(metadata["third_party_full_text_added_to_repository"])
        self.assertTrue(self.result["summary"][
            "round_181_source_inverse_counterexample_remains_valid"])

    def test_06_finite_census_and_formula_replay_counts(self) -> None:
        rows = self.result["finite_verification"]
        self.assertEqual([row["nn_antichains_checked"] for row in rows],
                         [2, 6, 20, 70, 252, 924])
        self.assertEqual([row["unique_nn_configurations"] for row in rows],
                         [2, 6, 20, 70, 252, 924])
        self.assertEqual([row["unique_nc_configurations"] for row in rows],
                         [2, 6, 20, 70, 252, 924])
        self.assertEqual([row["conjugated_rubey_stump_map_matches"] for row in rows],
                         [2, 6, 20, 70, 252, 924])
        self.assertEqual([row["naive_untransformed_configuration_mismatches"] for row in rows],
                         [0, 0, 2, 17, 96, 459])
        summary = self.result["summary"]
        self.assertEqual(summary["nn_antichains_checked"], 1274)
        self.assertEqual(summary["naive_untransformed_configuration_mismatches"], 574)
        self.assertEqual(summary["coordinate_formula_replay_orders"], [1, 2, 3, 6, 20])
        self.assertEqual(summary["root_order_pairs_checked"], 161394)
        self.assertIn("not the proof", self.result["evidence_boundary"]["arbitrary_order"])

    def test_07_literal_coordinate_warning_is_not_a_literature_counterexample(self) -> None:
        warning = bijection.literal_coordinate_warning()
        self.assertEqual(warning["input"], ["e2", "e3-e1"])
        self.assertEqual(warning["forward_output"], ["e3", "e2-e1"])
        self.assertEqual(warning["input_signed_permutation"], [3, -2, 1])
        self.assertEqual(warning["output_signed_permutation"], [2, 1, -3])
        self.assertEqual(warning["identity_labels_input_rs_configuration"], [[1, 2], [3]])
        self.assertEqual(warning["identity_labels_output_rs_configuration"], [[1, 3], [2]])
        self.assertEqual(warning["conjugated_input_rs_configuration"], [[1, 2], [3]])
        self.assertEqual(warning["conjugated_output_rs_configuration"], [[1, 2], [3]])
        self.assertFalse(warning["identity_labels_preserve_rs_configuration"])
        self.assertTrue(warning["conjugated_labels_preserve_rs_configuration"])
        self.assertFalse(warning["literature_coincidence_claim_refuted"])

    def test_08_area_dependency_scope_and_original_problem_boundary(self) -> None:
        boundary = self.result["evidence_boundary"]
        self.assertIn("never required global injectivity", boundary["area_dependency"])
        self.assertIn("without changing", boundary["area_dependency"])
        self.assertIn("after the explicit rho/Q", boundary["coordinate_scope"])
        summary = self.result["summary"]
        self.assertFalse(summary["round_178_area_formula_changed"])
        self.assertFalse(summary["round_178_area_proof_needs_global_bijectivity"])
        for key in ("printed_inverse_g_repaired", "saved_target_coefficients_used",
                    "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(summary[key], key)
        metadata = self.result["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["github_uploaded"])

    def test_09_optimized_refusal_overwrite_refusal_tamper_and_old_hashes(self) -> None:
        refused = run_python("src/typeb/transport/mamede_rubey_stump_bijection.py", "--verify",
                             optimized=True)
        self.assertEqual(refused.returncode, 2)
        self.assertIn(b"optimized mode is refused", refused.stderr)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            path.write_bytes(b"do not overwrite\n")
            with self.assertRaises(bijection.VerificationError):
                bijection.write_new(self.result, path)
            self.assertEqual(path.read_bytes(), b"do not overwrite\n")
            changed = json.loads(WITNESS.read_text(encoding="utf-8"))
            changed["summary"]["printed_inverse_g_repaired"] = True
            path.write_bytes(bijection.canonical_bytes(changed))
            with self.assertRaises(bijection.VerificationError):
                bijection.verify_witness(path)
        expected = {
            "mamede-rank-one-area.json": (15997, "20eb6307381b30b863c5eee4ffcf36b263bc6fa75a9b769e1e685d72ad468e2b"),
            "mamede-rank-two-area.json": (26768, "1de3e0d9dffd43e6f7344bd4a417682adff2209432aa675eb2eeb8aae0b21a06"),
            "mamede-rank-three-area.json": (11425, "2938acd0c99718611f6aca505607efe5861e382cff411799f109f7969f1cc973"),
            "mamede-arbitrary-rank-area.json": (12517, "f30fd333293f3503cdd88cb66261cdc07439edf5e4aeb4c1f7b04fbce18a5c0f"),
            "mamede-literal-inverse-obstruction.json": (7552, "0b4291f1a17301c51af55137a2eb897eb922666ddc965c3ef7580b0ff4f5e2a4"),
            "mamede-cycle-variant-closure.json": (12129, "38e131bf6ea0a0326cef9d2985a02b9a1e69b43a5528926db88a1b38eeac92c5"),
            "mamede-source-assertion-audit.json": (10456, "3fdbb8b3d98e16ccea1144639ee0e7d56be7f6f82ce21e5624d98afe660633a4"),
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
        for claim_id in ("T272", "T273", "T274"):
            claim = claims[claim_id]
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["conditional_target"])
            self.assertEqual(claim["witnesses"], [{
                "path": "见证/运输/mamede-rubey-stump-bijection.json",
                "sha256": EXPECTED_SHA256,
            }])
        document = (ROOT / "文档/定理/MamedeRubeyStump独立双射证明.md").read_text(encoding="utf-8")
        for text in ("第188节", "定理188.1", "定理188.2", "定理188.3",
                     "\\rho\\circ f\\circ\\rho^{-1}", "每个 \\(n\\ge1\\)",
                     "不调用、不修复", "不自动开始第183轮"):
            self.assertIn(text, document)
        quick = (ROOT / "测试/快速检查.py").read_text(encoding="utf-8")
        self.assertIn('run("测试/只读MamedeRubeyStump独立双射验证.py")', quick)
        self.assertIn('run("src/typeb/transport/mamede_rubey_stump_bijection.py", "--verify")', quick)
        for path in (ROOT / "src/typeb/transport/mamede_rubey_stump_bijection.py", INDEPENDENT):
            source = path.read_text(encoding="utf-8")
            self.assertNotIn("保存目标多项式", source)
            self.assertNotRegex(source, r"\b(?:z3|sympy|scipy|pysat)\b")


if __name__ == "__main__":
    unittest.main()
