#!/usr/bin/env python3
from __future__ import annotations

import ast
import hashlib
import inspect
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
from typeb.transport import branch01_gaussian_activation_criterion as branch

MODULE = ROOT / "src/typeb/transport/branch01_gaussian_activation_criterion.py"
INDEPENDENT = ROOT / "测试/只读分支01第035轮高斯激活判据验证.py"
WITNESS = ROOT / "见证/运输/branch01-gaussian-activation-criterion.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_MODULE_SHA256 = "d6619060a74e4e0d3890aaed5c38a42263a391a07f0f2e03083d80e5cfd3e5a1"
EXPECTED_INDEPENDENT_SHA256 = "46c414c6eac33bbb6ab5f4fc1577504e1c944e6782b9731e9b2f94a88c987480"
EXPECTED_WITNESS_SHA256 = "56b518bfe533f13b756bbb45297f4e323310345fbbd679d178ec34542f85bdc5"
EXPECTED_AUDIT_SHA256 = "fbe540c3a8af5adc3f25e7195f07110eeacbec7c9161e7732689cc984ad01c0f"
EXPECTED_RESULT_SHA256 = "c2956d5d03c7819dcb6c481090097418aecbbe1057ca889e5573c97dae7307e3"
ROUND34_WITNESS_SHA256 = "1d70021351e90d610481bc1b3b9c80971ae9c8aba63a0904abfdf1af482504b9"
ROUND34_MODULE_SHA256 = "ff2c4cd8f8475ce70da6705aac891f4b0e2abd037c6a4cd06a7fd911781efcd1"
ROUND34_INDEPENDENT_SHA256 = "137ea8becdaf6c98c32f5735c82757ff0792698052b0e10a15a25f78447c6770"
ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round035Test(unittest.TestCase):
    def test_01_unique_witness_counts_scope_and_previous_identity(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(WITNESS.stat().st_size, 35451)
        verification = branch.verify_witness()
        self.assertEqual(verification["claim_ids"], ["B01-T110", "B01-T111"])
        self.assertEqual(verification["result_sha256"], EXPECTED_RESULT_SHA256)
        witness = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertIsNone(witness["previous_round_commit"])
        self.assertEqual(witness["previous_round_witness_sha256"],
                         ROUND34_WITNESS_SHA256)
        result = witness["result"]
        expected_counts = {
            "direct_full_rank_checks": 56,
            "direct_prefix_rank_checks": 56,
            "constructed_prefix_rank_checks": 56,
            "active_type_pass_checks": 194,
            "postonset_line_checks": 49,
            "preonset_rows": 7,
            "final_offset_checks": 42,
            "excess_activation_events": 2,
            "negative_final_height_replays": 14,
            "quadratic_unbounded_offset_replays": 16,
            "violations": 0,
        }
        for key, value in expected_counts.items():
            self.assertEqual(result[key], value)
        scope = result["scope"]
        for key in ("fixed_prefix_iff_eventual_affine_rank",
                    "eventual_prefix_implies_all_order_prefix",
                    "finite_excess_activation_criterion",
                    "finite_negative_height_sufficient"):
            self.assertTrue(scope[key])
        for key in ("finite_negative_height_necessary",
                    "uniform_decision_algorithm_for_arbitrary_coefficients",
                    "non_affine_eventual_rank_classified",
                    "arbitrary_infinite_coefficient_sequence_classified",
                    "minimal_prefix_classified", "original_problem_solved"):
            self.assertFalse(scope[key])
        self.assertEqual(list((ROOT / "见证/运输").glob(
            "*gaussian-activation-criterion*.json")), [WITNESS])

    def test_02_all_56_full_prefix_ranks_and_194_active_passages(self) -> None:
        full_checks = prefix_checks = pass_checks = 0
        for q in branch.AUDIT_Q:
            for model in branch.models_at(q):
                certificate = branch.model_certificate(q, model)
                for m in branch.AUDIT_M:
                    rank = branch.certified_rank(certificate, m)
                    self.assertEqual(branch.direct_activation_audit_rank(q, m, model), rank)
                    full_checks += 1
                    self.assertEqual(branch.constructed_prefix_rank(certificate, m), rank)
                    self.assertEqual(branch.direct_activation_audit_rank(
                        q, m, model, certificate["cutoff_from_affine_onset"]), rank)
                    prefix_checks += 1
                    for d, coefficient in branch.active_coefficients(q, m, model).items():
                        self.assertGreaterEqual(
                            branch.base.gaussian_ratio(q, m, d, rank), coefficient)
                        pass_checks += 1
        self.assertEqual((full_checks, prefix_checks, pass_checks), (56, 56, 194))
        result = branch.build_model_audit()
        self.assertEqual(len(result["model_certificates"]), 7)
        self.assertEqual(len(result["rank_replays"]), 56)

    def test_03_delayed_attainer_and_genuine_excess_activation(self) -> None:
        delayed = branch.model_certificate(2, "delayed_attainer")
        self.assertEqual((delayed["offset"], delayed["attainer"],
                          delayed["attainer_exact_onset"], delayed["affine_onset"],
                          delayed["cutoff_from_affine_onset"]), (0, 2, 4, 4, 4))
        self.assertEqual(delayed["prefix_types"], [1, 2, 3, 4])
        self.assertEqual([branch.certified_rank(delayed, m) for m in branch.AUDIT_M],
                         [1, 3, 5, 8, 10, 12, 14, 16])
        self.assertEqual(delayed["last_excess"], {})
        for q in branch.AUDIT_Q:
            single = branch.model_certificate(q, "single_negative")
            self.assertEqual((single["offset"], single["attainer_exact_onset"],
                              single["cutoff_from_excess_activation"]), (-3, 3, 3))
            self.assertEqual(single["last_excess"], {"2": 2})
            self.assertEqual(single["prefix_types"], [2])
            self.assertEqual([branch.certified_rank(single, m) for m in branch.AUDIT_M],
                             [1, 2, 3, 5, 7, 9, 11, 13])
            self.assertEqual(branch.point.window_rank(q, 2, branch.q_power(q, -3), 2), 2)
            self.assertGreater(2, 2 * 2 - 3)
        events = branch.build_model_audit()["excess_activation_replays"]
        self.assertEqual([(row["q"], row["d"], row["m"]) for row in events],
                         [(2, 2, 2), (3, 2, 2)])

    def test_04_infinite_negative_height_is_not_a_prefix_obstruction(self) -> None:
        for q in branch.AUDIT_Q:
            certificate = branch.model_certificate(q, "negative_height")
            self.assertEqual(certificate["prefix_types"], [1])
            self.assertEqual(certificate["last_excess"], {})
            for d in range(2, 13):
                coefficient = branch.coefficient_at(q, d, "negative_height")
                self.assertEqual(coefficient, branch.q_power(q, -d * d))
                self.assertLessEqual(coefficient, 1)
                offset = branch.final_offset(q, d, coefficient)
                self.assertEqual(offset, 1 - 2 * d)
                self.assertLess(offset + d, 0)
            for m in branch.AUDIT_M:
                self.assertEqual(branch.direct_activation_audit_rank(
                    q, m, "negative_height"), 2 * m - 1)
                self.assertEqual(branch.constructed_prefix_rank(certificate, m), 2 * m - 1)
            positive = branch.model_certificate(q, "positive")
            self.assertEqual(positive["prefix_types"], [1])
        rows = branch.build_model_audit()["negative_height_replays"]
        self.assertEqual(len(rows), 14)
        self.assertTrue(all(row["final_height"] < 0 for row in rows))

    def test_05_quadratic_offsets_are_unbounded_not_merely_unsampled(self) -> None:
        for q in branch.AUDIT_Q:
            for d in range(1, 13):
                coefficient = branch.previous.quadratic_coefficient(q, d)
                self.assertEqual(branch.final_offset(q, d, coefficient), d * d - d)
                self.assertEqual(branch.quadratic_offset(d), d * d - d)
                if d >= 3:
                    self.assertGreater(branch.quadratic_offset(d), d)
        self.assertEqual([branch.quadratic_offset(d) for d in range(1, 9)],
                         [0, 2, 6, 12, 20, 30, 42, 56])
        self.assertEqual(len(branch.build_model_audit()["quadratic_offset_replays"]), 16)

    def test_06_four_audit_replays_and_dual_optimized_verification(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                           PYTHONPATH=str(ROOT / "src"))
        commands = (
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_activation_criterion", "--audit-json"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_activation_criterion", "--audit-json"],
            [sys.executable, str(INDEPENDENT), "--audit-json"],
            [sys.executable, "-O", str(INDEPENDENT), "--audit-json"],
        )
        outputs = []
        for command in commands:
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stderr, b"")
            outputs.append(completed.stdout)
        self.assertTrue(all(output == outputs[0] for output in outputs))
        self.assertEqual(hashlib.sha256(outputs[0]).hexdigest(), EXPECTED_AUDIT_SHA256)
        self.assertEqual(json.loads(outputs[0])["result"], branch.build_model_audit())
        for command in (
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_activation_criterion", "--verify"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_activation_criterion", "--verify"],
            [sys.executable, str(INDEPENDENT), "--verify"],
            [sys.executable, "-O", str(INDEPENDENT), "--verify"],
        ):
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stderr, b"")
            self.assertIn(b"B01-T110", completed.stdout)
            self.assertIn(b"B01-T111", completed.stdout)
            self.assertIn(b"verified", completed.stdout)

    def test_07_no_overwrite_registry_claims_and_frozen_round034(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            branch.write_unique_witness(path)
            first = path.read_bytes()
            self.assertEqual(first, WITNESS.read_bytes())
            with self.assertRaises(branch.VerificationError):
                branch.write_unique_witness(path)
            self.assertEqual(path.read_bytes(), first)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 120)
        self.assertEqual(registry["snapshot"]["claim_count"], 281)
        self.assertEqual(len(registry["claims"]), 281)
        for key in ("gaussian_fixed_prefix_activation_criterion_classified",
                    "gaussian_eventual_affine_rank_iff_fixed_prefix_proved",
                    "gaussian_negative_height_finiteness_sufficient"):
            self.assertTrue(registry["snapshot"][key])
        self.assertFalse(registry["snapshot"]["gaussian_negative_height_finiteness_necessary"])
        for key in ("gaussian_arbitrary_family_uniform_finite_representation_classified",
                    "gaussian_infinite_root_envelope_classified",
                    "gaussian_arbitrary_infinite_coefficient_sequence_classified",
                    "original_problem_solved"):
            self.assertFalse(registry["snapshot"][key])
        for index, claim in enumerate(registry["claims"], 1):
            self.assertEqual(claim["id"], f"B01-T{index:03d}")
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertFalse(claim["solver_used"])
            self.assertEqual(sha256(ROOT / claim["witnesses"][0]["path"]),
                             claim["witnesses"][0]["sha256"])
        for index, claim_id in ((109, "B01-T110"), (110, "B01-T111")):
            newest = registry["claims"][index]
            self.assertEqual(newest["id"], claim_id)
            self.assertEqual(newest["witnesses"][0]["path"],
                             "见证/运输/branch01-gaussian-activation-criterion.json")
            self.assertEqual(newest["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        previous = registry["claims"][108]
        self.assertEqual(previous["id"], "B01-T109")
        self.assertEqual(previous["witnesses"][0]["sha256"], ROUND34_WITNESS_SHA256)
        old = json.loads((ROOT / "见证/运输/branch01-gaussian-infinite-root-boundary.json")
                         .read_text(encoding="utf-8"))
        self.assertFalse(old["result"]["scope"]["general_activation_criterion_classified"])

    def test_08_ast_independence_construction_and_safety(self) -> None:
        for path in (MODULE, INDEPENDENT, Path(__file__)):
            source = path.read_text(encoding="utf-8")
            ast.parse(source, filename=str(path))
            self.assertFalse(any(byte < 32 and byte not in (9, 10, 13)
                                 for byte in path.read_bytes()))
        independent_source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", independent_source)
        self.assertNotIn("import typeb", independent_source)
        self.assertIn("gaussian(q, n - 1, k - 1)", independent_source)
        for constructor in (branch.activation_cutoff, branch.certified_rank,
                            branch.model_certificate, branch.quadratic_offset):
            source = inspect.getsource(constructor)
            self.assertNotIn("direct_activation_audit_rank", source)
            self.assertNotIn("WITNESS", source)
            self.assertNotIn("solver", source.lower())
        self.assertEqual(sha256(ROOT / "src/typeb/transport/branch01_gaussian_infinite_root_boundary.py"),
                         ROUND34_MODULE_SHA256)
        self.assertEqual(sha256(ROOT / "测试/只读分支01第034轮高斯无限根边界验证.py"),
                         ROUND34_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "见证/运输/branch01-gaussian-infinite-root-boundary.json"),
                         ROUND34_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), ROOT_README_SHA256)
        self.assertFalse((ROOT / ".git").exists())
        record = (ROOT / "思维过程/分支01/第035轮-2026-12-13.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("不自动开始第036轮", record)


if __name__ == "__main__":
    unittest.main()
