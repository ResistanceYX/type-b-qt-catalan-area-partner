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
from typeb.transport import branch01_gaussian_earliest_attainer as branch

MODULE = ROOT / "src/typeb/transport/branch01_gaussian_earliest_attainer.py"
INDEPENDENT = ROOT / "测试/只读分支01第036轮高斯最早达到者验证.py"
WITNESS = ROOT / "见证/运输/branch01-gaussian-earliest-attainer.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_MODULE_SHA256 = "d9d84a55074b7dc2418fd47783778856e33d2be9077d9d9e9fa22da908be4708"
EXPECTED_INDEPENDENT_SHA256 = "80caea788975c54d5b3860224b7c98d5258d8d061544b3b7e5e257fe538278fc"
EXPECTED_WITNESS_SHA256 = "afb3c38a3ca36fb61b843b5ba696c6ff2e1ae72c2cad0619b82be833828cd00d"
EXPECTED_AUDIT_SHA256 = "5eb7bc924702c9a2c747e3d856159401c8c3da2eed062824d90fa2e481ccb909"
EXPECTED_RESULT_SHA256 = "de7a65be9b185d0cf74d53289a2aaa71e097a740967882b8b6603eaa32fff588"
ROUND35_WITNESS_SHA256 = "56b518bfe533f13b756bbb45297f4e323310345fbbd679d178ec34542f85bdc5"
ROUND35_MODULE_SHA256 = "d6619060a74e4e0d3890aaed5c38a42263a391a07f0f2e03083d80e5cfd3e5a1"
ROUND35_INDEPENDENT_SHA256 = "46c414c6eac33bbb6ab5f4fc1577504e1c944e6782b9731e9b2f94a88c987480"
ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round036Test(unittest.TestCase):
    def test_01_unique_witness_counts_scope_and_previous_identity(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(WITNESS.stat().st_size, 42883)
        verification = branch.verify_witness()
        self.assertEqual(verification["claim_ids"], ["B01-T112", "B01-T113"])
        self.assertEqual(verification["result_sha256"], EXPECTED_RESULT_SHA256)
        witness = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertIsNone(witness["previous_round_commit"])
        self.assertEqual(witness["previous_round_witness_sha256"], ROUND35_WITNESS_SHA256)
        result = witness["result"]
        expected_counts = {
            "direct_full_rank_checks": 72,
            "direct_minimal_prefix_rank_checks": 72,
            "constructed_minimal_prefix_rank_checks": 72,
            "larger_prefix_rank_checks": 72,
            "direct_earliest_attainer_checks": 72,
            "terminal_earliest_attainer_checks": 57,
            "baseline_earliest_attainer_rows": 13,
            "failing_smaller_cutoffs": 12,
            "strict_deletion_checks": 91,
            "strict_attainment_events": 30,
            "alternative_singleton_rank_checks": 24,
            "tied_fixed_rank_checks": 30,
            "violations": 0,
        }
        for key, value in expected_counts.items():
            self.assertEqual(result[key], value, key)
        scope = result["scope"]
        for key in ("earliest_attainer_prefix_criterion",
                    "minimal_fixed_prefix_cutoff_classified",
                    "finite_terminal_reduction_proved",
                    "strict_sole_attainment_iff_universally_indispensable"):
            self.assertTrue(scope[key])
        for key in ("minimal_prefix_is_universal_representing_core",
                    "all_inclusion_minimal_representing_subfamilies_classified",
                    "uniform_decision_algorithm_for_arbitrary_coefficients",
                    "non_affine_eventual_rank_classified",
                    "arbitrary_infinite_coefficient_sequence_classified",
                    "original_problem_solved"):
            self.assertFalse(scope[key])

    def test_02_all_nine_proof_certificates_and_exact_cutoffs(self) -> None:
        expected = {
            "positive": (2, 1, [1]),
            "negative_height": (2, 1, [1]),
            "delayed_attainer": (4, 2, [1, 2]),
            "single_negative": (4, 2, [2]),
            "tied_substitutes": (2, 1, [1]),
        }
        self.assertEqual(sum(len(branch.models_at(q)) for q in branch.AUDIT_Q), 9)
        for q in branch.AUDIT_Q:
            for model in branch.models_at(q):
                certificate = branch.model_certificate(q, model)
                start, cutoff, prefix = expected[model]
                self.assertEqual(certificate["terminal_start"], start)
                self.assertEqual(certificate["minimal_cutoff"], cutoff)
                self.assertEqual(certificate["minimal_prefix_types"], prefix)
                early = {int(m): value for m, value in
                         certificate["early_earliest_attainers"].items()}
                self.assertEqual(branch.minimal_prefix_cutoff(
                    certificate["terminal_attainer"], start, early), cutoff)
                self.assertTrue(certificate["minimal_fixed_prefix_claimed"])
                self.assertFalse(certificate["universal_representing_core_claimed"])
        delayed = branch.model_certificate(2, "delayed_attainer")
        single = branch.model_certificate(2, "single_negative")
        self.assertEqual(delayed["round035_sufficient_cutoff"], 4)
        self.assertEqual(delayed["minimal_cutoff"], 2)
        self.assertEqual(single["round035_sufficient_cutoff"], 3)
        self.assertEqual(single["minimal_cutoff"], 2)
        with self.assertRaises(branch.VerificationError):
            branch.minimal_prefix_cutoff(2, 4, {1: 0, 2: 1})

    def test_03_all_72_ranks_prefixes_and_earliest_attainers(self) -> None:
        result = json.loads(WITNESS.read_text(encoding="utf-8"))["result"]
        self.assertEqual(len(result["rank_replays"]), 72)
        for row in result["rank_replays"]:
            q, model, m = row["q"], row["model"], row["m"]
            certificate = branch.model_certificate(q, model)
            rank = branch.certified_rank(certificate, m)
            earliest = branch.certified_earliest_attainer(certificate, m)
            self.assertEqual(rank, row["certified_rank"])
            self.assertEqual(earliest, row["certified_earliest_attainer"])
            self.assertEqual(branch.direct_family_rank_audit(q, m, model), rank)
            self.assertEqual(branch.direct_earliest_attainer_audit(q, m, model), earliest)
            cutoff = certificate["minimal_cutoff"]
            self.assertEqual(branch.direct_family_rank_audit(q, m, model, cutoff), rank)
            self.assertEqual(branch.constructed_minimal_prefix_rank(certificate, m), rank)
            self.assertEqual(branch.direct_family_rank_audit(q, m, model, cutoff + 1), rank)
            if earliest == 0:
                self.assertEqual(rank, m)

    def test_04_every_smaller_cutoff_fails_and_terminal_stabilizes(self) -> None:
        result = json.loads(WITNESS.read_text(encoding="utf-8"))["result"]
        self.assertEqual(len(result["failing_cutoff_replays"]), 12)
        for row in result["failing_cutoff_replays"]:
            q, model, cutoff = row["q"], row["model"], row["cutoff"]
            certificate = branch.model_certificate(q, model)
            self.assertLess(cutoff, certificate["minimal_cutoff"])
            failures = [m for m in branch.AUDIT_M
                        if branch.direct_family_rank_audit(q, m, model, cutoff)
                        != branch.certified_rank(certificate, m)]
            self.assertEqual(failures, row["failure_orders"])
            self.assertEqual(failures[0], row["first_failure"])
        for certificate in result["model_certificates"]:
            for m in range(certificate["terminal_start"], 9):
                self.assertEqual(branch.certified_earliest_attainer(certificate, m),
                                 certificate["terminal_attainer"])

    def test_05_tied_substitutes_refute_universal_core_for_both_q(self) -> None:
        for q in branch.AUDIT_Q:
            certificate = branch.model_certificate(q, "tied_substitutes")
            self.assertEqual(certificate["minimal_prefix_types"], [1])
            self.assertEqual(branch.coefficient_at(q, 1, "tied_substitutes"), Fraction(1))
            self.assertEqual(branch.coefficient_at(q, 2, "tied_substitutes"),
                             branch.q_power(q, 2))
            for d in (1, 2):
                coefficient = branch.coefficient_at(q, d, "tied_substitutes")
                self.assertEqual(branch.previous.final_offset(q, d, coefficient), -1)
                self.assertEqual(branch.previous.exact_onset(q, d, coefficient), d)
                self.assertEqual(branch.direct_strict_attainment_audit(
                    q, "tied_substitutes", d), [])
            for subset in ((1,), (2,)):
                for m in branch.AUDIT_M:
                    self.assertEqual(branch.direct_family_rank_audit(
                        q, m, "tied_substitutes", selected_types=subset), 2 * m - 1)
            self.assertEqual(branch.certified_earliest_attainer(certificate, 1), 0)
            for m in range(2, 9):
                self.assertEqual(branch.certified_earliest_attainer(certificate, m), 1)

    def test_06_delayed_alternative_single_baseline_and_audit_boundary(self) -> None:
        delayed = branch.model_certificate(2, "delayed_attainer")
        for m in branch.AUDIT_M:
            self.assertEqual(branch.direct_family_rank_audit(
                2, m, "delayed_attainer", selected_types=(2,)),
                branch.certified_rank(delayed, m))
        self.assertEqual(branch.direct_strict_attainment_audit(
            2, "delayed_attainer", 1), [])
        self.assertEqual(branch.direct_strict_attainment_audit(
            2, "delayed_attainer", 2), [4, 5, 6, 7, 8])
        for q in branch.AUDIT_Q:
            single = branch.model_certificate(q, "single_negative")
            self.assertEqual([branch.certified_earliest_attainer(single, m)
                              for m in range(1, 5)], [0, 0, 0, 2])
            self.assertEqual([branch.certified_rank(single, m) for m in range(1, 5)],
                             [1, 2, 3, 5])
            self.assertEqual(branch.direct_strict_attainment_audit(
                q, "single_negative", 2), [4, 5, 6, 7, 8])
        result = json.loads(WITNESS.read_text(encoding="utf-8"))["result"]
        for row in result["strict_indispensability_replays"]:
            self.assertTrue(row["finite_audit_only_not_a_nonexistence_proof"])
            self.assertNotIn("necessary_in_every_representing_subfamily", row)

    def test_07_four_audit_replays_and_dual_optimized_verification(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                           PYTHONPATH=str(ROOT / "src"))
        commands = (
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_earliest_attainer",
             "--audit-json"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_earliest_attainer",
             "--audit-json"],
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
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_earliest_attainer", "--verify"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_earliest_attainer", "--verify"],
            [sys.executable, str(INDEPENDENT), "--verify"],
            [sys.executable, "-O", str(INDEPENDENT), "--verify"],
        ):
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stderr, b"")
            self.assertIn(b"B01-T112", completed.stdout)
            self.assertIn(b"B01-T113", completed.stdout)
            self.assertIn(b"verified", completed.stdout)

    def test_08_no_overwrite_registry_claims_and_frozen_round035(self) -> None:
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
        for key in ("gaussian_earliest_attainer_prefix_envelope_classified",
                    "gaussian_minimal_fixed_prefix_cutoff_classified",
                    "gaussian_minimal_prefix_finite_terminal_reduction_proved",
                    "gaussian_strictly_indispensable_type_criterion_proved"):
            self.assertTrue(registry["snapshot"][key])
        for key in ("gaussian_minimal_prefix_is_universal_representing_core",
                    "gaussian_all_inclusion_minimal_representing_subfamilies_classified",
                    "gaussian_arbitrary_family_uniform_finite_representation_classified",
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
        for index, claim_id in ((111, "B01-T112"), (112, "B01-T113")):
            claim = registry["claims"][index]
            self.assertEqual(claim["id"], claim_id)
            self.assertEqual(claim["witnesses"][0]["path"],
                             "见证/运输/branch01-gaussian-earliest-attainer.json")
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        previous = registry["claims"][110]
        self.assertEqual(previous["id"], "B01-T111")
        self.assertEqual(previous["witnesses"][0]["sha256"], ROUND35_WITNESS_SHA256)
        old = json.loads((ROOT / "见证/运输/branch01-gaussian-activation-criterion.json")
                         .read_text(encoding="utf-8"))
        self.assertFalse(old["result"]["scope"]["minimal_prefix_classified"])

    def test_09_ast_independence_construction_and_safety(self) -> None:
        for path in (MODULE, INDEPENDENT, Path(__file__)):
            source = path.read_text(encoding="utf-8")
            ast.parse(source, filename=str(path))
            self.assertFalse(any(byte < 32 and byte not in (9, 10, 13)
                                 for byte in path.read_bytes()))
        independent_source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", independent_source)
        self.assertNotIn("import typeb", independent_source)
        self.assertIn("gaussian(q, n - 1, k - 1)", independent_source)
        for constructor in (branch.terminal_start, branch.minimal_prefix_cutoff,
                            branch.model_certificate, branch.certified_rank,
                            branch.certified_earliest_attainer):
            source = inspect.getsource(constructor)
            for forbidden in ("direct_family_rank_audit", "direct_earliest_attainer_audit",
                              "direct_strict_attainment_audit", "WITNESS", "solver"):
                self.assertNotIn(forbidden, source)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/branch01_gaussian_activation_criterion.py"),
                         ROUND35_MODULE_SHA256)
        self.assertEqual(sha256(ROOT / "测试/只读分支01第035轮高斯激活判据验证.py"),
                         ROUND35_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "见证/运输/branch01-gaussian-activation-criterion.json"),
                         ROUND35_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), ROOT_README_SHA256)
        self.assertFalse((ROOT / ".git").exists())
        record = (ROOT / "思维过程/分支01/第036轮-2026-12-13.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("不自动开始第037轮", record)


if __name__ == "__main__":
    unittest.main()
