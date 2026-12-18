#!/usr/bin/env python3
from __future__ import annotations

import ast
import hashlib
import inspect
import itertools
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
from typeb.transport import branch01_gaussian_infinite_root_boundary as branch
from typeb.transport import branch01_gaussian_pointwise_window as point

MODULE = ROOT / "src/typeb/transport/branch01_gaussian_infinite_root_boundary.py"
INDEPENDENT = ROOT / "测试/只读分支01第034轮高斯无限根边界验证.py"
WITNESS = ROOT / "见证/运输/branch01-gaussian-infinite-root-boundary.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_MODULE_SHA256 = "ff2c4cd8f8475ce70da6705aac891f4b0e2abd037c6a4cd06a7fd911781efcd1"
EXPECTED_INDEPENDENT_SHA256 = "137ea8becdaf6c98c32f5735c82757ff0792698052b0e10a15a25f78447c6770"
EXPECTED_WITNESS_SHA256 = "1d70021351e90d610481bc1b3b9c80971ae9c8aba63a0904abfdf1af482504b9"
EXPECTED_AUDIT_SHA256 = "14249e036d883f9aa74cca0746968dc6be71be3ef878395ee2ec0984a9660c2d"
EXPECTED_RESULT_SHA256 = "e70309fba4c069d50d0a88c67740ddbcb56c165e399e07441daf289e9dfe7792"
ROUND33_WITNESS_SHA256 = "85c8d7a88c4fc57284024abe7a6c1679c795bd640598f2b3d5d0796f7f1846cc"
ROUND33_MODULE_SHA256 = "4b3bb5535b6e7ebd036a8d54993ffadf1b903cca840e77d8bd0a32fe182e18a4"
ROUND33_INDEPENDENT_SHA256 = "68c008fc6b72f0ba420283dbd38a8f4fd1b1f16fe47a0bbdf452b447b7dc0e51"
ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round034Test(unittest.TestCase):
    def test_01_unique_witness_counts_scope_and_previous_identity(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(WITNESS.stat().st_size, 22725)
        verification = branch.verify_witness()
        self.assertEqual(verification["claim_ids"], ["B01-T108", "B01-T109"])
        self.assertEqual(verification["result_sha256"], EXPECTED_RESULT_SHA256)
        witness = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertIsNone(witness["previous_round_commit"])
        self.assertEqual(witness["previous_round_witness_sha256"],
                         ROUND33_WITNESS_SHA256)
        audit = witness["result"]
        expected_counts = {
            "positive_direct_rank_checks": 36,
            "positive_active_type_pass_checks": 234,
            "positive_single_type_prefix_checks": 36,
            "quadratic_direct_rank_checks": 20,
            "quadratic_exact_formula_checks": 19,
            "quadratic_active_type_pass_checks": 109,
            "quadratic_nonlatest_margin_checks": 90,
            "quadratic_previous_rank_failure_checks": 19,
            "quadratic_preonset_audit_rows": 1,
            "finite_prefix_subset_obstructions": 30,
            "root_growth_certificate_sets": 3,
            "violations": 0,
        }
        for key, value in expected_counts.items():
            self.assertEqual(audit[key], value)
        self.assertTrue(audit["scope"]["positive_model_all_m"])
        self.assertTrue(audit["scope"]["positive_model_single_type_prefix"])
        self.assertTrue(audit["scope"]["quadratic_model_eventual_exact_rank"])
        for key in ("quadratic_model_has_fixed_finite_prefix",
                    "finite_geometric_envelope_is_necessary_for_prefix",
                    "general_infinite_root_classified",
                    "general_activation_criterion_classified",
                    "original_problem_solved"):
            self.assertFalse(audit["scope"][key])
        self.assertEqual(list((ROOT / "见证/运输").glob(
            "*gaussian-infinite-root-boundary*.json")), [WITNESS])

    def test_02_positive_model_all_36_orders_and_active_types(self) -> None:
        direct_checks = pass_checks = prefix_checks = 0
        for q in branch.POSITIVE_Q:
            margin = branch.certified_margin(q)
            gamma = branch.product_lower_bound(q)
            self.assertGreater(gamma * branch.q_power(q, margin), 1)
            for m in branch.POSITIVE_M:
                constructed = branch.positive_rank(q, m)
                self.assertEqual(constructed, 2 * m - 1)
                prefix = point.window_rank(q, 1, Fraction(1), m)
                self.assertEqual(prefix, constructed)
                prefix_checks += 1
                for d in range(1, m + 1):
                    coefficient = branch.positive_coefficient(q, d, margin)
                    ratio = branch.base.gaussian_ratio(q, m, d, constructed)
                    self.assertGreaterEqual(ratio, coefficient)
                    pass_checks += 1
                    if d >= 2:
                        self.assertGreaterEqual(
                            gamma * branch.q_power(q, d * (d - 1)), coefficient)
                direct = branch.direct_infinite_root_boundary_audit_rank(
                    q, m, "positive")
                self.assertEqual(direct, constructed)
                direct_checks += 1
        self.assertEqual((direct_checks, pass_checks, prefix_checks), (36, 234, 36))

    def test_03_quadratic_19_certified_orders_and_one_excluded_initial_value(self) -> None:
        direct_checks = formula_checks = previous_checks = 0
        for q in branch.QUADRATIC_Q:
            margin = branch.certified_margin(q)
            gamma = branch.product_lower_bound(q)
            for m in branch.QUADRATIC_M:
                direct = branch.direct_infinite_root_boundary_audit_rank(
                    q, m, "quadratic")
                direct_checks += 1
                if m < margin:
                    self.assertEqual((q, m, direct), (2, 1, 2))
                    with self.assertRaises(branch.VerificationError):
                        branch.quadratic_rank(q, m)
                    continue
                constructed = branch.quadratic_rank(q, m)
                r = m * m + m
                self.assertEqual(constructed, r)
                self.assertEqual(direct, r)
                formula_checks += 1
                latest = branch.quadratic_coefficient(q, m)
                self.assertGreater(branch.base.gaussian_ratio(q, m, m, r), latest)
                self.assertLess(branch.base.gaussian_ratio(q, m, m, r - 1), latest)
                self.assertLess(branch.q_power(q, m ** 3 - m) / gamma, latest)
                previous_checks += 1
        self.assertEqual((direct_checks, formula_checks, previous_checks), (20, 19, 19))
        q2_rows = [row for row in branch.build_model_audit()["quadratic_rank_replays"]
                   if row["q"] == 2 and row["certified"]]
        self.assertEqual([row["direct_rank"] for row in q2_rows],
                         [6, 12, 20, 30, 42, 56, 72, 90, 110])

    def test_04_all_90_nonlatest_excess_margins(self) -> None:
        checks = 0
        for q in branch.QUADRATIC_Q:
            gamma = branch.product_lower_bound(q)
            margin = branch.certified_margin(q)
            for m in branch.QUADRATIC_M:
                if m < margin:
                    continue
                for d in range(1, m):
                    excess = branch.quadratic_excess(m, d)
                    self.assertEqual(excess, d * (m * m - m) + d * d - d ** 3)
                    self.assertGreaterEqual(excess, m)
                    self.assertGreater(gamma * branch.q_power(q, excess), 1)
                    checks += 1
                if m >= 2:
                    self.assertEqual(branch.quadratic_excess(m, 1), m * m - m)
                    self.assertEqual(branch.quadratic_excess(m, m - 1),
                                     2 * (m - 1) ** 2)
        self.assertEqual(checks, 90)

    def test_05_all_30_fixed_prefix_subset_obstructions(self) -> None:
        rows = []
        for q in branch.QUADRATIC_Q:
            m = 8
            full_rank = branch.quadratic_rank(q, m)
            self.assertEqual(full_rank, 72)
            for size in range(1, 5):
                for subset in itertools.combinations((1, 2, 3, 4), size):
                    prefix_rank = max(point.window_rank(
                        q, d, branch.quadratic_coefficient(q, d), m) for d in subset)
                    self.assertLess(prefix_rank, full_rank)
                    rows.append(full_rank - prefix_rank)
        self.assertEqual(len(rows), 30)
        self.assertEqual((min(rows), max(rows)), (44, 56))
        audit_rows = branch.build_model_audit()["finite_prefix_obstruction_replays"]
        self.assertEqual([row["strict_gap"] for row in audit_rows], rows)

    def test_06_infinite_root_growth_and_general_quadratic_obstruction(self) -> None:
        for q in branch.POSITIVE_Q:
            margin = branch.certified_margin(q)
            replay = branch.root_replays(q, margin)
            for degree, value in zip(replay["degrees"],
                                     replay["positive_log_q_roots"]):
                self.assertEqual(Fraction(value),
                                 Fraction(degree * (degree - 1) - margin, degree))
            for degree, value in zip(replay["degrees"],
                                     replay["quadratic_log_q_roots"]):
                self.assertEqual(Fraction(value), degree * degree)
            large = 10 ** 6
            self.assertGreater(Fraction(large * (large - 1) - margin, large),
                               large // 2)
            self.assertGreater(large * large, large // 2)
        # A nonempty finite prefix has eventual rank 2m+S; equality with m^2+m
        # at two sufficiently large orders already forces the impossible slopes.
        for offset in range(-5, 6):
            self.assertNotEqual((12 ** 2 + 12) - (2 * 12 + offset),
                                (13 ** 2 + 13) - (2 * 13 + offset))

    def test_07_four_audit_replays_and_dual_optimized_verification(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                           PYTHONPATH=str(ROOT / "src"))
        commands = (
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_infinite_root_boundary", "--audit-json"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_infinite_root_boundary", "--audit-json"],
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
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_infinite_root_boundary", "--verify"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_infinite_root_boundary", "--verify"],
            [sys.executable, str(INDEPENDENT), "--verify"],
            [sys.executable, "-O", str(INDEPENDENT), "--verify"],
        ):
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stderr, b"")
            self.assertIn(b"B01-T108", completed.stdout)
            self.assertIn(b"B01-T109", completed.stdout)
            self.assertIn(b"verified", completed.stdout)

    def test_08_no_overwrite_registry_claims_and_frozen_boundaries(self) -> None:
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
        for key in ("gaussian_infinite_root_fixed_prefix_positive_model_proved",
                    "gaussian_infinite_root_no_fixed_prefix_quadratic_model_proved"):
            self.assertTrue(registry["snapshot"][key])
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
        for index, claim_id in ((107, "B01-T108"), (108, "B01-T109")):
            newest = registry["claims"][index]
            self.assertEqual(newest["id"], claim_id)
            self.assertEqual(newest["witnesses"][0]["path"],
                             "见证/运输/branch01-gaussian-infinite-root-boundary.json")
            self.assertEqual(newest["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        previous = registry["claims"][106]
        self.assertEqual(previous["id"], "B01-T107")
        self.assertEqual(previous["witnesses"][0]["sha256"], ROUND33_WITNESS_SHA256)
        old = json.loads((ROOT / "见证/运输/branch01-gaussian-minimal-onset.json")
                         .read_text(encoding="utf-8"))
        self.assertFalse(old["result"]["scope"]["infinite_root_case_included"])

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
        for constructor in (branch.positive_rank, branch.quadratic_rank,
                            branch.quadratic_excess, branch.positive_coefficient,
                            branch.quadratic_coefficient):
            source = inspect.getsource(constructor)
            self.assertNotIn("direct_infinite_root_boundary_audit_rank", source)
            self.assertNotIn("WITNESS", source)
            self.assertNotIn("solver", source.lower())
        self.assertEqual(sha256(ROOT / "src/typeb/transport/branch01_gaussian_minimal_onset.py"),
                         ROUND33_MODULE_SHA256)
        self.assertEqual(sha256(ROOT / "测试/只读分支01第033轮高斯最小起点验证.py"),
                         ROUND33_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "见证/运输/branch01-gaussian-minimal-onset.json"),
                         ROUND33_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), ROOT_README_SHA256)
        self.assertFalse((ROOT / ".git").exists())
        record = (ROOT / "思维过程/分支01/第034轮-2026-12-13.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("不自动开始第035轮", record)


if __name__ == "__main__":
    unittest.main()
