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
from typeb.transport import branch01_gaussian_uniform_prefix as branch

MODULE = ROOT / "src/typeb/transport/branch01_gaussian_uniform_prefix.py"
INDEPENDENT = ROOT / "测试/只读分支01第032轮高斯统一前缀验证.py"
WITNESS = ROOT / "见证/运输/branch01-gaussian-uniform-prefix.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_MODULE_SHA256 = "e585b005703f8b93ea0b98d39df672efc0230b6a6385794ffbcb7ee7b817d729"
EXPECTED_INDEPENDENT_SHA256 = "b96d72ed76308d4346f8d992b154c5c428a99079957b389ff71784b04ef23afd"
EXPECTED_WITNESS_SHA256 = "48e2a295d569a21a4521f0c97a7027af47fa4b2270b129fdd23c44eb33e59ca5"
EXPECTED_AUDIT_SHA256 = "c683b01cb7ef65929cd6f86e9e837e8077baba7a6b6369aaa7613003a69d858b"
ROUND31_WITNESS_SHA256 = "fb18b21d502bf4957ad88d25aba07ae015970962e3a79aca39d33a4d05dfa093"
ROUND31_MODULE_SHA256 = "f475b9017b4f849082eca49b799a8d8fb56bd51f177103ebed7f9cda0cde98d8"
ROUND31_INDEPENDENT_SHA256 = "d85bc241fe37c737dfc5831b1e73f014fba263c746e963a25a53ee86924553ca"
ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round032Test(unittest.TestCase):
    def test_01_unique_witness_scope_counts_and_certificates(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        witness = branch.run_verification()
        self.assertEqual(witness["theorem_ids"], ["B01-T106"])
        self.assertIsNone(witness["previous_round_commit"])
        self.assertEqual(witness["previous_round_witness_sha256"],
                         ROUND31_WITNESS_SHA256)
        self.assertTrue(witness["scope"]["all_positive_integer_m"])
        self.assertFalse(witness["scope"]["optimal_root_envelope_required"])
        audit = witness["model_audit"]
        self.assertEqual(audit["uniform_prefix_rank_checks"], 64)
        self.assertEqual(audit["prefix_fixed_type_rank_checks"], 129)
        self.assertEqual(audit["strict_high_type_dominance_checks"], 157)
        self.assertEqual(audit["removed_high_type_checks"], 157)
        self.assertEqual(audit["finite_envelope_audit_checks"], 87)
        self.assertEqual(audit["empty_prefix_checks"], 3)
        self.assertEqual(audit["violations"], 0)
        certificates = audit["uniform_prefix_certificates"]
        expected = {
            "unit_infinite:old": (2, [1, 2]),
            "noncritical_geometric:old": (1, [1]),
            "root_change_infinite:old:excluded-1-2-4": (3, [3]),
            "subcritical_even:old": (4, [2, 4]),
            "early_counterexample:old": (2, [1, 2]),
        }
        for name, (cutoff, prefix) in expected.items():
            self.assertEqual(certificates[name]["cutoff"], cutoff)
            self.assertEqual(certificates[name]["prefix_types"], prefix)
            self.assertTrue(certificates[name]["m_independent"])
        self.assertEqual(list((ROOT / "见证/运输").glob(
            "*gaussian-uniform-prefix*.json")), [WITNESS])

    def test_02_arbitrary_envelopes_sparse_types_and_nonoptimal_beta(self) -> None:
        predicates = (lambda d: True, lambda d: d % 2 == 0,
                      lambda d: d >= 3, lambda d: d % 3 == 1)
        for q in (2, 3):
            for beta in (Fraction(1, 2), Fraction(1), Fraction(3, 2)):
                for predicate in predicates:
                    coefficient = lambda d, beta=beta: beta ** d / (d + 1)
                    certificate = branch.uniform_prefix_certificate(
                        q, beta, coefficient, predicate)
                    self.assertLessEqual(certificate["earliest_type"],
                                         certificate["cutoff"])
                    for m in range(1, 10):
                        constructed = branch.uniform_prefix_rank_from_certificate(
                            certificate, m, coefficient, predicate)
                        growing = branch.active.active_window_rank(
                            q, m, coefficient, predicate)
                        direct = branch.direct_uniform_prefix_audit_rank(
                            q, m, coefficient, predicate)
                        self.assertEqual(constructed, growing)
                        self.assertEqual(constructed, direct)
                        if m < certificate["earliest_type"]:
                            self.assertEqual(constructed, m)
        coefficient = lambda d: Fraction(1, 2) ** d / (d + 1)
        member = lambda d: True
        tight = branch.uniform_prefix_certificate(2, Fraction(1, 2), coefficient, member)
        loose = branch.uniform_prefix_certificate(2, Fraction(4), coefficient, member)
        self.assertGreater(loose["cutoff"], tight["cutoff"])
        for m in range(1, 8):
            self.assertEqual(
                branch.uniform_prefix_rank_from_certificate(tight, m, coefficient, member),
                branch.uniform_prefix_rank_from_certificate(loose, m, coefficient, member))

    def test_03_counterexample_empty_prefix_and_strict_tail_dominance(self) -> None:
        q, coefficient, member = branch.family_interface("early_counterexample", "old", ())
        certificate = branch.uniform_prefix_certificate(q, Fraction(3), coefficient, member)
        self.assertEqual((certificate["root_ceiling"], certificate["cutoff"],
                          certificate["prefix_types"]), (2, 2, [1, 2]))
        self.assertEqual(branch.uniform_prefix_rank_from_certificate(
            certificate, 1, coefficient, member), 2)
        for m, expected in ((2, 5), (3, 7), (6, 13), (12, 25)):
            self.assertEqual(branch.uniform_prefix_rank_from_certificate(
                certificate, m, coefficient, member), expected)
        for model, excluded in (("subcritical_even", ()),
                                ("root_change_infinite", (1, 2, 4))):
            beta = Fraction(1, 2) if model == "subcritical_even" else Fraction(2)
            q, coefficient, member = branch.family_interface(model, "old", excluded)
            certificate = branch.uniform_prefix_certificate(q, beta, coefficient, member)
            for m in range(1, certificate["earliest_type"]):
                self.assertEqual(branch.uniform_prefix_rank_from_certificate(
                    certificate, m, coefficient, member), m)
        witness = branch.run_verification()
        for row in witness["model_audit"]["uniform_prefix_replays"]:
            for d, gap in row["strict_dominance_gaps"].items():
                self.assertGreater(int(d), witness["model_audit"][
                    "uniform_prefix_certificates"][row["model"]]["cutoff"])
                self.assertGreater(gap, 0)

    def test_04_four_audit_replays_and_dual_optimized_verification(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                           PYTHONPATH=str(ROOT / "src"))
        commands = (
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_uniform_prefix", "--json"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_uniform_prefix", "--json"],
            [sys.executable, str(INDEPENDENT), "--json"],
            [sys.executable, "-O", str(INDEPENDENT), "--json"],
        )
        outputs = []
        for command in commands:
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stderr, b"")
            outputs.append(completed.stdout)
        self.assertTrue(all(output == outputs[0] for output in outputs))
        self.assertEqual(hashlib.sha256(outputs[0]).hexdigest(), EXPECTED_AUDIT_SHA256)
        self.assertEqual(json.loads(outputs[0]), branch.build_model_audit())
        for command in (
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_uniform_prefix", "--verify"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_uniform_prefix", "--verify"],
            [sys.executable, str(INDEPENDENT), "--verify"],
            [sys.executable, "-O", str(INDEPENDENT), "--verify"],
        ):
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stderr, b"")
            self.assertIn(b"0 violations", completed.stdout)

    def test_05_no_overwrite_current_registry_and_claim_ownership(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            branch.make_witness(path)
            first = path.read_bytes()
            self.assertEqual(first, WITNESS.read_bytes())
            with self.assertRaises(branch.VerificationError):
                branch.make_witness(path)
            self.assertEqual(path.read_bytes(), first)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 120)
        self.assertEqual(registry["snapshot"]["claim_count"], 281)
        self.assertEqual(len(registry["claims"]), 281)
        self.assertTrue(registry["snapshot"][
            "gaussian_finite_root_family_uniform_finite_prefix_classified"])
        self.assertTrue(registry["snapshot"]["gaussian_minimal_family_onset_classified"])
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
        own_claim = registry["claims"][105]
        self.assertEqual(own_claim["id"], "B01-T106")
        self.assertEqual(own_claim["witnesses"][0]["path"],
                         "见证/运输/branch01-gaussian-uniform-prefix.json")
        self.assertEqual(own_claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        old = json.loads((ROOT / "见证/运输/branch01-gaussian-active-window.json")
                         .read_text(encoding="utf-8"))
        self.assertFalse(old["model_audit"]["representation_status"][
            "uniform_finite_representation_classified"])

    def test_06_frozen_identities_ast_and_safety_boundaries(self) -> None:
        for path in (MODULE, INDEPENDENT, Path(__file__)):
            source = path.read_text(encoding="utf-8")
            ast.parse(source, filename=str(path))
            self.assertFalse(any(byte < 32 and byte not in (9, 10, 13)
                                 for byte in path.read_bytes()))
        independent_source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", independent_source)
        self.assertNotIn("import typeb", independent_source)
        self.assertIn("q_binomial(q, n - 1, k - 1)", independent_source)
        construction = inspect.getsource(branch.uniform_prefix_rank)
        self.assertNotIn("direct_uniform_prefix_audit_rank", construction)
        self.assertNotIn("WITNESS", construction)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/branch01_gaussian_active_window.py"),
                         ROUND31_MODULE_SHA256)
        self.assertEqual(sha256(ROOT / "测试/只读分支01第031轮高斯活跃窗口验证.py"),
                         ROUND31_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "见证/运输/branch01-gaussian-active-window.json"),
                         ROUND31_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), ROOT_README_SHA256)
        self.assertFalse((ROOT / ".git").exists())
        record = (ROOT / "思维过程/分支01/第032轮-2026-12-13.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("不自动开始第033轮", record)


if __name__ == "__main__":
    unittest.main()
