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
from typeb.transport import branch01_gaussian_minimal_onset as branch

MODULE = ROOT / "src/typeb/transport/branch01_gaussian_minimal_onset.py"
INDEPENDENT = ROOT / "测试/只读分支01第033轮高斯最小起点验证.py"
WITNESS = ROOT / "见证/运输/branch01-gaussian-minimal-onset.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_MODULE_SHA256 = "4b3bb5535b6e7ebd036a8d54993ffadf1b903cca840e77d8bd0a32fe182e18a4"
EXPECTED_INDEPENDENT_SHA256 = "68c008fc6b72f0ba420283dbd38a8f4fd1b1f16fe47a0bbdf452b447b7dc0e51"
EXPECTED_WITNESS_SHA256 = "85c8d7a88c4fc57284024abe7a6c1679c795bd640598f2b3d5d0796f7f1846cc"
EXPECTED_AUDIT_SHA256 = "65ecd756003b1d11c9e51a1b8caf7969b31581145933a4dfd10a03e7c57653c8"
ROUND32_WITNESS_SHA256 = "48e2a295d569a21a4521f0c97a7027af47fa4b2270b129fdd23c44eb33e59ca5"
ROUND32_MODULE_SHA256 = "e585b005703f8b93ea0b98d39df672efc0230b6a6385794ffbcb7ee7b817d729"
ROUND32_INDEPENDENT_SHA256 = "b96d72ed76308d4346f8d992b154c5c428a99079957b389ff71784b04ef23afd"
ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round033Test(unittest.TestCase):
    def test_01_unique_witness_scope_counts_and_certificates(self) -> None:
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        verification = branch.verify_witness()
        self.assertEqual(verification["claim_id"], "B01-T107")
        witness = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertIsNone(witness["previous_round_commit"])
        self.assertEqual(witness["previous_round_witness_sha256"],
                         ROUND32_WITNESS_SHA256)
        audit = witness["result"]
        self.assertEqual(audit["family_rank_checks"], 59)
        self.assertEqual(audit["admissible_initial_defect_checks"], 14)
        self.assertEqual(audit["positive_initial_defects"], 2)
        self.assertEqual(audit["negative_initial_defects"], 2)
        self.assertEqual(audit["zero_initial_defects"], 10)
        self.assertEqual(audit["inadmissible_line_checks"], 5)
        self.assertEqual(audit["postonset_line_checks"], 50)
        self.assertEqual(audit["minimal_onset_minimality_checks"], 9)
        self.assertEqual(audit["sufficient_bounds_strictly_improved"], 6)
        self.assertEqual(audit["violations"], 0)
        self.assertTrue(audit["scope"]["finite_geometric_envelope_required"])
        self.assertTrue(audit["scope"]["minimal_permanent_onset_classified"])
        self.assertFalse(audit["scope"]["minimal_prefix_claimed"])
        self.assertFalse(audit["scope"]["infinite_root_case_included"])
        certificates = audit["minimal_onset_certificates"]
        expected = {
            "unit_infinite:old": (1, 2, 1),
            "noncritical_geometric:old": (1, 1, 1),
            "root_change_infinite:new": (1, 4, 2),
            "subcritical_even:old": (3, 5, 3),
            "early_counterexample:old": (1, 2, 2),
            "single_negative_transient:old": (2, 4, 4),
        }
        for name, (lower, sufficient, minimal) in expected.items():
            certificate = certificates[name]
            self.assertEqual(certificate["admissible_onset_lower_bound"], lower)
            self.assertEqual(certificate["finite_sufficient_onset"], sufficient)
            self.assertEqual(certificate["minimal_onset"], minimal)
        self.assertEqual(list((ROOT / "见证/运输").glob(
            "*gaussian-minimal-onset*.json")), [WITNESS])

    def test_02_arbitrary_envelopes_sparse_types_and_minimal_ranks(self) -> None:
        predicates = (lambda d: True, lambda d: d % 2 == 0,
                      lambda d: d >= 3, lambda d: d % 3 == 1)
        for q in (2, 3):
            for beta in (Fraction(1, 2), Fraction(1), Fraction(3, 2)):
                for predicate in predicates:
                    coefficient = lambda d, beta=beta: beta ** d / (d + 1)
                    certificate = branch.minimal_onset_certificate(
                        q, beta, coefficient, predicate)
                    minimal = certificate["minimal_onset"]
                    for m in range(1, 10):
                        constructed = branch.minimal_onset_rank(
                            certificate, m, coefficient, predicate)
                        direct = branch.direct_minimal_onset_audit_rank(
                            q, m, coefficient, predicate)
                        self.assertEqual(constructed, direct)
                        if m >= minimal:
                            self.assertEqual(
                                direct, 2 * m + certificate["global_offset"])
        coefficient = lambda d: Fraction(1)
        member = lambda d: True
        tight = branch.minimal_onset_certificate(2, Fraction(1), coefficient, member)
        loose = branch.minimal_onset_certificate(2, Fraction(4), coefficient, member)
        self.assertEqual(tight["minimal_onset"], loose["minimal_onset"])
        self.assertLess(tight["finite_sufficient_onset"],
                        loose["finite_sufficient_onset"])
        for m in range(1, 8):
            self.assertEqual(branch.minimal_onset_rank(tight, m, coefficient, member),
                             branch.minimal_onset_rank(loose, m, coefficient, member))

    def test_03_last_defect_positive_negative_and_minimality(self) -> None:
        q, coefficient, member = branch.family_interface(
            "single_negative_transient", "old", ())
        certificate = branch.minimal_onset_certificate(
            q, Fraction(1, 2), coefficient, member)
        self.assertEqual(certificate["initial_defective_points"], [2, 3])
        self.assertEqual(certificate["last_defective_point"], 3)
        self.assertEqual(certificate["minimal_onset"], 4)
        self.assertEqual([branch.minimal_onset_rank(certificate, m, coefficient, member)
                          for m in (2, 3, 4, 5)], [3, 5, 6, 8])
        self.assertEqual([row["defect"] for row in certificate["initial_defects"]],
                         [1, 1])
        self.assertNotEqual(branch.direct_minimal_onset_audit_rank(
            q, 3, coefficient, member), 2 * 3 + certificate["global_offset"])
        for model, beta in (("early_counterexample", Fraction(3)),
                            ("root_change_infinite", Fraction(3))):
            variant = "old" if model == "early_counterexample" else "new"
            q, coefficient, member = branch.family_interface(model, variant, ())
            certificate = branch.minimal_onset_certificate(q, beta, coefficient, member)
            self.assertEqual(certificate["minimal_onset"], 2)
            self.assertLess(certificate["initial_defects"][0]["defect"], 0)
            self.assertNotEqual(branch.direct_minimal_onset_audit_rank(
                q, 1, coefficient, member), 2 + certificate["global_offset"])
        q, coefficient, member = branch.family_interface("unit_infinite", "old", ())
        certificate = branch.minimal_onset_certificate(q, Fraction(1), coefficient, member)
        self.assertEqual(certificate["initial_defective_points"], [])
        self.assertEqual(certificate["minimal_onset"], 1)

    def test_04_four_audit_replays_and_dual_optimized_verification(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                           PYTHONPATH=str(ROOT / "src"))
        commands = (
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_minimal_onset", "--audit-json"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_minimal_onset", "--audit-json"],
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
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_minimal_onset", "--verify"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_minimal_onset", "--verify"],
            [sys.executable, str(INDEPENDENT), "--verify"],
            [sys.executable, "-O", str(INDEPENDENT), "--verify"],
        ):
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stderr, b"")
            self.assertIn(b"B01-T107", completed.stdout)
            self.assertIn(b"verified", completed.stdout)

    def test_05_no_overwrite_current_registry_and_claim_ownership(self) -> None:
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
        newest = registry["claims"][106]
        self.assertEqual(newest["id"], "B01-T107")
        self.assertEqual(newest["witnesses"][0]["path"],
                         "见证/运输/branch01-gaussian-minimal-onset.json")
        self.assertEqual(newest["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        previous = registry["claims"][105]
        self.assertEqual(previous["id"], "B01-T106")
        self.assertEqual(previous["witnesses"][0]["sha256"], ROUND32_WITNESS_SHA256)
        old = json.loads((ROOT / "见证/运输/branch01-gaussian-uniform-prefix.json")
                         .read_text(encoding="utf-8"))
        self.assertFalse(old["theorem_status"]["gaussian_minimal_family_onset_classified"])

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
        construction = inspect.getsource(branch.minimal_onset_certificate)
        self.assertNotIn("direct_minimal_onset_audit_rank", construction)
        self.assertNotIn("WITNESS", construction)
        self.assertNotIn("solver", construction.lower())
        self.assertEqual(sha256(ROOT / "src/typeb/transport/branch01_gaussian_uniform_prefix.py"),
                         ROUND32_MODULE_SHA256)
        self.assertEqual(sha256(ROOT / "测试/只读分支01第032轮高斯统一前缀验证.py"),
                         ROUND32_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "见证/运输/branch01-gaussian-uniform-prefix.json"),
                         ROUND32_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), ROOT_README_SHA256)
        self.assertFalse((ROOT / ".git").exists())
        record = (ROOT / "思维过程/分支01/第033轮-2026-12-13.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("不自动开始第034轮", record)


if __name__ == "__main__":
    unittest.main()
