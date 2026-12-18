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
from typeb.transport import branch01_gaussian_active_window as branch

MODULE = ROOT / "src/typeb/transport/branch01_gaussian_active_window.py"
INDEPENDENT = ROOT / "测试/只读分支01第031轮高斯活跃窗口验证.py"
WITNESS = ROOT / "见证/运输/branch01-gaussian-active-window.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_MODULE_SHA256 = "f475b9017b4f849082eca49b799a8d8fb56bd51f177103ebed7f9cda0cde98d8"
EXPECTED_INDEPENDENT_SHA256 = "d85bc241fe37c737dfc5831b1e73f014fba263c746e963a25a53ee86924553ca"
EXPECTED_WITNESS_SHA256 = "fb18b21d502bf4957ad88d25aba07ae015970962e3a79aca39d33a4d05dfa093"
EXPECTED_AUDIT_SHA256 = "4bf048dfff77ef73025f9716b59695ce467869692ffd9d68a07a911d1932a1e9"
ROUND30_WITNESS_SHA256 = "494150db07d5c8765df448dfe9653fd3886fe772371968f3c25fc70dea6911c2"
ROUND30_MODULE_SHA256 = "4b3ae0c02a9546f0c6d17a51a798d3bdff4b7d25b37299498a7cb227298262d0"
ROUND30_INDEPENDENT_SHA256 = "5c587a121ad51550c71f009c9e0e6f0f817bdb2aa6b99001aa1fe400f06555c2"
ROOT_README_SHA256 = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round031Test(unittest.TestCase):
    def test_01_unique_witness_identity_scope_and_audit(self) -> None:
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        witness = branch.run_verification()
        self.assertEqual(witness["theorem_ids"], ["B01-T105"])
        self.assertIsNone(witness["previous_round_commit"])
        self.assertEqual(witness["previous_round_witness_sha256"],
                         ROUND30_WITNESS_SHA256)
        self.assertFalse(witness["scope"]["finite_root_envelope_required"])
        self.assertFalse(witness["scope"]["finite_audits_replace_general_proof"])
        audit = witness["model_audit"]
        self.assertEqual(audit["arbitrary_family_rank_checks"], 60)
        self.assertEqual(audit["active_fixed_type_rank_checks"], 193)
        self.assertEqual(audit["finite_membership_queries"], 237)
        self.assertEqual(audit["empty_active_checks"], 6)
        self.assertEqual(audit["infinite_root_rank_checks"], 18)
        self.assertEqual(audit["delayed_active_checks"], 7)
        self.assertEqual(audit["infinite_coefficient_replacement_pairs"], 6)
        self.assertEqual(audit["violations"], 0)
        self.assertEqual(list((ROOT / "见证/运输").glob(
            "*gaussian-active-window*.json")), [WITNESS])

    def test_02_arbitrary_callable_active_sets_and_direct_audit(self) -> None:
        predicates = (lambda d: True, lambda d: d % 2 == 1,
                      lambda d: d >= 5, lambda d: d % 3 == 0)
        for q in (2, 3):
            for predicate in predicates:
                coefficient = lambda d, q=q: Fraction(q ** d, d + 1)
                for m in range(1, 8):
                    active = branch.active_coefficients(m, coefficient, predicate)
                    expected = {d for d in range(1, m + 1) if predicate(d)}
                    self.assertEqual(set(active), expected)
                    constructed = branch.active_window_rank(q, m, coefficient, predicate)
                    direct = branch.direct_active_family_audit_rank(q, m, active)
                    self.assertEqual(constructed, direct)
                    if not active:
                        self.assertEqual(constructed, m)
                    else:
                        fixed = [branch.point.window_rank(q, d, active[d], m)
                                 for d in active]
                        self.assertEqual(constructed, max(fixed))

    def test_03_unbounded_root_delayed_activation_and_replacement(self) -> None:
        for model in branch.CUSTOM_FAMILIES:
            q, coefficient, member, envelope = branch.family_interface(model)
            self.assertEqual((q, envelope), (2, "unbounded"))
            self.assertEqual(coefficient(7), Fraction(2 ** 49))
            self.assertGreater(coefficient(7) ** Fraction(1, 7), 1)
        q, coefficient, member, _ = branch.family_interface("high_type_unbounded_root")
        for m in range(1, 5):
            self.assertEqual(branch.active_window_rank(q, m, coefficient, member), m)
        self.assertEqual(branch.active_window_rank(q, 5, coefficient, member), 10)
        self.assertEqual(branch.active_coefficients(5, coefficient, member), {5: Fraction(2 ** 25)})
        unit_q, unit_coefficient, unit_member, _ = branch.family_interface("unit_infinite")
        _, new_coefficient, new_member, _ = branch.family_interface("unbounded_root")
        for m in range(1, 7):
            old = branch.active_window_rank(unit_q, m, unit_coefficient, unit_member)
            new = branch.active_window_rank(unit_q, m, new_coefficient, new_member)
            self.assertEqual((old, new, new - old), (2 * m - 1, 2 * m, 1))
        witness = branch.run_verification()
        rows = witness["model_audit"]["active_family_replays"]
        core = next(row for row in rows if row["model"] == "root_change_infinite"
                    and row["excluded_types"] == [1, 2, 4] and row["m"] == 3)
        self.assertEqual(core["active_types"], [3])
        self.assertEqual(core["active_window_rank"], 4)

    def test_04_four_audit_replays_and_dual_optimized_verification(self) -> None:
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                           PYTHONPATH=str(ROOT / "src"))
        commands = (
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_active_window", "--json"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_active_window", "--json"],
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
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_active_window", "--verify"],
            [sys.executable, "-O", "-m", "typeb.transport.branch01_gaussian_active_window", "--verify"],
            [sys.executable, str(INDEPENDENT), "--verify"],
            [sys.executable, "-O", str(INDEPENDENT), "--verify"],
        ):
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True)
            self.assertEqual(completed.stderr, b"")
            self.assertIn(b"0 violations", completed.stdout)

    def test_05_no_overwrite_registry_refinement_and_claim_ownership(self) -> None:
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
        for key in ("gaussian_infinite_family_pointwise_first_rank_classified",
                    "second_independent_model_pointwise_first_rank_classified",
                    "gaussian_arbitrary_family_active_window_rank_classified"):
            self.assertTrue(registry["snapshot"][key])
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
            witness_path = ROOT / claim["witnesses"][0]["path"]
            self.assertEqual(sha256(witness_path), claim["witnesses"][0]["sha256"])
        own_claim = registry["claims"][104]
        self.assertEqual(own_claim["id"], "B01-T105")
        self.assertEqual(own_claim["witnesses"][0]["path"],
                         "见证/运输/branch01-gaussian-active-window.json")
        self.assertEqual(own_claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        old = json.loads((ROOT / "见证/运输/branch01-gaussian-pointwise-window.json")
                         .read_text(encoding="utf-8"))
        self.assertFalse(old["theorem_status"][
            "gaussian_infinite_family_pointwise_first_rank_classified"])

    def test_06_frozen_identities_ast_and_safety_boundaries(self) -> None:
        for path in (MODULE, INDEPENDENT, Path(__file__)):
            source = path.read_text(encoding="utf-8")
            ast.parse(source, filename=str(path))
            raw = path.read_bytes()
            self.assertFalse(any(byte < 32 and byte not in (9, 10, 13) for byte in raw))
        independent_source = INDEPENDENT.read_text(encoding="utf-8")
        self.assertNotIn("from typeb", independent_source)
        self.assertNotIn("import typeb", independent_source)
        self.assertIn("q_binomial(q, n - 1, k - 1)", independent_source)
        construction = inspect.getsource(branch.active_window_rank)
        self.assertNotIn("direct_active_family_audit_rank", construction)
        self.assertNotIn("WITNESS", construction)
        self.assertEqual(sha256(ROOT / "src/typeb/transport/branch01_gaussian_pointwise_window.py"),
                         ROUND30_MODULE_SHA256)
        self.assertEqual(sha256(ROOT / "测试/只读分支01第030轮高斯逐点窗口验证.py"),
                         ROUND30_INDEPENDENT_SHA256)
        self.assertEqual(sha256(ROOT / "见证/运输/branch01-gaussian-pointwise-window.json"),
                         ROUND30_WITNESS_SHA256)
        self.assertEqual(sha256(ROOT / "README.md"), ROOT_README_SHA256)
        self.assertFalse((ROOT / ".git").exists())
        record = (ROOT / "思维过程/分支01/第031轮-2026-12-13.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("不自动开始第032轮", record)


if __name__ == "__main__":
    unittest.main()
