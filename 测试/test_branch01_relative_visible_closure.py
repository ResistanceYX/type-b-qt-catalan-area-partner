from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from typeb.transport import branch01_relative_visible_closure as subject

INDEPENDENT = ROOT / "测试/只读分支01第062轮相对可见闭包验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的相对误差可见闭包.md"
RECORD = ROOT / "思维过程/分支01/第062轮-2026-12-14.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"


def load_independent():
    spec = importlib.util.spec_from_file_location("round062_readonly", INDEPENDENT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class RelativeVisibleClosureTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = subject.audit_payload()
        cls.result = cls.payload["result"]

    def test_general_theorem_and_scope(self):
        law = self.result["general_relative_closure_law"]
        self.assertTrue(law["eventual_finite_base_cost"])
        self.assertTrue(law["direction_convergence"])
        self.assertTrue(law["base_cost_divided_by_time_vanishes"])
        self.assertTrue(law["visible_set_nonempty"])
        self.assertTrue(law["visible_set_compact"])
        self.assertTrue(law["absolute_union_closure_subset_relative_visible_set"])
        self.assertTrue(law["common_limit_iff_visible_set_singleton"])
        self.assertTrue(law["general_net_realization"])
        self.assertFalse(law["ordinary_sequence_realization_for_every_general_point"])
        self.assertFalse(law["relative_gap_divided_by_ray_value_classified_when_eta_zero"])
        self.assertFalse(law["arbitrary_infinite_input_decision_procedure"])
        self.assertFalse(law["solver_used"])
        self.assertFalse(law["reads_target_coefficients"])

    def test_main_construction_boundaries(self):
        source = Path(subject.__file__).read_text(encoding="utf-8")
        tree = ast.parse(source)
        imports = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imports.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                imports.add(node.module or "")
        self.assertNotIn("numpy", imports)
        self.assertNotIn("scipy", imports)
        self.assertNotIn("requests", imports)
        self.assertNotIn("--force", source)
        self.assertIn('path.open("xb")', source)
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        called = {node.func.attr if isinstance(node.func, ast.Attribute) else
                  getattr(node.func, "id", "")
                  for node in ast.walk(build) if isinstance(node, ast.Call)}
        self.assertNotIn("read_text", called)
        self.assertNotIn("read_bytes", called)
        self.assertNotIn("open", called)

    def test_finite_exhaustive_counts(self):
        finite = self.result["finite_relative_audit"]
        expected = {
            "hypergraph_count": 138,
            "system_count": 93978,
            "transversal_cost_row_count": 270405,
            "transversal_total": 270405,
            "late_value_check_count": 187956,
            "relative_gap_identity_check_count": 540810,
            "relative_constant_sequence_limit_check_count": 270405,
            "absolute_union_membership_check_count": 270405,
            "eta_direction_transversal_total": 136902,
            "relative_visible_transversal_total": 136902,
            "positive_relative_limit_total": 133503,
            "nonsecondary_relative_visible_total": 30179,
            "violation_count": 0,
        }
        for name, value in expected.items():
            self.assertEqual(finite[name], value, name)
        self.assertEqual(finite["eta_direction_transversal_total"]
                         + finite["positive_relative_limit_total"],
                         finite["transversal_total"])

    def test_three_element_edge_model(self):
        infinite = self.result["infinite_relative_audit"]
        rows = infinite["triple_certificates"]
        self.assertEqual(infinite["triple_gap_certificate_count"], 13)
        self.assertEqual(infinite["triple_prefix_tail_check_count"], 65)
        for row in rows:
            k = row["index"]
            self.assertEqual(Fraction(row["base_cost"]), k + Fraction(1, 1 << k))
            self.assertEqual(Fraction(row["direction_cost"]), Fraction(1, 1 << k))
            self.assertLessEqual(Fraction(row["relative_gap"]),
                                 Fraction(row["elementary_bound"]))
        self.assertTrue(infinite["triple_model"]["absolute_union_closure_is_strict_subset"])
        self.assertTrue(infinite["triple_model"]["infinite_base_limit_in_relative_visible_set"])
        self.assertFalse(infinite["triple_model"]["infinite_base_limit_in_absolute_union_closure"])

    def test_isolated_star_model(self):
        infinite = self.result["infinite_relative_audit"]
        self.assertEqual(infinite["star_branch_certificate_count"], 13)
        star = infinite["isolated_star_model"]
        self.assertEqual(star["eta"], "1")
        self.assertEqual(star["isolated_point_direction_cost"], "0")
        self.assertTrue(star["direction_upper_bound_holds"])
        self.assertFalse(star["isolated_point_in_relative_visible_set"])
        self.assertFalse(star["direction_upper_bound_is_sufficient"])
        for row in infinite["star_certificates"]:
            self.assertEqual(row["gap"], str(row["index"]))
            self.assertEqual(row["finite_branch_direction_cost"], "1")

    def test_independent_standard_library(self):
        independent = load_independent()
        source = INDEPENDENT.read_text(encoding="utf-8")
        tree = ast.parse(source)
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                imported.add(node.module or "")
        self.assertFalse(any(name.startswith("typeb") for name in imported))
        payload = independent.audit_payload()
        self.assertEqual(payload, self.payload)
        self.assertEqual(independent.canonical_bytes(payload),
                         subject.canonical_bytes(self.payload))

    def test_cli_audits_and_optional_replays(self):
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_relative_visible_closure",
             "--audit-json"],
            [sys.executable, str(INDEPENDENT), "--audit-json"],
        ]
        if subject.WITNESS.exists():
            commands.extend([
                [sys.executable, "-m", "typeb.transport.branch01_relative_visible_closure",
                 "--verify"],
                [sys.executable, str(INDEPENDENT), "--verify"],
            ])
        outputs = []
        for command in commands:
            env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1",
                       PYTHONPATH=str(ROOT / "src"))
            outputs.append(subprocess.run(command, cwd=ROOT, env=env, check=True,
                                          capture_output=True, timeout=240).stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(json.loads(outputs[0]), self.payload)
        if len(outputs) == 4:
            self.assertEqual(outputs[2], outputs[3])
            self.assertEqual(json.loads(outputs[2])["status"], "verified")

    def test_unique_witness_and_registry(self):
        if not subject.WITNESS.exists():
            self.skipTest("round-62 unique witness has not been created")
        raw = subject.WITNESS.read_bytes()
        saved = json.loads(raw)
        self.assertEqual(saved, self.payload)
        self.assertEqual(saved["round"], 62)
        self.assertEqual(saved["claim_ids"], ["B01-T165", "B01-T166"])
        self.assertIsNone(saved["previous_round_commit"])
        self.assertEqual(saved["previous_round_witness_sha256"],
                         subject.PREVIOUS_ROUND_WITNESS_SHA256)
        self.assertEqual(saved["result_canonical_sha256"],
                         subject.canonical_sha256(saved["result"]))
        self.assertEqual(saved["result_canonical_bytes"],
                         len(subject.canonical_bytes(saved["result"])))
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 120)
        self.assertEqual(registry["snapshot"]["claim_count"], 281)
        self.assertEqual(len(registry["claims"]), 281)
        own_claims = [row for row in registry["claims"]
                      if row["id"] in {"B01-T165", "B01-T166"}]
        self.assertEqual([row["id"] for row in own_claims],
                         ["B01-T165", "B01-T166"])
        for row in own_claims:
            self.assertEqual(len(row["witnesses"]), 1)
            witness = row["witnesses"][0]
            self.assertEqual(witness["path"],
                             "见证/运输/branch01-relative-visible-closure.json")
            self.assertEqual(witness["sha256"], digest(subject.WITNESS))
            self.assertFalse(row["reads_target_coefficients"])
            self.assertFalse(row["solver_used"])

    def test_documentation_freeze_and_git_boundary(self):
        self.assertTrue(THEOREM.exists() and RECORD.exists())
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T165", "B01-T166", "136,902", "133,503",
                      "方向条件", "普通序列实现"):
            self.assertIn(token, text)
        frozen = {
            "src/typeb/transport/branch01_secondary_visible_cluster.py":
                "f368b445650a4014bc50b27daa6587841c673d16a786e572549371f399e493bf",
            "见证/运输/branch01-secondary-visible-cluster.json":
                "36c56fa3f48b66a0253fafab9f79cb2549b474e90a3032802758022d910b45ec",
            "src/typeb/transport/branch01_approximate_visible_hierarchy.py":
                "8e1e7bdf70d4bd5fd8a6549530697385b787268e9888103db3465dcbdcef24a0",
            "见证/运输/branch01-approximate-visible-hierarchy.json":
                "50a3751fcf488e892cea2ced043f20c6fa35fe7b90318539dca9bd90b1ead8fb",
            "README.md":
                "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6",
        }
        for path, expected in frozen.items():
            self.assertEqual(digest(ROOT / path), expected, path)
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(self.payload["git_boundary"],
                         "NO_GIT_METADATA: local commit not performed")


if __name__ == "__main__":
    unittest.main()
