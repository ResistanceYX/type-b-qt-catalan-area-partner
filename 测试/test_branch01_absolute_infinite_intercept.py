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
from typeb.transport import branch01_absolute_infinite_intercept as subject

INDEPENDENT = ROOT / "测试/只读分支01第067轮无限截距绝对误差验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的无限截距绝对误差层级.md"
RECORD = ROOT / "思维过程/分支01/第067轮-2026-12-14.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
OWN_CLAIM_IDS = {"B01-T174", "B01-T175"}


def load_independent():
    spec = importlib.util.spec_from_file_location("round067_readonly", INDEPENDENT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class AbsoluteInfiniteInterceptTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = subject.audit_payload()
        cls.result = cls.payload["result"]

    def test_general_theorem_and_scope(self):
        law = self.result["absolute_infinite_intercept_law"]
        self.assertTrue(law["nonempty_compact"])
        self.assertTrue(law["monotone_in_L"])
        self.assertTrue(law["countable_local_base_sequence_realization"])
        self.assertTrue(law["metrizable_space_sequence_realization"])
        self.assertEqual(law["ordinary_sequence_gap_bound"],
                         "d_n<=L+1/n and t_n>=n")
        self.assertIn("w/t->0", law["cost_laws"])
        self.assertIn("w->infinity", law["cost_laws"])
        self.assertIn("w/H+t(v-eta)/H->1", law["cost_laws"])
        self.assertIn("w(R)=infinity", law["cluster_cost_boundary"])
        self.assertFalse(law["finite_intercept_formula_extended"])
        self.assertFalse(law["zero_value_denominator_convention_changed"])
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
        self.assertFalse(imports & {"numpy", "scipy", "requests", "z3"})
        self.assertNotIn("--force", source)
        self.assertIn('path.open("xb")', source)
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        called = {node.func.attr if isinstance(node.func, ast.Attribute) else
                  getattr(node.func, "id", "")
                  for node in ast.walk(build) if isinstance(node, ast.Call)}
        self.assertFalse(called & {"read_text", "read_bytes", "open"})
        self.assertEqual(self.payload["previous_round_commit"], None)
        self.assertIn("Round 66 has no formal objects", self.payload["round_gap_boundary"])

    def test_finite_exhaustive_counts(self):
        finite = self.result["finite_marker_tail_audit"]
        expected = {
            "size_count": 9,
            "transversal_total": 29523,
            "gap_identity_check_count": 88569,
            "exact_optimal_transversal_total": 27,
            "zero_direction_transversal_total": 27,
            "violation_count": 0,
        }
        for name, value in expected.items():
            self.assertEqual(finite[name], value, name)
        self.assertEqual(finite["sample_times"], [2, 4, 16])
        self.assertEqual(finite["sample_marker_base_difference"], "3/2")
        for row in finite["per_size"]:
            size = row["size"]
            self.assertEqual(row["transversal_count"], 3 ** (size + 1))
            self.assertEqual(row["zero_direction_transversal_count"], 3)
            self.assertEqual(row["gap_identity_check_count"],
                             3 * 3 ** (size + 1))
            self.assertEqual(row["exact_optimal_transversal_total"], 3)

    def test_exact_cutoff_and_gap_decomposition(self):
        self.assertEqual(subject.finite_tail_ray(0, 2), 0)
        self.assertEqual(subject.finite_tail_ray(3, 2), Fraction(17, 8))
        self.assertEqual(subject.finite_tail_ray(2, 16), 2)
        for k in (1, 2, 4, 8, 16):
            row = subject.cutoff_sequence_certificate(k)
            time = 2 ** k
            tail = Fraction(1, time)
            ray = Fraction(k + 1) + tail
            self.assertEqual(Fraction(row["time"]), time)
            self.assertEqual(Fraction(row["tail_base"]), k + tail)
            self.assertEqual(Fraction(row["tail_direction"]), tail)
            self.assertEqual(Fraction(row["ray_value"]), ray)
            self.assertEqual(Fraction(row["gap_b"]), 0)
            self.assertEqual(Fraction(row["gap_a"]), Fraction(3, 2))
            self.assertEqual(Fraction(row["gap_ab"]), Fraction(3, 2))
            self.assertEqual(Fraction(row["gap_a_over_time"]), Fraction(3, 2) / time)
            self.assertEqual(Fraction(row["gap_a_over_value"]), Fraction(3, 2) / ray)

    def test_strict_absolute_level_and_other_visibilities(self):
        model = self.result["infinite_marker_tail_model"]
        self.assertEqual(model["eta"], "0")
        self.assertEqual(model["gamma"], "infinity")
        self.assertEqual(model["exact_optimal_visible_set"], "{R_b}")
        self.assertEqual(model["time_relative_visible_set"], "{R_b,R_a,R_ab}")
        self.assertEqual(model["value_relative_visible_set"], "{R_b,R_a,R_ab}")
        self.assertEqual(model["absolute_visible_set_below_A"], "{R_b} for 0<=L<A")
        self.assertEqual(model["absolute_visible_set_at_or_above_A"],
                         "{R_b,R_a,R_ab} for L>=A")
        self.assertTrue(model["strict_absolute_level_jump_at_A"])
        self.assertFalse(model["old_finite_intercept_formula_valid"])
        self.assertEqual(model["cutoff_sequence_certificate_count"], 16)
        self.assertEqual(model["cutoff_gap_check_count"], 48)
        self.assertEqual(model["level_classification_check_count"], 16)
        for row in model["level_classification_checks"]:
            below = Fraction(row["L"]) < Fraction(row["A"])
            self.assertEqual(row["absolute_visible_point_count"], 1 if below else 3)
            self.assertEqual(row["contains_a_and_ab_limits"], not below)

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
        self.assertNotIn("--write-witness", source)
        payload = independent.payload()
        self.assertEqual(payload, self.payload)
        self.assertEqual(independent.packed(payload), subject.canonical_bytes(self.payload))

    def test_cli_audits_and_optional_replays(self):
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_absolute_infinite_intercept",
             "--audit-json"],
            [sys.executable, str(INDEPENDENT), "--audit-json"],
        ]
        if subject.WITNESS.exists():
            commands.extend([
                [sys.executable, "-m", "typeb.transport.branch01_absolute_infinite_intercept",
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
            self.skipTest("round-67 unique witness has not been created")
        raw = subject.WITNESS.read_bytes()
        saved = json.loads(raw)
        self.assertEqual(raw, subject.canonical_bytes(saved))
        self.assertEqual(saved, self.payload)
        self.assertEqual(saved["round"], 67)
        self.assertEqual(saved["claim_ids"], ["B01-T174", "B01-T175"])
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
        own_claims = [row for row in registry["claims"] if row["id"] in OWN_CLAIM_IDS]
        self.assertEqual([row["id"] for row in own_claims], ["B01-T174", "B01-T175"])
        for row in own_claims:
            self.assertEqual(len(row["witnesses"]), 1)
            witness = row["witnesses"][0]
            self.assertEqual(witness["path"],
                             "见证/运输/branch01-absolute-infinite-intercept.json")
            self.assertEqual(witness["sha256"], digest(subject.WITNESS))
            self.assertFalse(row["reads_target_coefficients"])
            self.assertFalse(row["solver_used"])

    def test_documentation_and_round_gap(self):
        self.assertTrue(THEOREM.exists() and RECORD.exists())
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T174", "B01-T175", "29523", "88569",
                      "严格跳变", "动态闭包", "可数邻域基", "第066轮没有正式对象"):
            self.assertIn(token, text)
        record = RECORD.read_text(encoding="utf-8")
        self.assertIn("直接前序锁定第065轮", record)
        self.assertIn("不补写、不虚构第066轮", record)
        self.assertIn("不读取保存目标", self.payload["finite_audit_boundary"] + text)

    def test_frozen_objects_and_git_boundary(self):
        frozen = {
            "src/typeb/transport/branch01_sequential_visibility.py":
                "f0847b0a403051fd286069ab0dcc7f56b7893e0b1743bfe91e5de0818a17a60f",
            "测试/只读分支01第065轮序列可见性验证.py":
                "bb1b6ad115dd1a2fae86cbc841c8bbb7957f7058d75ea5840fc930117daae9a8",
            "文档/分支01/定理/横超射线值的序列可见性.md":
                "d9fb3739443a742a04f038ca964797bc30d32e86f00860c128acae10a5c55ae8",
            "思维过程/分支01/第065轮-2026-12-14.md":
                "727ff7b5e19631375b61d13765d4e3f4fb065b63ea41dd1f561abbbe072bbd17",
            "见证/运输/branch01-sequential-visibility.json":
                "64fa1083daba3fff1113795ba5a71221c56d1ad41fab6dd9bb593c43c2e516ef",
            "README.md":
                "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6",
        }
        for path, expected in frozen.items():
            self.assertEqual(digest(ROOT / path), expected, path)
        self.assertEqual(digest(subject.PREVIOUS_WITNESS),
                         subject.PREVIOUS_ROUND_WITNESS_SHA256)
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(self.payload["git_boundary"],
                         "NO_GIT_METADATA: local commit not performed")
        temporary = ROOT / "分支01/主张登记.yaml.wtmp-24FDZZ3F2BAID7JTPF677YP5YL"
        self.assertEqual(digest(temporary),
                         "3c067dc1ef291793e31b63fd970a5cfd9de601c48ebc9ac2f86a1c56f04d9868")


if __name__ == "__main__":
    unittest.main()
