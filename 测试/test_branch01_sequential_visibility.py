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
from typeb.transport import branch01_sequential_visibility as subject

INDEPENDENT = ROOT / "测试/只读分支01第065轮序列可见性验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的序列可见性.md"
RECORD = ROOT / "思维过程/分支01/第065轮-2026-12-14.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
OWN_CLAIM_IDS = {"B01-T172", "B01-T173"}


def load_independent():
    spec = importlib.util.spec_from_file_location("round065_readonly", INDEPENDENT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class SequentialVisibilityTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = subject.audit_payload()
        cls.result = cls.payload["result"]

    def test_general_theorem_and_scope(self):
        law = self.result["sequential_visibility_law"]
        self.assertTrue(law["countable_local_base_is_pointwise"])
        self.assertTrue(law["metrizable_transversal_space_suffices"])
        self.assertTrue(law["countable_ground_set_implies_metrizable_transversal_space"])
        self.assertTrue(law["exact_optimal_visible_point_sequence_from_tail_closures"])
        self.assertTrue(law["time_relative_visible_point_sequence"])
        self.assertTrue(law["positive_slope_value_relative_visible_point_sequence"])
        self.assertTrue(law["zero_slope_infinite_intercept_visible_point_sequence"])
        self.assertTrue(
            law["zero_slope_finite_positive_intercept_constant_sequence_without_metrizability"])
        self.assertEqual(law["time_relative_sequence_gap_bound"], "d_n/t_n<=2/n")
        self.assertFalse(law["countable_local_base_can_be_deleted_in_general"])
        self.assertTrue(law["zero_value_denominator_excluded"])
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
        finite = self.result["finite_sequential_audit"]
        expected = {
            "universe_size_total": 6,
            "hypergraph_count": 138,
            "system_count": 93978,
            "transversal_total": 270405,
            "late_value_check_count": 93978,
            "time_relative_visible_transversal_total": 136902,
            "time_relative_sequence_bound_check_count": 410706,
            "positive_slope_value_relative_visible_transversal_total": 105117,
            "positive_slope_value_relative_sequence_bound_check_count": 315351,
            "zero_slope_positive_intercept_phase_classification_check_count": 21566,
            "zero_slope_positive_intercept_visible_transversal_total": 16207,
            "zero_slope_positive_intercept_nonvisible_transversal_total": 5359,
            "zero_value_denominator_system_count": 5394,
            "violation_count": 0,
        }
        for name, value in expected.items():
            self.assertEqual(finite[name], value, name)
        self.assertEqual(finite["time_relative_sequence_bound_check_count"],
                         3 * finite["time_relative_visible_transversal_total"])
        self.assertEqual(
            finite["positive_slope_value_relative_sequence_bound_check_count"],
            3 * finite["positive_slope_value_relative_visible_transversal_total"])

    def test_finite_binary_model(self):
        finite = self.result["finite_binary_model_audit"]
        self.assertEqual(finite["size_count"], 9)
        self.assertEqual(finite["binary_edge_total"], 36)
        self.assertEqual(finite["transversal_total"], 9841)
        self.assertEqual(finite["visible_transversal_total"], 9841)
        self.assertEqual(finite["exact_optimal_transversal_total"], 9)
        self.assertEqual(finite["time_relative_sequence_bound_check_count"], 29523)
        self.assertEqual(finite["value_relative_sequence_bound_check_count"], 29523)
        for row in finite["per_size"]:
            size = row["size"]
            self.assertEqual(row["transversal_count"], 3 ** size)
            self.assertEqual(row["exact_optimal_transversal_count"], 1)

    def test_net_and_countable_sequences(self):
        infinite = self.result["infinite_sequential_audit"]
        nets = infinite["binary_uncountable_model"]["finite_support_net_certificates"]
        self.assertEqual(infinite["finite_support_net_certificate_count"], 13)
        self.assertEqual(infinite["finite_support_net_bound_check_count"], 39)
        row = nets[7]
        self.assertEqual(row["intersection_size"], 7)
        self.assertEqual(row["base_cost"], "7")
        self.assertEqual(row["samples"][-1]["time"], "32")
        self.assertEqual(Fraction(row["samples"][-1]["gap_over_time"]), Fraction(7, 32))
        for certificate in nets:
            for sample in certificate["samples"]:
                self.assertLessEqual(Fraction(sample["gap_over_time"]),
                                     Fraction(1, sample["time_index"]))
                self.assertEqual(sample["gap_over_time"], sample["gap_over_value"])
        sequences = infinite["binary_uncountable_model"]["countable_sequence_certificates"]
        self.assertEqual(infinite["countable_sequence_certificate_count"], 16)
        self.assertEqual(sequences[6]["time"], "56")
        self.assertEqual(sequences[6]["gap_over_time"], "1/8")
        for certificate in sequences:
            k = certificate["index"]
            self.assertEqual(Fraction(certificate["gap_over_time"]), Fraction(1, k + 1))
            self.assertTrue(certificate["ordinary_sequence_realizes_target"])

    def test_uncountable_obstruction_and_exact_boundary(self):
        model = self.result["infinite_sequential_audit"]["binary_uncountable_model"]
        self.assertEqual(model["ray_value"], "t")
        self.assertEqual(model["eta"], "1")
        self.assertEqual(model["gamma"], "0")
        self.assertEqual(model["time_relative_visible_set"], "all transversals")
        self.assertEqual(model["value_relative_visible_set"], "all transversals")
        self.assertEqual(model["ordinary_sequence_visible_set"],
                         "exactly transversals whose p-support P is countable")
        self.assertTrue(model["sequence_visible_subset_dense"])
        self.assertTrue(model["sequence_visible_subset_proper"])
        self.assertFalse(model["sequence_visible_subset_closed"])
        self.assertFalse(model["infinite_base_cost_prevents_sequence_realization"])
        obstruction = model["uncountable_obstruction_certificate"]
        self.assertTrue(obstruction["eventual_finite_term_support"])
        self.assertTrue(obstruction["target_support_subset_of_countable_union"])
        self.assertTrue(obstruction["countable_union_of_finite_sets_is_countable"])
        self.assertFalse(obstruction["uncountable_support_contained_in_countable_union"])
        self.assertFalse(obstruction["ordinary_sequence_realization"])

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
        payload = independent.audit_payload()
        self.assertEqual(payload, self.payload)
        self.assertEqual(independent.canonical_bytes(payload),
                         subject.canonical_bytes(self.payload))

    def test_cli_audits_and_optional_replays(self):
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_sequential_visibility",
             "--audit-json"],
            [sys.executable, str(INDEPENDENT), "--audit-json"],
        ]
        if subject.WITNESS.exists():
            commands.extend([
                [sys.executable, "-m", "typeb.transport.branch01_sequential_visibility",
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
            self.skipTest("round-65 unique witness has not been created")
        raw = subject.WITNESS.read_bytes()
        saved = json.loads(raw)
        self.assertEqual(raw, subject.canonical_bytes(saved))
        self.assertEqual(saved, self.payload)
        self.assertEqual(saved["round"], 65)
        self.assertEqual(saved["claim_ids"], ["B01-T172", "B01-T173"])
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
        self.assertEqual([row["id"] for row in own_claims],
                         ["B01-T172", "B01-T173"])
        for row in own_claims:
            self.assertEqual(len(row["witnesses"]), 1)
            witness = row["witnesses"][0]
            self.assertEqual(witness["path"],
                             "见证/运输/branch01-sequential-visibility.json")
            self.assertEqual(witness["sha256"], digest(subject.WITNESS))
            self.assertFalse(row["reads_target_coefficients"])
            self.assertFalse(row["solver_used"])

    def test_documentation_freeze_and_git_boundary(self):
        self.assertTrue(THEOREM.exists() and RECORD.exists())
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T172", "B01-T173", "136,902", "410,706",
                      "105,117", "可数邻域基", "不可数", "普通序列"):
            self.assertIn(token, text)
        frozen = {
            "src/typeb/transport/branch01_secondary_visible_cluster.py":
                "f368b445650a4014bc50b27daa6587841c673d16a786e572549371f399e493bf",
            "测试/只读分支01第060轮可见聚点验证.py":
                "0c056edef70e585b6f3453929f3e7db4226ea409737e0b7c475f1ee252366970",
            "文档/分支01/定理/横超射线值的可见聚点集与有限实现.md":
                "7de03da89b4c01c3bb9d5a7645038917791837322a4bbeb45bff697759e2ac53",
            "思维过程/分支01/第060轮-2026-12-14.md":
                "0d247f767376e3de035fa00a388d0a63e7f21ab3cabf8f24608c76b51e6cbaef",
            "见证/运输/branch01-secondary-visible-cluster.json":
                "36c56fa3f48b66a0253fafab9f79cb2549b474e90a3032802758022d910b45ec",
            "src/typeb/transport/branch01_approximate_visible_hierarchy.py":
                "8e1e7bdf70d4bd5fd8a6549530697385b787268e9888103db3465dcbdcef24a0",
            "测试/只读分支01第061轮近似可见层级验证.py":
                "b1f5217bdb56b261698c15f8456ba75ba2a998eef912c069b0cbe80837795b07",
            "文档/分支01/定理/横超射线值的近似最优可见层级.md":
                "256ede86fa5e1a09e0c49641b3c58462bfa22185fbc3fe9022b58c9db9b0b178",
            "思维过程/分支01/第061轮-2026-12-14.md":
                "23d89c6a74aaf2b7c1815890ddc45b2c1d52f89004ee4de19f5caa83b88b8563",
            "见证/运输/branch01-approximate-visible-hierarchy.json":
                "50a3751fcf488e892cea2ced043f20c6fa35fe7b90318539dca9bd90b1ead8fb",
            "src/typeb/transport/branch01_relative_visible_closure.py":
                "0a625bee1dfac844e62a63f92d65291a98f2e7418947568a079bd952fc16a0c5",
            "测试/只读分支01第062轮相对可见闭包验证.py":
                "e0d2e58324391346e0124110a8fec9079239747a24c27c35d7f47ca7cbf9050c",
            "文档/分支01/定理/横超射线值的相对误差可见闭包.md":
                "ac43f4ae9013f2fe0644d033e0c0422cb84461b5c1ee8f82381044ae49109fe8",
            "思维过程/分支01/第062轮-2026-12-14.md":
                "d74420aaf6aac017134e9d08dea4d2cca7c7cc4272ec4c1d0d0e926d5ef10af7",
            "见证/运输/branch01-relative-visible-closure.json":
                "83d06cb7dcb5428dd55fb8411684229c41540198b02633e6f9a76d5ed134a018",
            "src/typeb/transport/branch01_value_relative_phase.py":
                "f662c577a3732824fa4f29be9500dc7297ef04e96da44080fefcb93f7dee741a",
            "测试/只读分支01第063轮值相对误差相变验证.py":
                "aa302c5423193d22c43fd072c37bd100a1d0df01ce6260a31e5936b2f3a8a05e",
            "文档/分支01/定理/横超射线值的值相对误差相变.md":
                "48a59e2626fcf21a772cc934c8be5f880a025caba69b6cdea78235b511087db9",
            "思维过程/分支01/第063轮-2026-12-14.md":
                "0b6131cf8257d427f85a9b8c695fc91c50ce8d6c92fdf667b5fad57eeb5a213a",
            "见证/运输/branch01-value-relative-phase.json":
                "ab96dde2f54840ff107319e192f8a9760e077090a258a0073acca60a3ef893e9",
            "src/typeb/transport/branch01_unbounded_intercept_visibility.py":
                "974934da80b65db7ca9fafe965066c026c48bfe77b8f5fe4918adeb113b935d5",
            "测试/只读分支01第064轮无限截距可见性验证.py":
                "2b14bc7709e2a28209d7f2db78639899266bfd54d5b53568d5330524e5fccbef",
            "文档/分支01/定理/横超射线值的无限截距可见性.md":
                "c0b0081653fe08a8f873bf00080fabab4a0513b57dc11a31f7d84185cdc4769e",
            "思维过程/分支01/第064轮-2026-12-14.md":
                "9d2fb7834b625fe98a0973bd809a96ff4f29f35d42bd44ba578af41608908d01",
            "见证/运输/branch01-unbounded-intercept-visibility.json":
                "843e159a5ab563456a3047766bfb47cdf6d1bf996b3a45e4a951e9b56aa8bdaf",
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
