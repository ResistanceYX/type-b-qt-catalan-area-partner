from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from typeb.transport import branch01_weighted_optimum_horizon as main

SPEC = importlib.util.spec_from_file_location(
    "readonly_r046", ROOT / "测试/只读分支01第046轮加权最优稳定截断验证.py")
readonly = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-weighted-optimum-horizon.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
THEOREM = ROOT / "文档/分支01/定理/有限边分层计时超图的最优值与最优解截断.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-layered-finite-edge-horizon.json"
ROUND045_MODULE = ROOT / "src/typeb/transport/branch01_layered_finite_edge_horizon.py"
ROUND045_READONLY = ROOT / "测试/只读分支01第045轮有限边分层截断验证.py"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round046WeightedOptimumHorizonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primary = main.build_audit()
        cls.independent = readonly.build_audit()

    def test_01_general_proof_and_scope(self) -> None:
        theorem = THEOREM.read_text(encoding="utf-8")
        for text in ("B01-T133", "B01-T134", "任意非空基集", "每层可为空",
                     "任意实权重", "全局最优值", "首次阻断时点",
                     "S\\in\\mathfrak R_T\\iff b_S\\ge T",
                     "\\mu_T=\\mu\\iff T>\\beta", "\\mathfrak O_T=\\mathfrak M",
                     "\\mathfrak M_T=\\mathfrak M", "\\beta\\le\\gamma\\le\\tau",
                     "有限本质基", "不要求每层有限", "0<a<r",
                     "T_{\\mathrm{val}}=1<T_{\\mathrm{opt}}=a+1",
                     "T_{\\mathrm{opt}}=T_{\\mathrm{full}}=\\infty",
                     "上述计数只审计任意基集"):
            self.assertIn(text, theorem)
        self.assertIn("没有给出任意无限系数列的统一输入编码或可判定算法", theorem)
        self.assertIn("没有解决原 ballot 字问题", theorem)
        self.assertIn("有限本质基是给出达到性和三种有限截断的方便充分条件", theorem)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = (ROOT / "src/typeb/transport/branch01_weighted_optimum_horizon.py"
                  ).read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("first_occurrences", "first_blocking_time",
                     "stabilization_horizons", "separation_layers"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("finite_weighted_presentations_audit", dumped)
            self.assertNotIn("direct_state_audit", dumped)
            self.assertNotIn("solver", dumped)
        self.assertIn('path.open("xb")', source)
        self.assertNotIn("--force", source)
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertNotIn("open(", ast.dump(build))

    def test_03_all_finite_weighted_presentations(self) -> None:
        result = self.primary["finite_weighted_presentations"]
        expected = {
            "presentation_count": 520, "empty_global_presentation_count": 2,
            "weighted_instance_count": 4632, "candidate_cost_checks": 18480,
            "non_global_blocking_time_checks": 12684, "horizon_chain_checks": 4632,
            "horizon_checks": 13896, "value_exact_checks": 11228,
            "optimal_level_exact_checks": 10068, "minimizer_set_exact_checks": 10068,
            "full_exact_checks": 9960, "strict_value_optimal_count": 882,
            "strict_optimal_full_count": 84, "all_three_strict_count": 8,
            "all_three_equal_count": 3674,
        }
        for key, value in expected.items():
            self.assertEqual(result[key], value, key)
        self.assertEqual(result["horizon_distributions"], {
            "value": {"1": 2670, "2": 1256, "3": 706},
            "optimal_level": {"1": 1860, "2": 1716, "3": 1056},
            "full": {"1": 1788, "2": 1752, "3": 1092},
        })
        self.assertEqual(result["weights_audited"], [0, 1, 2])
        self.assertEqual(result["audited_horizons"], [1, 2, 3])
        self.assertFalse(result["finite_audits_replace_arbitrary_weight_proof"])
        self.assertEqual(result["violation_count"], 0)

    def test_04_attainment_empty_global_zero_weight_and_guards(self) -> None:
        result = self.primary["finite_weighted_presentations"]
        empty = result["examples"]["empty_global_positive_weight"]
        self.assertEqual(empty["global_optimum"], 0)
        self.assertEqual(empty["global_minimizers"], [[]])
        self.assertEqual(empty["horizons"], [1, 1, 1])
        zero = result["examples"]["zero_weight_value_before_optimal_set"]
        self.assertEqual(zero["horizons"], [1, 2, 2])
        self.assertEqual(zero["empty_family_first_blocking_time"], 1)
        self.assertEqual(main.first_blocking_time((), {(1,): 0, (2,): 4}), 0)
        self.assertEqual(main.first_blocking_time((1,), {(1,): 0, (2,): 4}), 4)
        with self.assertRaises(main.VerificationError):
            main.first_blocking_time((1,), {(1,): 0})
        with self.assertRaises(main.VerificationError):
            main.first_blocking_time((2, 1), {(1,): 0, (2,): 4})
        self.assertEqual(main.stabilization_horizons((), (), ())["horizon_chain"],
                         [1, 1, 1])
        with self.assertRaises(main.VerificationError):
            main.stabilization_horizons((2,), (1,), (3,))
        for parameters in ((0, 2), (2, 2), (3, 2), (1.0, 2)):
            with self.assertRaises(main.VerificationError):
                main.separation_layers(*parameters)
        scope = self.primary["scope"]
        self.assertTrue(scope["finite_essential_basis_implies_attainment"])
        self.assertFalse(scope["finite_essential_basis_does_not_require_finite_layers"]
                         is False)
        self.assertFalse(scope["finite_audits_replace_general_proofs"])

    def test_05_parameter_separation_and_infinite_boundary(self) -> None:
        result = self.primary["parameter_separation"]
        self.assertEqual(result["arbitrary_parameters"], "integers a,r with 0<a<r")
        self.assertEqual(result["general_formula"], [1, "a+1", "r+1"])
        self.assertEqual(result["direct_horizon_checks"], 12)
        self.assertEqual(len(result["audited_models"]), 3)
        for model, (a, r) in zip(result["audited_models"], ((1, 2), (1, 4), (3, 7))):
            self.assertEqual((model["a"], model["r"]), (a, r))
            self.assertEqual(model["global_minimizers"], [[1, 3]])
            self.assertEqual((model["value_horizon"], model["optimal_level_horizon"],
                              model["full_horizon"]), (1, a + 1, r + 1))
            self.assertTrue(model["strict_separation"])
        infinite = self.primary["infinite_value_boundary"]
        self.assertEqual(infinite["global_optimum"], 1)
        self.assertEqual(infinite["value_horizon"], 1)
        self.assertEqual(infinite["optimal_level_horizon"], "infinity")
        self.assertEqual(infinite["full_horizon"], "infinity")
        self.assertEqual(infinite["symbolic_checks"], 5)
        self.assertFalse(infinite["infinite_sets_enumerated"])
        self.assertTrue(infinite[
            "finite_value_stabilization_does_not_imply_finite_optimal_level_or_full"])
        self.assertFalse(self.primary["scope"][
            "arbitrary_infinite_coefficient_sequence_algorithm_claimed"])

    def test_06_independent_stdlib_and_readonly_boundaries(self) -> None:
        self.assertEqual(self.primary, self.independent)
        self.assertEqual(main.canonical_sha256(self.primary),
                         readonly.canonical_sha256(self.independent))
        path = ROOT / "测试/只读分支01第046轮加权最优稳定截断验证.py"
        source = path.read_text(encoding="utf-8")
        tree = ast.parse(source)
        imports = set()
        for node in tree.body:
            if isinstance(node, ast.Import):
                imports.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imports.add(node.module)
        self.assertFalse(any(name.startswith("typeb") for name in imports))
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertNotIn("open(", ast.dump(build))
        self.assertNotIn("if False", source)
        self.assertIn("Size-ordered combinations", source)
        self.assertIn("Combinations of edges", source)
        self.assertIn("Direct additive weights", source)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_weighted_optimum_horizon",
                          "--audit-json"],
                prefix + [str(ROOT / "测试/只读分支01第046轮加权最优稳定截断验证.py"),
                          "--audit-json"],
            ]
            for command in commands:
                completed = subprocess.run(command, cwd=ROOT, env=environment,
                                           check=True, capture_output=True, text=True)
                outputs.append(json.loads(completed.stdout)["result"])
        self.assertTrue(all(result == self.primary for result in outputs))
        if WITNESS.exists():
            self.assertEqual(main.verify_witness()["status"], "verified")
            self.assertEqual(readonly.verify_witness()["status"], "verified")

    def test_08_unique_witness_registry_and_frozen_predecessor(self) -> None:
        self.assertTrue(WITNESS.is_file())
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 46)
        self.assertEqual(payload["claim_ids"], ["B01-T133", "B01-T134"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T133", "B01-T134"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND045_MODULE),
                         "68abc6dfd624bf2817297c4fbc93f6bfab8ccb9dff77adc64985591183de7d0f")
        self.assertEqual(sha256(ROUND045_READONLY),
                         "8cbf6bcc96474ff92ef58e928ee797dc998b5c66eb5b1b0fde90764685955760")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第046轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第047轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第046轮", branch_readme)
        self.assertIn("第046轮", outcomes)
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        for path in (THEOREM, record_path, ROOT / "分支01/README.md",
                     ROOT / "分支01/成果.md", ROOT / "分支01/复现.md"):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("\x00", text)
            for target in re.findall(r"\[[^]]+\]\(([^)]+)\)", text):
                candidate = target.split("#")[0]
                is_local_document = (candidate.endswith((".md", ".yaml", ".json", ".py"))
                                     or "/" in candidate)
                if ("://" not in target and candidate and not target.startswith("#")
                        and is_local_document):
                    self.assertTrue((path.parent / candidate).resolve().exists(),
                                    (path, target))


if __name__ == "__main__":
    unittest.main()
