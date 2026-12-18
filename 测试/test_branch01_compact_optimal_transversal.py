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
from typeb.transport import branch01_compact_optimal_transversal as main

SPEC = importlib.util.spec_from_file_location(
    "readonly_r047", ROOT / "测试/只读分支01第047轮紧致最优横超验证.py")
readonly = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-compact-optimal-transversal.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
THEOREM = ROOT / "文档/分支01/定理/有限边横超的紧致达到性与零权扩张.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-weighted-optimum-horizon.json"
ROUND046_MODULE = ROOT / "src/typeb/transport/branch01_weighted_optimum_horizon.py"
ROUND046_READONLY = ROOT / "测试/只读分支01第046轮加权最优稳定截断验证.py"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round047CompactOptimalTransversalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primary = main.build_audit()
        cls.independent = readonly.build_audit()

    def test_01_general_proof_and_scope(self) -> None:
        theorem = THEOREM.read_text(encoding="utf-8")
        for text in ("B01-T135", "B01-T136", "任意非空基集", "非空且有限",
                     "任意实权重", "Tychonoff", "clopen", "下半连续函数",
                     "达到其下确界", "有限本质基", "零权扩张",
                     "\\mathfrak M_{\\min}", "不能多含任何正权元素",
                     "达到性前提的解除", r"任意实 \(q>1\)",
                     "T_{\\mathrm{val}}=T_{\\mathrm{opt}}=T_{\\mathrm{full}}=\\infty",
                     "全局下确界为0", "有限边条件不可删除",
                     "上述计数只审计任意基集"):
            self.assertIn(text, theorem)
        self.assertIn("没有给出任意无限系数列的统一输入编码或可判定算法", theorem)
        self.assertIn("没有解决原 ballot 字问题", theorem)
        self.assertIn("紧致性不给出从任意无限输入构造最优解的统一算法", theorem)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = (ROOT / "src/typeb/transport/branch01_compact_optimal_transversal.py"
                  ).read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("zero_weight_expansion", "optimal_excess_certificate",
                     "zero_weight_closure", "geometric_pair_certificate",
                     "infinite_edge_geometric_certificate"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("finite_optimal_structure_audit", dumped)
            self.assertNotIn("finite_model_audit", dumped)
            self.assertNotIn("solver", dumped)
        self.assertIn('path.open("xb")', source)
        self.assertNotIn("--force", source)
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertNotIn("open(", ast.dump(build))

    def test_03_all_finite_static_hypergraphs(self) -> None:
        result = self.primary["finite_optimal_structure"]
        expected = {
            "hypergraph_count": 138, "weighted_instance_count": 3534,
            "subset_membership_checks": 27948, "transversal_count": 10125,
            "optimal_set_checks": 3534, "optimal_witness_checks": 5140,
            "closure_candidate_count": 5140, "minimal_transversal_count": 4677,
            "minimal_minimizer_count": 3888, "zero_optimum_instances": 744,
            "positive_optimum_instances": 2790, "multiple_minimizer_instances": 1246,
            "multiple_minimal_minimizer_instances": 345,
            "nontrivial_zero_expansion_instances": 901,
            "positive_weight_excess_rejections": 1,
        }
        for key, value in expected.items():
            self.assertEqual(result[key], value, key)
        self.assertEqual(result["universe_sizes"], [1, 2, 3])
        self.assertEqual(result["weights_audited"], [0, 1, 2])
        self.assertFalse(result["finite_audits_replace_arbitrary_ground_set_proof"])
        self.assertEqual(result["violation_count"], 0)

    def test_04_zero_weight_closure_attainment_examples_and_guards(self) -> None:
        result = self.primary["finite_optimal_structure"]
        empty = result["examples"]["empty_hypergraph_zero_weights"]
        self.assertEqual(empty["global_optimum"], 0)
        self.assertEqual(empty["minimal_minimizers"], [[]])
        self.assertEqual(empty["global_minimizers"], [[], [0], [1], [0, 1]])
        positive = result["examples"]["positive_weights_no_zero_expansion"]
        self.assertEqual(positive["global_optimum"], 1)
        self.assertEqual(positive["minimal_minimizers"], [[0], [1]])
        self.assertEqual(positive["global_minimizers"], [[0], [1]])
        self.assertEqual(main.zero_weight_expansion((0,), (1,), (1, 0)), (0, 1))
        self.assertEqual(main.zero_weight_closure(((0,),), (1, 2), (1, 0, 0)),
                         ((0,), (0, 1), (0, 2), (0, 1, 2)))
        excess = main.optimal_excess_certificate((0, 1), (0,), (1, 0))
        self.assertEqual(excess["excess"], [1])
        self.assertTrue(excess["all_excess_vertices_have_zero_weight"])
        with self.assertRaises(main.VerificationError):
            main.zero_weight_expansion((0,), (1,), (1, 1))
        with self.assertRaises(main.VerificationError):
            main.optimal_excess_certificate((0, 1), (0,), (1, 1))
        with self.assertRaises(main.VerificationError):
            main.optimal_excess_certificate((0,), (1,), (1, 0))
        with self.assertRaises(main.VerificationError):
            main.zero_weight_closure(((0, 0),), (), (0,))
        scope = self.primary["scope"]
        self.assertTrue(scope["finite_global_infimum_implies_attainment"])
        self.assertFalse(scope["finite_essential_basis_required_for_attainment"])
        self.assertTrue(scope["round046_attainment_hypothesis_is_redundant_for_finite_edges"])

    def test_05_arbitrary_geometric_boundaries(self) -> None:
        result = self.primary["geometric_boundaries"]
        self.assertEqual(result["arbitrary_parameter"], "real q>1")
        self.assertEqual(result["pair_model_checks"], 15)
        self.assertEqual(result["infinite_edge_checks"], 15)
        self.assertFalse(result["infinite_sets_enumerated"])
        first = result["pair_models"][0]
        self.assertEqual((first["q"], first["horizon"]), ("2", 1))
        self.assertEqual(first["global_optimum"], "2")
        self.assertEqual(first["early_optimum"], "1")
        self.assertEqual(first["remaining_tail"], "1")
        self.assertEqual(first["early_witness_first_blocking_time"], 1)
        self.assertTrue(first["global_minimum_attained_by_all_left_choices"])
        self.assertTrue(first["global_minimizer_unique"])
        for model in result["pair_models"]:
            self.assertEqual(model["value_horizon"], "infinity")
            self.assertEqual(model["optimal_level_horizon"], "infinity")
            self.assertEqual(model["full_horizon"], "infinity")
        for model in result["infinite_edge_models"]:
            self.assertEqual(model["global_infimum"], "0")
            self.assertFalse(model["global_minimum_attained"])
            self.assertFalse(model["edge_finite"])
        self.assertFalse(result["attainment_implies_finite_stabilization"])
        self.assertFalse(result["finite_edge_hypothesis_removable"])

    def test_06_independent_stdlib_and_readonly_boundaries(self) -> None:
        self.assertEqual(self.primary, self.independent)
        self.assertEqual(main.canonical_sha256(self.primary),
                         readonly.canonical_sha256(self.independent))
        path = ROOT / "测试/只读分支01第047轮紧致最优横超验证.py"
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
        self.assertIn("Size-ordered combinations", source)
        self.assertIn("Combinations of edges", source)
        self.assertIn("Direct additive weights", source)
        self.assertIn("finite geometric closed form", source)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_compact_optimal_transversal",
                          "--audit-json"],
                prefix + [str(ROOT / "测试/只读分支01第047轮紧致最优横超验证.py"),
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
        self.assertEqual(payload["round"], 47)
        self.assertEqual(payload["claim_ids"], ["B01-T135", "B01-T136"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T135", "B01-T136"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND046_MODULE),
                         "5e8817368650d3dcc6b5f82c1922c269ca2741d04a5d26b384ac953bbe147360")
        self.assertEqual(sha256(ROUND046_READONLY),
                         "a5034b235d2ee39ec00c1b013eafa85172dc6648fd12fa935fcf5d22bc75f4be")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第047轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第048轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第047轮", branch_readme)
        self.assertIn("第047轮", outcomes)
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
