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
from typeb.transport import branch01_layered_finite_edge_horizon as main

SPEC = importlib.util.spec_from_file_location(
    "readonly_r045", ROOT / "测试/只读分支01第045轮有限边分层截断验证.py")
readonly = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-layered-finite-edge-horizon.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
THEOREM = ROOT / "文档/分支01/定理/任意基集有限边分层计时超图的截断与有限核.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-essential-edge-horizon.json"
ROUND044_MODULE = ROOT / "src/typeb/transport/branch01_essential_edge_horizon.py"
ROUND044_READONLY = ROOT / "测试/只读分支01第044轮本质约束边最优截断验证.py"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round045LayeredFiniteEdgeHorizonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primary = main.build_audit()
        cls.independent = readonly.build_audit()

    def test_01_general_proof_and_scope(self) -> None:
        theorem = THEOREM.read_text(encoding="utf-8")
        for text in ("B01-T131", "B01-T132", "任意非空基集", "每层可以是空族",
                     "完整本质化条件", "有限边条件", "空全局", "首次出现时点",
                     "N_C=U\\setminus C", "B01-T119", "T_{\\mathrm{ess}}=1+\\tau",
                     "没有任何有限正整数截断精确", "任意高斯正系数族",
                     "有限层、有限本质基与有限核", "V_{\\mathrm{ess}}",
                     "无限层使", "无限尾边使", "这些计数只审计一般证明"):
            self.assertIn(text, theorem)
        self.assertIn("没有给出任意无限系数列的统一输入编码或可判定算法", theorem)
        self.assertIn("没有解决原 ballot 字问题", theorem)
        self.assertIn("不否定 (4) 在（W）成立时对无限边仍有效", theorem)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = (ROOT / "src/typeb/transport/branch01_layered_finite_edge_horizon.py"
                  ).read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("normalize_timed_layers", "essential_layer_data",
                     "essential_layer_horizon", "layer_horizon_is_exact",
                     "essential_layer_kernel", "layer_maximal_failure_certificate"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("direct_hitting_families_audit", dumped)
            self.assertNotIn("small_layered_hypergraphs_audit", dumped)
            self.assertNotIn("infinite_boundary_audit", dumped)
            self.assertNotIn("solver", dumped)
        self.assertIn('path.open("xb")', source)
        self.assertNotIn("--force", source)
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertNotIn("open(", ast.dump(build))

    def test_03_all_finite_three_layer_presentations(self) -> None:
        result = self.primary["finite_layered_presentations"]
        self.assertEqual(result["presentation_count"], 520)
        self.assertEqual(result["empty_global_presentation_count"], 2)
        self.assertEqual(result["optimal_horizon_one_count"], 202)
        self.assertEqual(result["optimal_horizon_two_count"], 196)
        self.assertEqual(result["optimal_horizon_three_count"], 122)
        self.assertEqual(result["horizon_checks"], 2600)
        self.assertEqual(result["exact_horizon_checks"], 2160)
        self.assertEqual(result["premature_horizon_checks"], 440)
        self.assertEqual(result["candidate_membership_checks"], 10320)
        self.assertEqual(result["kernel_membership_checks"], 2064)
        self.assertEqual(result["maximal_failure_certificate_checks"], 440)
        self.assertEqual(result["premature_minimal_witness_checks"], 440)
        self.assertEqual(result["finite_layer_equivalence_checks"], 520)
        empty = result["examples"]["empty_global_constraints"]
        self.assertEqual(empty["optimal_horizon"], 1)
        self.assertEqual(empty["global_minimal_basis"], [[]])
        layered = result["examples"]["simultaneous_redundant_initial_layer"]
        self.assertEqual(layered["essential_edges"], [[1], [2]])
        self.assertEqual(layered["first_occurrences"], {"[1]": 0, "[2]": 1})
        self.assertEqual(layered["optimal_horizon"], 2)
        self.assertEqual(layered["premature_witness_at_T1"][
            "maximal_early_admissible_nonrepresenting_family"], [1])
        self.assertFalse(result["finite_audits_replace_arbitrary_ground_set_proof"])
        self.assertEqual(result["violation_count"], 0)

    def test_04_empty_global_terminal_free_and_kernel_guards(self) -> None:
        empty = ((0, ()), (1, ()), (2, ()))
        self.assertEqual(main.essential_layer_data((1,), empty), ((), {}, ()))
        self.assertEqual(main.essential_layer_horizon((1,), empty), 1)
        self.assertEqual(main.essential_layer_kernel((1,), empty), ())
        self.assertTrue(main.layer_horizon_is_exact((1,), empty, 1))
        terminal_free = ((0, ()), (1, ((1,),)))
        self.assertEqual(main.essential_layer_horizon((1,), terminal_free), 2)
        certificate = main.layer_maximal_failure_certificate((1,), terminal_free, 1)
        self.assertEqual(certificate["missing_essential_edge"], [1])
        self.assertEqual(certificate["maximal_early_admissible_nonrepresenting_family"], [])
        with self.assertRaises(main.VerificationError):
            main.layer_maximal_failure_certificate((1,), empty, 1)
        for universe, layers in (
            ((), ()),
            ((2, 1), ()),
            ((1,), ((0, ((1, 2),)),)),
            ((1,), ((0, ((),)),)),
            ((1,), ((-1, ((1,),)),)),
        ):
            with self.assertRaises(main.VerificationError):
                main.essential_layer_horizon(universe, layers)
        external = self.primary["external_vertex_kernel"]
        self.assertEqual(external["essential_kernel"], [1, 2])
        self.assertEqual(external["outside_kernel_vertex"], 3)
        self.assertEqual(external["candidate_membership_checks"], 8)
        self.assertEqual(external["global_hitting_families"], [[1, 2], [1, 2, 3]])
        self.assertTrue(external["all_minimal_transversals_contained_in_kernel"])
        scope = self.primary["scope"]
        self.assertFalse(scope["order_zero_terminal_constraint_required"])
        self.assertTrue(scope["empty_global_hypergraph_handled"])
        self.assertTrue(scope["finite_kernel_reduction_proved"])
        self.assertTrue(scope["round044_finite_universe_single_edge_theorem_recovered"])

    def test_05_infinite_boundaries_and_gaussian_trace_scope(self) -> None:
        result = self.primary["infinite_boundaries"]
        singleton = result["unbounded_singleton_finite_layers"]
        self.assertTrue(singleton["every_edge_finite"])
        self.assertTrue(singleton["every_layer_finite"])
        self.assertFalse(singleton["essential_basis_finite"])
        self.assertEqual(singleton["first_occurrence_supremum"], "infinity")
        self.assertFalse(singleton["finite_exact_horizon_exists"])
        self.assertEqual(singleton["symbolic_failure_checks"], 5)
        initial = result["infinite_initial_layer_of_finite_edges"]
        self.assertFalse(initial["every_layer_finite"])
        self.assertFalse(initial["essential_basis_finite"])
        self.assertEqual(initial["optimal_horizon"], 1)
        self.assertTrue(initial[
            "refutes_finite_horizon_implies_finite_basis_without_finite_layers"])
        tails = result["infinite_tail_edges"]
        self.assertFalse(tails["every_edge_finite"])
        self.assertTrue(tails["essential_basis_empty"])
        self.assertFalse(tails["complete_essentialization"])
        self.assertFalse(tails["global_minimal_transversal_exists"])
        self.assertEqual(tails["symbolic_failure_checks"], 5)
        self.assertTrue(tails[
            "vacuous_empty_essential_condition_is_not_a_valid_exactness_proof"])
        self.assertFalse(result["infinite_sets_enumerated"])
        theorem = THEOREM.read_text(encoding="utf-8")
        self.assertIn("任意非空类型集", theorem)
        self.assertIn("任意正系数", theorem)
        self.assertIn("无需固定有限前缀、终端纯化或有限根包络", theorem)
        self.assertIn("不是从任意无限系数列出发的统一输入编码或可判定算法", theorem)
        self.assertFalse(self.primary["scope"][
            "arbitrary_infinite_coefficient_sequence_algorithm_claimed"])

    def test_06_independent_stdlib_and_readonly_boundaries(self) -> None:
        self.assertEqual(self.primary, self.independent)
        self.assertEqual(main.canonical_sha256(self.primary),
                         readonly.canonical_sha256(self.independent))
        path = ROOT / "测试/只读分支01第045轮有限边分层截断验证.py"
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
        self.assertIn("One-element deletion", source)
        self.assertIn("Size-ordered combinations", source)
        self.assertIn("Combinations of edges", source)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_layered_finite_edge_horizon",
                          "--audit-json"],
                prefix + [str(ROOT / "测试/只读分支01第045轮有限边分层截断验证.py"),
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
        self.assertEqual(payload["round"], 45)
        self.assertEqual(payload["claim_ids"], ["B01-T131", "B01-T132"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T131", "B01-T132"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND044_MODULE),
                         "f36a0e932a06e5ff4acf68c79a43a2f6efbcdb8fb8f7acde77d451462aa8b12a")
        self.assertEqual(sha256(ROUND044_READONLY),
                         "317a1de11ec2df2457bdc2cdc354b77211337bc21a90aaa23f2745a9810ecc88")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第045轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第046轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第045轮", branch_readme)
        self.assertIn("第045轮", outcomes)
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
