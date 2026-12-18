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
from typeb.transport import branch01_essential_edge_horizon as main

SPEC = importlib.util.spec_from_file_location(
    "readonly_r044", ROOT / "测试/只读分支01第044轮本质约束边最优截断验证.py")
readonly = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-essential-edge-horizon.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
THEOREM = ROOT / "文档/分支01/定理/计时超图的本质约束基与绝对最优截断.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-anchor-tail-cutoff.json"
ROUND043_MODULE = ROOT / "src/typeb/transport/branch01_anchor_tail_cutoff.py"
ROUND043_READONLY = ROOT / "测试/只读分支01第043轮锚定封尾最优截断验证.py"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round044EssentialEdgeHorizonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primary = main.build_audit()
        cls.independent = readonly.build_audit()

    def test_01_general_proof_and_scope(self) -> None:
        theorem = THEOREM.read_text(encoding="utf-8")
        for text in ("B01-T129", "B01-T130", "任意有限非空宇宙", "首次出现时点",
                     "精确必要充分条件", "T_{\\mathrm{ess}}", "U\\setminus C",
                     "全部早期可容许族与全部全局代表族完全相同",
                     "代表族相等与极小横超相等等价", "真超边不能替代本质边",
                     "任意实 \\(q>1\\)", "T_{\\mathrm{ess}}=1", "b+1",
                     "纯化证书范围内的最优截断不必是所有正整数截断中的绝对最优值"):
            self.assertIn(text, theorem)
        self.assertIn("没有给出任意无限系数列的统一输入编码或可判定算法", theorem)
        self.assertIn("没有解决原 ballot 字问题", theorem)
        self.assertIn("这些计数不替代", theorem)
        self.assertIn("探索阶段对第038轮既有12份模型的观察不计入", theorem)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = (ROOT / "src/typeb/transport/branch01_essential_edge_horizon.py"
                  ).read_text(encoding="utf-8")
        tree = ast.parse(source)
        for name in ("essential_edge_data", "essential_edge_horizon",
                     "horizon_is_exact", "maximal_failure_certificate"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            dumped = ast.dump(function)
            self.assertNotIn("read_text", dumped)
            self.assertNotIn("open(", dumped)
            self.assertNotIn("direct_hitting_families_audit", dumped)
            self.assertNotIn("minimal_transversals_global_audit", dumped)
            self.assertNotIn("small_timed_hypergraphs_audit", dumped)
            self.assertNotIn("gaussian_essential_horizons_audit", dumped)
            self.assertNotIn("solver", dumped)
        self.assertIn('path.open("xb")', source)
        self.assertNotIn("--force", source)
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertNotIn("open(", ast.dump(build))

    def test_03_abstract_exact_horizon_exhaustion(self) -> None:
        result = self.primary["abstract_temporal_hypergraphs"]
        self.assertEqual(result["system_count"], 500)
        self.assertEqual(result["optimal_horizon_one_count"], 132)
        self.assertEqual(result["optimal_horizon_two_count"], 170)
        self.assertEqual(result["optimal_horizon_three_count"], 198)
        self.assertEqual(result["horizon_checks"], 2500)
        self.assertEqual(result["exact_horizon_checks"], 1934)
        self.assertEqual(result["premature_horizon_checks"], 566)
        self.assertEqual(result["candidate_membership_checks"], 18920)
        self.assertEqual(result["maximal_failure_certificate_checks"], 566)
        self.assertEqual(result["premature_minimal_witness_checks"], 566)
        self.assertEqual(result["essential_transversal_involution_checks"], 500)
        latest = result["examples"]["latest_essential_edge"]
        self.assertEqual(latest["essential_edges"], [[1], [2]])
        self.assertEqual(latest["first_occurrences"], {"[1]": 1, "[2]": 2})
        self.assertEqual(latest["optimal_horizon"], 3)
        self.assertEqual(latest["global_minimal_basis"], [[1, 2]])
        self.assertEqual(latest["premature_witness_at_T2"][
            "maximal_early_admissible_nonrepresenting_family"], [1])
        compressed = result["examples"]["early_compression_through_redundant_supersets"]
        self.assertEqual(compressed["essential_edges"], [[1]])
        self.assertEqual(compressed["first_occurrence_of_essential_edge"], 0)
        self.assertEqual(compressed["optimal_horizon"], 1)
        self.assertFalse(result["finite_audits_replace_arbitrary_finite_universe_proof"])
        self.assertEqual(result["violation_count"], 0)

    def test_04_failure_certificates_and_degenerate_guards(self) -> None:
        timed = ((0, (1, 2)), (1, (1,)), (2, (2,)), (3, (2,)))
        self.assertEqual(main.essential_edge_horizon((1, 2), timed), 3)
        self.assertFalse(main.horizon_is_exact((1, 2), timed, 2))
        self.assertTrue(main.horizon_is_exact((1, 2), timed, 3))
        certificate = main.maximal_failure_certificate((1, 2), timed, 2)
        self.assertEqual(certificate["missing_essential_edge"], [2])
        self.assertEqual(certificate["first_occurrence"], 2)
        self.assertEqual(certificate[
            "maximal_early_admissible_nonrepresenting_family"], [1])
        with self.assertRaises(main.VerificationError):
            main.maximal_failure_certificate((1, 2), timed, 3)
        compressed = ((0, (1,)), (1, (1, 2)), (4, (1, 2)))
        self.assertEqual(main.essential_edge_horizon((1, 2), compressed), 1)
        for universe, edges in (
            ((), ((0, (1,)),)),
            ((2, 1), ((0, (1,)),)),
            ((1,), ()),
            ((1,), ((1, (1,)),)),
            ((1,), ((0, ()),)),
            ((1,), ((0, (1, 2)),)),
        ):
            with self.assertRaises(main.VerificationError):
                main.essential_edge_horizon(universe, edges)
        with self.assertRaises(main.VerificationError):
            main.horizon_is_exact((1,), ((0, (1,)),), 0)
        scope = self.primary["scope"]
        self.assertTrue(scope["essential_first_occurrence_formula_proved"])
        self.assertTrue(scope["premature_maximal_failure_witness_proved"])
        self.assertTrue(scope[
            "round038_pre_purity_tail_horizon_classified_under_finite_timed_certificate"])
        self.assertTrue(scope["round043_pure_certificate_bounds_preserved"])
        self.assertFalse(scope["round043_pure_horizon_always_absolute"])
        self.assertFalse(scope["arbitrary_infinite_coefficient_sequence_algorithm_claimed"])

    def test_05_gaussian_arbitrary_parameter_and_formal_models(self) -> None:
        result = self.primary["gaussian_essential_horizons"]
        self.assertEqual(result["model_count"], 8)
        self.assertEqual(result["round043_two_type_model_count"], 6)
        self.assertEqual(result["infinite_tied_integer_q_model_count"], 2)
        self.assertEqual(result["direct_rank_order_checks"], 53)
        self.assertEqual(result["direct_rank_value_checks"], 193)
        self.assertEqual(result["direct_attainer_checks"], 53)
        self.assertEqual(result["horizon_checks"], 61)
        self.assertEqual(result["premature_horizon_checks"], 12)
        self.assertEqual(result["singleton_representation_rank_checks"], 32)
        self.assertEqual(result["arbitrary_real_q_infinite_tied_absolute_optimum"], 1)
        self.assertEqual(result["arbitrary_real_q_infinite_tied_purity_certified_optimum"], 2)
        self.assertTrue(result["arbitrary_real_q_infinite_tied_strict_pre_purity_compression"])
        self.assertTrue(result["round043_upper_bound_remains_sharp"])
        self.assertTrue(result["pure_certificate_horizon_is_not_always_absolute"])
        rows = {(row["family"], row["q"], row.get("epsilon")): row
                for row in result["model_rows"]}
        tight = rows[("round043_two_type", 2, "1/4")]
        self.assertEqual((tight["purity_start"], tight["old_tail_start"],
                          tight["absolute_optimal_horizon"]), (2, 3, 3))
        delayed = rows[("round043_two_type", 2, "1/64")]
        self.assertEqual((delayed["old_tail_start"],
                          delayed["absolute_optimal_horizon"]), (7, 3))
        self.assertEqual(delayed["essential_edges"], [[1], [2]])
        self.assertEqual(delayed["first_occurrences"], {"[1]": 1, "[2]": 2})
        self.assertEqual(delayed["premature_maximal_failure_at_purity"][
            "maximal_early_admissible_nonrepresenting_family"], [1])
        for q in (2, 3):
            row = rows[("infinite_tied_terminal", q, None)]
            self.assertEqual(row["purity_start"], 2)
            self.assertEqual(row["absolute_optimal_horizon"], 1)
            self.assertEqual(row["essential_edges"], [[1, 2]])
            self.assertEqual(row["global_minimal_basis"], [[1], [2]])
        self.assertFalse(result["finite_windows_replace_all_order_proof"])

    def test_06_independent_stdlib_and_readonly_boundaries(self) -> None:
        self.assertEqual(self.primary, self.independent)
        self.assertEqual(main.canonical_sha256(self.primary),
                         readonly.canonical_sha256(self.independent))
        path = ROOT / "测试/只读分支01第044轮本质约束边最优截断验证.py"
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
        self.assertIn("one-element deletion", source)
        self.assertIn("size-ordered combinations", source)
        self.assertIn("q-Pascal", source)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_essential_edge_horizon",
                          "--audit-json"],
                prefix + [str(ROOT / "测试/只读分支01第044轮本质约束边最优截断验证.py"),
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
        self.assertEqual(payload["round"], 44)
        self.assertEqual(payload["claim_ids"], ["B01-T129", "B01-T130"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T129", "B01-T130"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND043_MODULE),
                         "94c1611a7dea1c6bb4de27dc1e4fd955889388f7068d3ab6f224de8b691f2fb9")
        self.assertEqual(sha256(ROUND043_READONLY),
                         "3d693fb21a6ec3c99e38dbec9320a7410f53c6f476329e4099abd432c026a27b")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第044轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第045轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第044轮", branch_readme)
        self.assertIn("第044轮", outcomes)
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
