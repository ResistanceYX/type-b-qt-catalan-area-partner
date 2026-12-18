from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from typeb.transport import branch01_gaussian_representing_upset as main

SPEC = importlib.util.spec_from_file_location(
    "readonly_r039", ROOT / "测试/只读分支01第039轮高斯代表子族上升闭包验证.py")
readonly = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-gaussian-representing-upset.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
THEOREM = ROOT / "文档/分支01/定理/高斯代表子族上升闭包与有限生成基.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-gaussian-terminal-anchor.json"
ROUND038_MODULE = ROOT / "src/typeb/transport/branch01_gaussian_terminal_anchor.py"
ROUND038_READONLY = ROOT / "测试/只读分支01第038轮高斯终端锚定验证.py"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round039RepresentingUpsetTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primary = main.build_model_audit()
        cls.independent = readonly.build_model_audit()

    def test_01_arbitrary_parameter_proof_and_scope(self) -> None:
        theorem = THEOREM.read_text(encoding="utf-8")
        for text in ("B01-T119", "B01-T120", "Zorn 引理", "反包含",
                     "非空有限集", "尾部超图", "有限边假设不可省略",
                     "唯一的 inclusion-最小上升生成集", "任意实 \\(q>1\\)"):
            self.assertIn(text, theorem)
        self.assertIn("每个代表子族 \\(E\\)，无论是否无限，都包含一个有限代表子族", theorem)
        self.assertIn("不要求 \\(E\\subseteq\\mathcal U_*\\)", theorem)
        self.assertIn("不声称极小横超有限", theorem)
        self.assertIn("没有给出任意无限系数列的统一可判定算法", theorem)
        self.assertIn("旧见证和旧文件均不倒写", theorem)

    def test_02_proof_certificates_do_not_scan_targets(self) -> None:
        source = (ROOT / "src/typeb/transport/branch01_gaussian_representing_upset.py"
                  ).read_text(encoding="utf-8")
        tree = ast.parse(source)
        function = next(node for node in tree.body
                        if isinstance(node, ast.FunctionDef)
                        and node.name == "model_certificate")
        called = {node.func.id for node in ast.walk(function)
                  if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)}
        self.assertFalse(any(name.startswith("direct_") for name in called))
        self.assertNotIn("read_text", ast.dump(function))
        self.assertIn('path.open("xb")', source)
        self.assertNotIn("--force", source)
        self.assertNotIn("solver", " ".join(called))
        for row in self.primary["model_rows"]:
            certificate = main.model_certificate(row["q"], row["model"])
            self.assertTrue(certificate["bounds_are_proof_derived_not_scan_fitted"])
            self.assertEqual(row["unified_universe"], certificate["unified_universe"])

    def test_03_all_kernel_subsets_and_direct_ranks(self) -> None:
        result = self.primary
        self.assertEqual(result["model_count"], 12)
        self.assertEqual(result["subset_candidate_checks"], 56)
        self.assertEqual(result["basis_containment_checks"], 56)
        self.assertEqual(result["direct_rank_order_checks"], 448)
        self.assertEqual(result["representing_subset_count"], 33)
        for row in result["model_rows"]:
            basis = [tuple(x) for x in row["finite_minimal_basis"]]
            self.assertTrue(basis)
            for candidate in row["candidates"]:
                family = tuple(candidate["subfamily"])
                expected = any(set(x) <= set(family) for x in basis)
                self.assertEqual(candidate["representing"], expected)
                self.assertEqual(candidate["direct_rank_window_matches"], expected)
                self.assertEqual(bool(candidate["contained_minimal_families"]), expected)
        positive = next(row for row in result["model_rows"]
                        if row["q"] == 3 and row["model"] == "positive")
        self.assertEqual(positive["finite_minimal_basis"], [[1], [2]])
        self.assertTrue(result["round037_positive_q3_erratum_preserved"])

    def test_04_nontrivial_abstract_basis_and_infinite_edge_counterexample(self) -> None:
        abstract = self.primary["abstract_nontrivial_basis"]
        self.assertEqual(abstract["minimal_basis"], [[1, 2], [2, 3]])
        self.assertEqual(abstract["representing_subfamily_count"], 6)
        self.assertEqual(abstract["generating_collection_count"], 16)
        self.assertEqual(abstract["inclusion_minimal_generating_sets"],
                         [[[1, 2], [2, 3]]])
        self.assertEqual(abstract["minimum_representing_cardinality"], 2)
        tail = self.primary["infinite_edge_counterexample"]
        self.assertEqual(tail["finite_candidates_checked"], 64)
        self.assertTrue(tail["all_infinite_subsets_are_transversals_by_proof"])
        self.assertTrue(tail["no_inclusion_minimal_transversal_by_proof"])
        self.assertTrue(tail["finite_window_is_not_the_arbitrary_parameter_proof"])

    def test_05_exterior_extensions_and_minimum_cardinality(self) -> None:
        self.assertEqual(self.primary["exterior_extension_checks"], 23)
        self.assertEqual(self.primary["exterior_rank_order_checks"], 184)
        self.assertEqual(self.primary["minimum_cardinality_checks"], 17)
        self.assertGreater(sum(row["exterior_extension_count"]
                               for row in self.primary["model_rows"]), 0)
        for row in self.primary["model_rows"]:
            self.assertTrue(row["all_arbitrary_representing_subfamilies_generated_by_proof"])
            self.assertTrue(row["not_every_representing_subfamily_is_inside_unified_universe"])
            minimum = row["minimum_representing_cardinality"]
            self.assertEqual(minimum, min(map(len, row["finite_minimal_basis"])))
            self.assertTrue(all(len(x) == minimum
                                for x in row["minimum_cardinality_families"]))

    def test_06_independent_stdlib_and_readonly_boundaries(self) -> None:
        self.assertEqual(self.primary, self.independent)
        self.assertEqual(main.canonical_sha256(self.primary),
                         readonly.canonical_sha256(self.independent))
        path = ROOT / "测试/只读分支01第039轮高斯代表子族上升闭包验证.py"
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
                     if isinstance(node, ast.FunctionDef) and node.name == "build_model_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertNotIn("open(", ast.dump(build))
        self.assertNotIn("--force", source)
        self.assertIn("def gaussian", source)
        self.assertIn("no size-pruning construction is reused", source)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_gaussian_representing_upset",
                          "--audit-json"],
                prefix + [str(ROOT / "测试/只读分支01第039轮高斯代表子族上升闭包验证.py"),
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
        self.assertEqual(payload["round"], 39)
        self.assertEqual(payload["claim_ids"], ["B01-T119", "B01-T120"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T119", "B01-T120"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND038_MODULE),
                         "dfe4c1ff6f702d82f80c15523d4e2c7c56783214ed95f2260a2deb2ad5fc8259")
        self.assertEqual(sha256(ROUND038_READONLY),
                         "1191e0af78f5944ef5b73376d8d005163fe2366356748fbd29c8efd021c5033a")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第039轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第040轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第039轮", branch_readme)
        self.assertIn("第039轮", outcomes)
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        for path in (THEOREM, record_path, ROOT / "分支01/README.md",
                     ROOT / "分支01/成果.md", ROOT / "分支01/复现.md"):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("\x00", text)
            for target in __import__("re").findall(r"\[[^]]+\]\(([^)]+)\)", text):
                candidate = target.split("#")[0]
                is_local_document = (candidate.endswith((".md", ".yaml", ".json", ".py"))
                                     or "/" in candidate)
                if "://" not in target and candidate and not target.startswith("#") and is_local_document:
                    self.assertTrue((path.parent / candidate).resolve().exists(),
                                    (path, target))


if __name__ == "__main__":
    unittest.main()
