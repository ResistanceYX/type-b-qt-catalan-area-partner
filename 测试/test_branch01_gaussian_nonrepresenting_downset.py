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
from typeb.transport import branch01_gaussian_nonrepresenting_downset as main

SPEC = importlib.util.spec_from_file_location(
    "readonly_r040", ROOT / "测试/只读分支01第040轮高斯非代表子族下降闭包验证.py")
readonly = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-gaussian-nonrepresenting-downset.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
THEOREM = ROOT / "文档/分支01/定理/高斯代表子族对偶下降闭包与最大非代表族.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-gaussian-representing-upset.json"
ROUND039_MODULE = ROOT / "src/typeb/transport/branch01_gaussian_representing_upset.py"
ROUND039_READONLY = ROOT / "测试/只读分支01第039轮高斯代表子族上升闭包验证.py"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round040NonrepresentingDownsetTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primary = main.build_model_audit()
        cls.independent = readonly.build_model_audit()

    def test_01_arbitrary_parameter_proof_and_scope(self) -> None:
        theorem = THEOREM.read_text(encoding="utf-8")
        for text in ("B01-T121", "B01-T122", "B01-T119", "主理想",
                     "一一对应", "有限反链", "Sperner 定理", "余有限集",
                     "任意实 \\(q>1\\)", "空集是唯一极小阻挡集"):
            self.assertIn(text, theorem)
        self.assertIn("有限集只有有限多个子集", theorem)
        self.assertIn("并未断言无限 \\(D\\) 上全部横超只有有限多个", theorem)
        self.assertIn("不依赖对 \\(E\\) 或 \\(D\\setminus E\\) 的无限枚举", theorem)
        self.assertIn("没有给出任意无限系数列的统一可判定算法", theorem)
        self.assertIn("原 ballot 字问题均未解决", theorem)

    def test_02_proof_certificates_do_not_scan_targets(self) -> None:
        source = (ROOT / "src/typeb/transport/branch01_gaussian_nonrepresenting_downset.py"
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

    def test_03_all_kernel_subsets_and_two_sided_certificates(self) -> None:
        result = self.primary
        self.assertEqual(result["model_count"], 12)
        self.assertEqual(result["subset_candidate_checks"], 56)
        self.assertEqual(result["basis_containment_checks"], 56)
        self.assertEqual(result["complement_blocking_checks"], 56)
        self.assertEqual(result["dual_certificate_checks"], 56)
        self.assertEqual(result["maximal_cover_checks"], 56)
        self.assertEqual(result["direct_rank_order_checks"], 448)
        self.assertEqual(result["representing_subset_count"], 33)
        self.assertEqual(result["nonrepresenting_subset_count"], 23)
        for row in result["model_rows"]:
            basis = [tuple(x) for x in row["finite_minimal_basis"]]
            blockers = [tuple(x) for x in row["minimal_blockers"]]
            maxima = [tuple(x) for x in row["maximal_nonrepresenting_subfamilies"]]
            for candidate in row["candidates"]:
                family = tuple(candidate["subfamily"])
                chosen = set(family)
                expected = any(set(x) <= chosen for x in basis)
                self.assertEqual(candidate["representing"], expected)
                self.assertEqual(candidate["nonrepresenting"], not expected)
                self.assertEqual(candidate["direct_rank_window_matches"], expected)
                self.assertEqual(candidate["complement_blocks_every_basis_edge"],
                                 not expected)
                self.assertEqual(bool(candidate["disjoint_minimal_blockers"]),
                                 not expected)
                self.assertTrue(all(not chosen & set(x) for x in blockers
                                    if list(x) in candidate["disjoint_minimal_blockers"]))
                self.assertEqual(bool(candidate["containing_maximal_nonrepresenting_families"]),
                                 not expected)
                self.assertTrue(all(chosen <= set(x) for x in maxima
                                    if list(x) in candidate["containing_maximal_nonrepresenting_families"]))
        positive = next(row for row in result["model_rows"]
                        if row["q"] == 3 and row["model"] == "positive")
        self.assertEqual(positive["finite_minimal_basis"], [[1], [2]])
        self.assertEqual(positive["minimal_blockers"], [[1, 2]])
        self.assertTrue(result["round037_positive_q3_erratum_preserved"])

    def test_04_abstract_duality_and_degenerate_cases(self) -> None:
        audits = self.primary["abstract_and_degenerate_audits"]
        abstract = audits["nontrivial_two_edge_basis"]
        self.assertEqual(abstract["basis"], [[1, 2], [2, 3]])
        self.assertEqual(abstract["blocking_subfamily_count"], 10)
        self.assertEqual(abstract["minimal_blockers"], [[2], [1, 3]])
        self.assertEqual(abstract["maximal_nonrepresenting_subfamilies"],
                         [[1, 3, 4], [2, 4]])
        self.assertEqual(abstract["representing_subfamily_count"], 6)
        self.assertEqual(abstract["nonrepresenting_subfamily_count"], 10)
        self.assertEqual(abstract["transversal_number"], 1)
        self.assertEqual(abstract["maximum_nonrepresenting_cardinality"], 3)
        self.assertEqual(abstract["maximum_cardinality_nonrepresenting_families"],
                         [[1, 3, 4]])
        empty_basis = audits["empty_basis"]
        self.assertEqual(empty_basis["minimal_blockers"], [[]])
        self.assertEqual(empty_basis["maximal_nonrepresenting_subfamilies"], [[1, 2]])
        self.assertEqual(empty_basis["nonrepresenting_subfamily_count"], 4)
        empty_edge = audits["empty_edge"]
        self.assertEqual(empty_edge["minimal_blockers"], [])
        self.assertEqual(empty_edge["nonrepresenting_subfamily_count"], 0)
        self.assertEqual(empty_edge["representing_subfamily_count"], 4)
        self.assertTrue(audits["infinite_domain_maximal_failures_are_cofinite_by_proof"])
        self.assertTrue(audits["all_transversals_need_not_be_finite_on_an_infinite_domain"])

    def test_05_exterior_extensions_maximum_size_and_sperner(self) -> None:
        result = self.primary
        self.assertEqual(result["exterior_extension_checks"], 40)
        self.assertEqual(result["exterior_rank_order_checks"], 320)
        self.assertEqual(result["blocker_candidate_checks"], 56)
        self.assertEqual(result["maximum_cardinality_checks"], 12)
        for row in result["model_rows"]:
            n = len(row["unified_universe"])
            self.assertLessEqual(len(row["minimal_blockers"]), row["sperner_bound"])
            self.assertEqual(row["maximum_nonrepresenting_cardinality"],
                             n - row["transversal_number"])
            self.assertTrue(row["all_arbitrary_nonrepresenting_subfamilies_generated_by_proof"])
            self.assertTrue(row["all_maximal_nonrepresenting_subfamilies_are_complements_by_proof"])
            blockers = row["minimal_blockers"]
            maxima = row["maximal_nonrepresenting_subfamilies"]
            self.assertEqual({tuple(x) for x in maxima},
                             {tuple(d for d in row["unified_universe"] if d not in blocker)
                              for blocker in blockers})

    def test_06_independent_stdlib_and_readonly_boundaries(self) -> None:
        self.assertEqual(self.primary, self.independent)
        self.assertEqual(main.canonical_sha256(self.primary),
                         readonly.canonical_sha256(self.independent))
        path = ROOT / "测试/只读分支01第040轮高斯非代表子族下降闭包验证.py"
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
        self.assertIn("one-element deletion minimality", source)
        main_source = (ROOT / "src/typeb/transport/branch01_gaussian_nonrepresenting_downset.py"
                       ).read_text(encoding="utf-8")
        self.assertIn("global proper-subset minimality", main_source)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_gaussian_nonrepresenting_downset",
                          "--audit-json"],
                prefix + [str(ROOT / "测试/只读分支01第040轮高斯非代表子族下降闭包验证.py"),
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
        self.assertEqual(payload["round"], 40)
        self.assertEqual(payload["claim_ids"], ["B01-T121", "B01-T122"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T121", "B01-T122"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND039_MODULE),
                         "798dfe4347c1f6266fcda6d645a48af6ffece3b2b4f6c810b3e3de199b5934c9")
        self.assertEqual(sha256(ROUND039_READONLY),
                         "d9c274890f669594b9e1f7184c50814bbbe7b9c0ed3b34e1317ab61ae39bcb73")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第040轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第041轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第040轮", branch_readme)
        self.assertIn("第040轮", outcomes)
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
