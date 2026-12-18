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
from typeb.transport import branch01_finite_dual_certificate as main

SPEC = importlib.util.spec_from_file_location(
    "readonly_r041", ROOT / "测试/只读分支01第041轮有限对偶证书验证.py")
readonly = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-finite-dual-certificate.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
THEOREM = ROOT / "文档/分支01/定理/有限上升集的规范对偶基与双侧证书判据.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-gaussian-nonrepresenting-downset.json"
ROUND040_MODULE = ROOT / "src/typeb/transport/branch01_gaussian_nonrepresenting_downset.py"
ROUND040_READONLY = ROOT / "测试/只读分支01第040轮高斯非代表子族下降闭包验证.py"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round041FiniteDualCertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primary = main.build_audit()
        cls.independent = readonly.build_audit()

    def test_01_arbitrary_ground_set_proof_and_scope(self) -> None:
        theorem = THEOREM.read_text(encoding="utf-8")
        for text in ("B01-T123", "B01-T124", "任意基集", "四条件等价",
                     "唯一的 inclusion-最小上升生成集", "唯一的 inclusion-最小下降生成集",
                     "对合性", "公共支撑", "私有边判据", "B01-T119", "B01-T121"):
            self.assertIn(text, theorem)
        self.assertIn("若 \\(\\varnothing\\in\\mathfrak B_0\\)", theorem)
        self.assertIn("原始表示无限并不自动构成反例", theorem)
        self.assertIn("不自动证明第038轮显式数值截断 \\(K_*\\) 已最优", theorem)
        self.assertIn("没有给出任意无限系数列的统一可判定算法", theorem)
        self.assertIn("没有解决原 ballot 字问题", theorem)

    def test_02_proof_construction_does_not_scan_targets(self) -> None:
        source = (ROOT / "src/typeb/transport/branch01_finite_dual_certificate.py"
                  ).read_text(encoding="utf-8")
        tree = ast.parse(source)
        function = next(node for node in tree.body
                        if isinstance(node, ast.FunctionDef)
                        and node.name == "canonical_upward_basis")
        self.assertNotIn("read_text", ast.dump(function))
        self.assertNotIn("open(", ast.dump(function))
        called = {node.func.id for node in ast.walk(function)
                  if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)}
        self.assertFalse(any(name.startswith("direct_") for name in called))
        self.assertNotIn("gaussian", " ".join(called).lower())
        self.assertIn('path.open("xb")', source)
        self.assertNotIn("--force", source)
        self.assertNotIn("solver", " ".join(called))
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertNotIn("open(", ast.dump(build))

    def test_03_exhaustive_presentations_involution_support_and_private_edges(self) -> None:
        result = self.primary["exhaustive_small_presentations"]
        self.assertEqual(result["presentation_count"], 65814)
        self.assertEqual(result["candidate_membership_checks"], 1050698)
        self.assertEqual(result["involution_checks"], 65814)
        self.assertEqual(result["common_support_checks"], 65814)
        self.assertEqual(result["blocker_private_checks"], 124295)
        self.assertEqual(result["inert_exterior_checks"], 667044)
        self.assertEqual(result["violation_count"], 0)
        self.assertEqual([row["presentation_count"] for row in result["universe_rows"]],
                         [2, 4, 16, 256, 65536])
        self.assertEqual(result["universe_rows"][-1]["candidate_membership_checks"],
                         1048576)
        self.assertEqual(result["universe_rows"][-1]["blocker_private_checks"],
                         123905)

    def test_04_abstract_example_and_generator_uniqueness(self) -> None:
        example = self.primary["abstract_example"]
        self.assertEqual(example["canonical_basis"], [[1, 2], [2, 3]])
        self.assertEqual(example["minimal_blockers"], [[2], [1, 3]])
        self.assertEqual(example["common_support"], [1, 2, 3])
        self.assertEqual(example["inert_vertices"], [4])
        self.assertTrue(example["round_trip_returns_canonical_basis"])
        self.assertEqual((example["representing_count"], example["nonrepresenting_count"]),
                         (6, 10))
        uniqueness = example["generator_uniqueness"]
        self.assertEqual(uniqueness["canonical_maxima"], [[1, 3, 4], [2, 4]])
        self.assertEqual(uniqueness["upward_generating_family_count"], 16)
        self.assertEqual(uniqueness["downward_generating_family_count"], 256)
        self.assertTrue(uniqueness["unique_inclusion_minimal_upward_generator"])
        self.assertTrue(uniqueness["unique_inclusion_minimal_downward_generator"])

    def test_05_degenerate_cases_and_infinite_sharpness_boundaries(self) -> None:
        cases = self.primary["degenerate_cases"]
        self.assertEqual(cases["empty_upward_basis"]["canonical_basis"], [])
        self.assertEqual(cases["empty_upward_basis"]["minimal_blockers"], [[]])
        self.assertEqual(cases["empty_upward_basis"]["canonical_maxima"], [[1, 2]])
        self.assertEqual(cases["empty_edge_basis"]["canonical_basis"], [[]])
        self.assertEqual(cases["empty_edge_basis"]["minimal_blockers"], [])
        self.assertEqual(cases["empty_edge_basis"]["canonical_maxima"], [])
        boundaries = self.primary["infinite_boundaries"]
        singletons = boundaries["singletons_on_natural_numbers"]
        self.assertTrue(singletons["every_member_contains_a_minimal_member"])
        self.assertFalse(singletons["minimal_basis_finite"])
        self.assertFalse(singletons["all_maximal_nonmembers_cofinite"])
        infinite_edge = boundaries["single_infinite_edge"]
        self.assertTrue(infinite_edge[
            "every_nonmember_contained_in_a_maximal_nonmember"])
        self.assertTrue(infinite_edge["all_maximal_nonmembers_cofinite"])
        self.assertFalse(infinite_edge["maximal_nonmembers_finite"])
        tail = boundaries["tail_hypergraph"]
        self.assertFalse(tail["every_member_contains_a_minimal_member"])
        self.assertFalse(tail["every_nonmember_contained_in_a_maximal_nonmember"])
        self.assertTrue(boundaries[
            "infinite_raw_presentation_can_still_normalize_finitely"])
        self.assertFalse(boundaries["arbitrary_infinite_sequence_decidability_claimed"])

    def test_06_independent_stdlib_and_readonly_boundaries(self) -> None:
        self.assertEqual(self.primary, self.independent)
        self.assertEqual(main.canonical_sha256(self.primary),
                         readonly.canonical_sha256(self.independent))
        path = ROOT / "测试/只读分支01第041轮有限对偶证书验证.py"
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
        self.assertNotIn("--force", source)
        self.assertIn("one-element deletion minimality", source)
        self.assertIn("Incremental antichain normalization", source)
        main_source = (ROOT / "src/typeb/transport/branch01_finite_dual_certificate.py"
                       ).read_text(encoding="utf-8")
        self.assertIn("global proper-subset minimality", main_source)
        self.assertIn("without changing raw coverage", main_source)

    def test_07_four_way_cli_and_optional_witness_replay(self) -> None:
        environment = dict(os.environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for optimize in (False, True):
            prefix = [sys.executable] + (["-O"] if optimize else [])
            commands = [
                prefix + ["-m", "typeb.transport.branch01_finite_dual_certificate",
                          "--audit-json"],
                prefix + [str(ROOT / "测试/只读分支01第041轮有限对偶证书验证.py"),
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
        self.assertEqual(payload["round"], 41)
        self.assertEqual(payload["claim_ids"], ["B01-T123", "B01-T124"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T123", "B01-T124"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND040_MODULE),
                         "148bb5b5e6a310aba854066031c877372ea25112fcb6b13f70111e1d58c94999")
        self.assertEqual(sha256(ROUND040_READONLY),
                         "7944cd56fe7b9772cc20c145b86399dbec0f538b72be9be1420674d1863c6409")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self) -> None:
        record_path = ROOT / "思维过程/分支01/第041轮-2026-12-13.md"
        record = record_path.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第042轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        self.assertIn("第041轮", branch_readme)
        self.assertIn("第041轮", outcomes)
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
