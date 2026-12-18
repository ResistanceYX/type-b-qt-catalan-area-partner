from __future__ import annotations

import ast
import hashlib
import inspect
import json
import os
import re
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

from typeb.transport import branch01_approximate_visible_hierarchy as main

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "测试"))
import importlib.util
spec = importlib.util.spec_from_file_location(
    "readonly_round061", ROOT / "测试/只读分支01第061轮近似可见层级验证.py")
readonly = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-approximate-visible-hierarchy.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-secondary-visible-cluster.json"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的近似最优可见层级.md"
RECORD = ROOT / "思维过程/分支01/第061轮-2026-12-14.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
ROUND060_MODULE = ROOT / "src/typeb/transport/branch01_secondary_visible_cluster.py"
ROUND060_READONLY = ROOT / "测试/只读分支01第060轮可见聚点验证.py"
ROUND060_THEOREM = ROOT / "文档/分支01/定理/横超射线值的可见聚点集与有限实现.md"
ROUND060_RECORD = ROOT / "思维过程/分支01/第060轮-2026-12-14.md"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round061ApproximateVisibleHierarchyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = main.build_audit()
        cls.independent = readonly.build_audit()

    def test_01_general_theorems_and_scope(self):
        text = THEOREM.read_text(encoding="utf-8")
        for phrase in (
            "B01-T163", "B01-T164", "任意非空基集", "扩展实值非负权重",
            "\\limsup_\\alpha\\varepsilon_\\alpha\\le L",
            "\\mathfrak V_L=\\mathfrak M_*(L)",
            "\\mathfrak V_0=\\mathfrak M_*(0)=\\mathfrak M_*",
            "t_\\alpha(v(S_\\alpha)-\\eta)\\to0",
            "普通常值序列", "公共极限", "非空紧致",
            "\\mathfrak V\\subsetneq\\mathfrak V_0\\subsetneq\\mathfrak V_1",
            "相对gap趋于零即可保证聚点属于二级最优集",
            "除以\\(t\\)会抹去有界但非零的基准成本超额",
            "2^{-(N+2)}<1-E_B(t)\\le2^{-(N+1)}",
            "不声称相对误差情形的完整聚点分类",
        ):
            self.assertIn(phrase, text)
        law = self.primary["approximate_visible_hierarchy_law"]
        self.assertTrue(law["arbitrary_nonnegative_real_level"])
        self.assertTrue(law["every_point_realized_by_an_ordinary_constant_sequence"])
        self.assertTrue(law["zero_level_weighted_direction_residual_converges_to_zero"])
        self.assertFalse(law["metrizability_required"])
        self.assertFalse(self.primary["scope"][
            "complete_relative_error_cluster_classification"])

    def test_02_main_construction_is_proof_derived_and_target_independent(self):
        source = inspect.getsource(main)
        self.assertNotIn("--force", source)
        self.assertNotIn("subprocess", source)
        construction = "".join(inspect.getsource(obj) for obj in (
            main.build_audit, main.finite_approximation_audit,
            main.infinite_approximation_audit, main.witness_payload,
        ))
        for forbidden in ("read_text", "read_bytes", "open("):
            self.assertNotIn(forbidden, construction)
        tree = ast.parse(source)
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                imported.add(node.module or "")
        self.assertFalse(any("solver" in name.lower() for name in imported))
        self.assertTrue(self.primary["relative_gap_boundary_law"][
            "round060_two_arm_model_reused_without_modification"])

    def test_03_exhaustive_finite_approximation_audit(self):
        finite = self.primary["finite_approximation_audit"]
        expected = {
            "system_count": 93978,
            "subset_cost_evaluation_count": 749124,
            "transversal_total": 270405,
            "late_value_check_count": 187956,
            "late_gap_identity_check_count": 270405,
            "late_exact_activation_check_count": 540810,
            "constant_sequence_level_check_count": 1081620,
            "secondary_optimal_total": 106723,
            "relative_gap_outside_secondary_total": 30179,
            "strict_zero_one_system_count": 13121,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(finite[key], value, key)
        self.assertEqual(finite["system_count_by_universe_size"],
                         {"1": 18, "2": 648, "3": 93312})
        self.assertEqual(finite["level_transversal_total"],
                         {"0": 106723, "1/2": 106723, "1": 121698, "2": 135705})
        self.assertFalse(finite["finite_results_exported_to_infinite_models"])

    def test_04_exact_phase_gaps_and_vanishing_bounds(self):
        for time, defect, residual in (
            (Fraction(0), Fraction(1, 4), Fraction(3, 4)),
            (Fraction(3), Fraction(3, 4), Fraction(1, 4)),
            (Fraction(7), Fraction(85, 96), Fraction(11, 96)),
            (Fraction(24), Fraction(31, 32), Fraction(1, 32)),
        ):
            row = main.phase_gap_certificate(time)
            self.assertEqual(Fraction(row["pair_defect_value"]), defect)
            self.assertEqual(Fraction(row["hidden_secondary_gap"]), residual)
            self.assertEqual(Fraction(row["augmented_gap"]), residual + 1)
            self.assertTrue(row["geometric_tail_certificate_replayed"])
        bound = main.vanishing_bound_certificate(Fraction(1, 16))
        self.assertEqual(bound["phase"], 3)
        self.assertEqual(Fraction(bound["start_time"]), 12)
        self.assertEqual(Fraction(bound["uniform_residual_upper_bound"]), Fraction(1, 16))
        self.assertLessEqual(main.secondary_gap(12), Fraction(1, 16))
        self.assertGreater(main.secondary_gap(7), Fraction(1, 16))
        infinite = self.primary["infinite_approximation_audit"]
        self.assertEqual(infinite["phase_gap_certificate_count"], 13)
        self.assertEqual(infinite["initial_phase_certificate_count"], 5)
        self.assertEqual(infinite["noninitial_residual_band_count"], 8)
        self.assertEqual(infinite["vanishing_sample_check_count"], 20)


    def test_05_model_gap_and_strict_hierarchy(self):
        row = main.model_gap_certificate(Fraction(2), Fraction(3), Fraction(7))
        self.assertEqual(Fraction(row["global_value"]), Fraction(2293, 96))
        self.assertEqual(Fraction(row["hidden_gap"]), Fraction(11, 96))
        self.assertEqual(Fraction(row["augmented_gap"]), Fraction(107, 96))
        self.assertFalse(row["augmented_point_in_secondary_optimal_set"])
        self.assertTrue(row["augmented_point_in_level_one"])
        for hierarchy in self.primary["infinite_approximation_audit"][
                "strict_hierarchy_certificates"]:
            self.assertEqual(hierarchy["exact_visible_set"], ["R_B"])
            self.assertEqual(hierarchy["zero_approximate_visible_set"], ["R_A", "R_B"])
            self.assertTrue(hierarchy["exact_visible_strictly_smaller_than_zero_level"])
            self.assertTrue(hierarchy["zero_level_strictly_smaller_than_level_one"])
            self.assertTrue(hierarchy["exact_nets_have_common_limit"])
            self.assertFalse(hierarchy["zero_level_approximate_nets_have_common_limit"])
            self.assertTrue(hierarchy[
                "relative_gap_alone_does_not_force_secondary_optimality"])
        self.assertEqual(self.primary["violation_count"], 0)

    def test_06_independent_standard_library_boundary(self):
        self.assertEqual(self.primary, self.independent)
        source = (ROOT / "测试/只读分支01第061轮近似可见层级验证.py").read_text(
            encoding="utf-8")
        tree = ast.parse(source)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                self.assertTrue(all(not alias.name.startswith("typeb")
                                    for alias in node.names))
            elif isinstance(node, ast.ImportFrom):
                self.assertFalse((node.module or "").startswith("typeb"))
        construction = "".join(inspect.getsource(obj) for obj in (
            readonly.build_audit, readonly.finite_approximation_audit,
            readonly.infinite_approximation_audit,
        ))
        for forbidden in ("read_text", "read_bytes", "open(", "WITNESS"):
            self.assertNotIn(forbidden, construction)
        self.assertNotIn("write-witness", source)

    def test_07_four_way_cli_and_optional_witness_replay(self):
        environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH="src")
        commands = (
            [sys.executable, "-m", "typeb.transport.branch01_approximate_visible_hierarchy",
             "--audit-json"],
            [sys.executable, "-O", "-m",
             "typeb.transport.branch01_approximate_visible_hierarchy", "--audit-json"],
            [sys.executable, str(ROOT / "测试/只读分支01第061轮近似可见层级验证.py"),
             "--audit-json"],
            [sys.executable, "-O", str(ROOT / "测试/只读分支01第061轮近似可见层级验证.py"),
             "--audit-json"],
        )
        outputs = []
        for command in commands:
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True, text=True)
            outputs.append(json.loads(completed.stdout)["result"])
        self.assertTrue(all(result == self.primary for result in outputs))
        if WITNESS.exists():
            self.assertEqual(main.verify_witness()["status"], "verified")
            self.assertEqual(readonly.verify_witness()["status"], "verified")

    def test_08_unique_witness_registry_and_frozen_predecessor(self):
        frozen = {
            ROUND060_MODULE: "f368b445650a4014bc50b27daa6587841c673d16a786e572549371f399e493bf",
            ROUND060_READONLY: "0c056edef70e585b6f3453929f3e7db4226ea409737e0b7c475f1ee252366970",
            ROUND060_THEOREM: "7de03da89b4c01c3bb9d5a7645038917791837322a4bbeb45bff697759e2ac53",
            ROUND060_RECORD: "0d247f767376e3de035fa00a388d0a63e7f21ab3cabf8f24608c76b51e6cbaef",
        }
        for path, expected in frozen.items():
            self.assertEqual(sha256(path), expected)
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        if not WITNESS.exists():
            self.skipTest("pre-witness run: frozen predecessor checks passed")
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 61)
        self.assertEqual(payload["claim_ids"], ["B01-T163", "B01-T164"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T163", "B01-T164"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_09_records_links_and_no_git_boundary(self):
        record = RECORD.read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        branch_readme = (ROOT / "分支01/README.md").read_text(encoding="utf-8")
        outcomes = (ROOT / "分支01/成果.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第062轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)
        if WITNESS.exists():
            self.assertIn("第061轮", branch_readme)
            self.assertIn("第061轮", outcomes)
            self.assertIn("第061轮", reproduction)
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        for path in (THEOREM, RECORD, ROOT / "分支01/README.md",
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
