from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from typeb.transport import branch01_gaussian_terminal_anchor as main

SPEC = importlib.util.spec_from_file_location(
    "readonly_r038", ROOT / "测试/只读分支01第038轮高斯终端锚定验证.py")
readonly = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-gaussian-terminal-anchor.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
THEOREM = ROOT / "文档/分支01/定理/高斯终端锚定与统一有限横超核.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-gaussian-minimal-transversal.json"
ROUND037_MODULE = ROOT / "src/typeb/transport/branch01_gaussian_minimal_transversal.py"
ROUND037_READONLY = ROOT / "测试/只读分支01第037轮高斯极小横超验证.py"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Branch01Round038TerminalAnchorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primary = main.build_model_audit()
        cls.independent = readonly.build_model_audit()

    def test_01_unique_witness_registry_and_frozen_predecessor(self) -> None:
        self.assertTrue(WITNESS.is_file())
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 38)
        self.assertEqual(payload["claim_ids"], ["B01-T117", "B01-T118"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        registry = REGISTRY.read_text(encoding="utf-8")
        self.assertIn("through_round: 120", registry)
        self.assertIn("claim_count: 281", registry)
        for claim in ("B01-T117", "B01-T118"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND037_MODULE),
                         "9f5151452a7aced2e5a16f073c03739b1193233627e223ca5ef4f5f0be34a08b")
        self.assertEqual(sha256(ROUND037_READONLY),
                         "3c4d9997dfc87d365e4ee679a1ef64a80f829a13685a5d56fb58548722e14432")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_02_proof_derived_anchor_universe_and_tail_bounds(self) -> None:
        certificates = self.primary["model_certificates"]
        self.assertEqual(len(certificates), 12)
        for certificate in certificates:
            anchors = certificate["terminal_anchor_types"]
            universe = certificate["unified_universe"]
            self.assertTrue(anchors)
            self.assertTrue(set(anchors) <= set(universe))
            self.assertGreaterEqual(certificate["unified_tail_start"],
                                    certificate["unified_universe_cutoff"])
            self.assertTrue(certificate["bounds_are_proof_derived_not_scan_fitted"])
        q2 = main.model_certificate(2, "positive")
        q3 = main.model_certificate(3, "positive")
        self.assertEqual(q2["terminal_anchor_types"], [1])
        self.assertEqual(q3["terminal_anchor_types"], [1, 2])
        infinite = main.model_certificate(2, "infinite_tied_terminal")
        self.assertEqual(infinite["terminal_anchor_types"], [1, 2])
        self.assertEqual(infinite["unified_universe_cutoff"], 2)
        self.assertEqual(infinite["unified_tail_start"], 2)
        self.assertEqual(main.terminal_anchor_types(2, {1: 1, 2: 2}), (1, 2))
        self.assertEqual(main.unified_universe_cutoff(2, {1: 1, 2: 2}), 2)
        self.assertEqual(main.unified_tail_start(4, {2: 2}), 4)

    def test_03_rank_attainers_purity_and_tail_closure(self) -> None:
        result = self.primary
        self.assertEqual(result["direct_rank_checks"], 96)
        self.assertEqual(result["direct_attainer_checks"], 96)
        self.assertEqual(result["terminal_purity_checks"], 76)
        self.assertEqual(result["terminal_tail_checks"], 111)
        self.assertEqual(len(result["rank_replays"]), 96)
        for row in result["rank_replays"]:
            self.assertEqual(row["certified_rank"], row["direct_rank"])
            self.assertEqual(bool(row["nonbaseline_attainers"]),
                             row["certified_rank"] > row["m"])
            if row["model"] == "infinite_tied_terminal":
                self.assertEqual(row["direct_rank"], 2 * row["m"] - 1)

    def test_04_single_unified_kernel_and_sperner_antichain(self) -> None:
        rows = self.primary["unified_finite_kernel_replays"]
        self.assertEqual(len(rows), 12)
        total = 0
        for row in rows:
            families = {tuple(x) for x in row[
                "all_inclusion_minimal_representing_subfamilies"]}
            total += len(families)
            self.assertLessEqual(len(families), row["sperner_bound"])
            self.assertTrue(row["antichain_verified"])
            self.assertLessEqual(row["nonempty_layer_count"],
                                 len(row["terminal_anchors"]))
            for family in families:
                self.assertTrue(set(family) <= set(row["unified_universe"]))
                self.assertTrue(set(family) & set(row["terminal_anchors"]))
        self.assertEqual(total, 17)
        self.assertEqual(self.primary["selected_subfamily_rank_checks"], 136)
        self.assertEqual(self.primary["terminal_anchor_checks"], 29)
        self.assertEqual(self.primary["unified_hitting_set_checks"], 3)

    def test_05_cross_round_erratum_is_isolated_and_preserved(self) -> None:
        result = self.primary
        self.assertEqual(result["cross_round_global_checks"], 10)
        self.assertEqual(result["cross_round_global_matches"], 9)
        self.assertEqual(result["cross_round_layer_checks"], 12)
        self.assertEqual(len(result["round037_model_specific_errata"]), 1)
        erratum = result["round037_model_specific_errata"][0]
        self.assertEqual((erratum["q"], erratum["model"]), (3, "positive"))
        self.assertEqual(erratum["round037_global_output"], [[1]])
        self.assertEqual(erratum["complete_global_output"], [[1], [2]])
        self.assertEqual(erratum["missing_least_terminal_layer"], 2)
        self.assertEqual(erratum["correct_common_indispensable_types"], [])
        self.assertFalse(erratum["general_layering_theorem_affected"])
        self.assertFalse(erratum["round037_witness_overwritten"])
        row = next(x for x in result["unified_finite_kernel_replays"]
                   if x["q"] == 3 and x["model"] == "positive")
        self.assertEqual(row["all_inclusion_minimal_representing_subfamilies"],
                         [[1], [2]])
        self.assertFalse(row["matches_round037_global_classification"])
        self.assertFalse(self.primary["scope"][
            "round037_fixed_layer_seed_table_is_complete_for_all_audit_models"])
        self.assertTrue(self.primary["scope"][
            "round037_general_layering_theorem_remains_valid"])

    def test_06_private_orders_deletion_failures_and_antichain(self) -> None:
        self.assertEqual(self.primary["private_order_checks"], 17)
        self.assertEqual(self.primary["deletion_failure_checks"], 17)
        self.assertEqual(self.primary["antichain_checks"], 5)
        for row in self.primary["unified_finite_kernel_replays"]:
            for family_list in row["all_inclusion_minimal_representing_subfamilies"]:
                family = tuple(family_list)
                private = main.direct_private_orders_audit(
                    row["q"], row["model"], family, row["unified_tail_start"])
                self.assertTrue(all(private.values()))

    def test_07_infinite_terminal_types_with_finite_minimal_classification(self) -> None:
        rows = self.primary["infinite_terminal_type_replays"]
        self.assertEqual(len(rows), 2)
        for row in rows:
            self.assertTrue(all(value == -1 for value in
                                row["checked_terminal_offsets"].values()))
            self.assertEqual(row["integer_audit_exact_onsets"],
                             {str(d): d for d in range(1, 9)})
            self.assertTrue(row["late_integer_onsets_are_not_a_real_q_theorem"])
            self.assertEqual(row["all_minimal_families"], [[1], [2]])
            self.assertIsNone(row["common_indispensable_type"])
            self.assertTrue(row["finite_window_is_not_the_finitude_proof"])
        self.assertFalse(self.primary["scope"][
            "infinite_terminal_types_imply_infinitely_many_minimal_families"])
        theorem = THEOREM.read_text(encoding="utf-8")
        self.assertIn("不能只用“正最终高度”", theorem)
        self.assertIn("精确高斯比值直接证明", theorem)

    def test_08_primary_independent_and_cli_replay(self) -> None:
        self.assertEqual(self.primary, self.independent)
        self.assertEqual(main.canonical_sha256(self.primary),
                         readonly.canonical_sha256(self.independent))
        environment = dict(__import__("os").environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_terminal_anchor",
             "--audit-json"],
            [sys.executable, str(ROOT / "测试/只读分支01第038轮高斯终端锚定验证.py"),
             "--audit-json"],
        ]
        payloads = []
        for command in commands:
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True, text=True)
            payloads.append(json.loads(completed.stdout))
        self.assertEqual(payloads[0]["result"], payloads[1]["result"])
        self.assertEqual(payloads[0]["result"], self.primary)
        if WITNESS.exists():
            self.assertEqual(main.verify_witness()["status"], "verified")
            self.assertEqual(readonly.verify_witness()["status"], "verified")

    def test_09_ast_safety_readonly_boundaries_and_records(self) -> None:
        main_path = ROOT / "src/typeb/transport/branch01_gaussian_terminal_anchor.py"
        readonly_path = ROOT / "测试/只读分支01第038轮高斯终端锚定验证.py"
        main_source = main_path.read_text(encoding="utf-8")
        readonly_source = readonly_path.read_text(encoding="utf-8")
        main_tree = ast.parse(main_source)
        readonly_tree = ast.parse(readonly_source)
        for node in main_tree.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name in {
                    "terminal_anchor_types", "unified_universe_cutoff",
                    "unified_tail_start", "model_certificate"}:
                called = {part.func.id for part in ast.walk(node)
                          if isinstance(part, ast.Call) and isinstance(part.func, ast.Name)}
                self.assertTrue(not any(name.startswith("direct_") for name in called),
                                (node.name, called))
        independent_imports = set()
        for node in readonly_tree.body:
            if isinstance(node, ast.Import):
                independent_imports.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                independent_imports.add(node.module)
        self.assertFalse(any(name.startswith("typeb") for name in independent_imports))
        build = next(node for node in readonly_tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_model_audit")
        self.assertNotIn("read_text", ast.dump(build))
        self.assertIn('path.open("xb")', main_source)
        self.assertNotIn("--force", main_source)
        self.assertNotIn("--force", readonly_source)
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        theorem = THEOREM.read_text(encoding="utf-8")
        self.assertIn("模型特定勘误", theorem)
        self.assertIn("不否定 B01-T114—B01-T116", theorem)
        record = (ROOT / "思维过程/分支01/第038轮-2026-12-13.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第039轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)


if __name__ == "__main__":
    unittest.main()
