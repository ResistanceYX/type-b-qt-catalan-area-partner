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
from typeb.transport import branch01_gaussian_minimal_transversal as main

SPEC = importlib.util.spec_from_file_location(
    "readonly_r037", ROOT / "测试/只读分支01第037轮高斯极小横超验证.py")
readonly = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(readonly)

WITNESS = ROOT / "见证/运输/branch01-gaussian-minimal-transversal.json"
REGISTRY = ROOT / "分支01/主张登记.yaml"
THEOREM = ROOT / "文档/分支01/定理/高斯达到者横超与有限极小代表族.md"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-gaussian-earliest-attainer.json"
ROUND036_MODULE = ROOT / "src/typeb/transport/branch01_gaussian_earliest_attainer.py"
ROUND036_READONLY = ROOT / "测试/只读分支01第036轮高斯最早达到者验证.py"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round037MinimalTransversalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primary = main.build_model_audit()
        cls.independent = readonly.build_model_audit()

    def test_01_unique_witness_registry_and_predecessor(self) -> None:
        self.assertTrue(WITNESS.is_file())
        payload = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(payload["round"], 37)
        self.assertEqual(payload["claim_ids"], ["B01-T114", "B01-T115", "B01-T116"])
        self.assertEqual(payload["previous_round_witness_sha256"], sha256(PREVIOUS_WITNESS))
        self.assertIsNone(payload["previous_round_commit"])
        self.assertEqual(payload["result"], self.primary)
        self.assertIn("through_round: 120", REGISTRY.read_text(encoding="utf-8"))
        self.assertIn("claim_count: 281", REGISTRY.read_text(encoding="utf-8"))
        registry = REGISTRY.read_text(encoding="utf-8")
        for claim in ("B01-T114", "B01-T115", "B01-T116"):
            self.assertEqual(registry.count("id: " + claim + "\n"), 1)
        self.assertEqual(sha256(ROUND036_MODULE),
                         "d9d84a55074b7dc2418fd47783778856e33d2be9077d9d9e9fa22da908be4708")
        self.assertEqual(sha256(ROUND036_READONLY),
                         "80caea788975c54d5b3860224b7c98d5258d8d061544b3b7e5e257fe538278fc")
        self.assertEqual(sha256(PREVIOUS_WITNESS), main.PREVIOUS_ROUND_WITNESS_SHA256)
        with self.assertRaises(main.VerificationError):
            main.write_unique_witness(WITNESS)

    def test_02_proof_derived_certificates_and_bounds(self) -> None:
        certificates = self.primary["model_certificates"]
        self.assertEqual(len(certificates), 10)
        for certificate in certificates:
            model = certificate["model"]
            expected = 4 if model in ("delayed_attainer", "single_negative",
                                      "transient_terminal_tie") else 2
            self.assertEqual(certificate["terminal_purity_start"], expected)
            self.assertTrue(certificate["bounds_are_proof_derived_not_scan_fitted"])
            self.assertTrue(certificate[
                "uses_rational_product_lower_bound_not_exact_infinite_product"])
            for layer in certificate["layers"]:
                self.assertGreaterEqual(layer["layer_tail_start"],
                                        layer["minimal_family_cutoff"])
                self.assertIn(layer["earliest_terminal_type"], layer["universe_types"])
        positive = next(x for x in certificates if x["q"] == 2 and x["model"] == "positive")
        self.assertIn("infinite terminal set", positive["terminal_type_rule"])
        self.assertTrue(positive[
            "unscanned_positive_layers_are_empty_because_type_1_is_indispensable"])
        self.assertEqual(main.terminal_type_limit(2, -2), 3)
        self.assertEqual(main.terminal_purity_start(-2, 2, {1: 4}), 4)
        self.assertEqual(main.minimal_family_cutoff(4, 2), 4)
        self.assertEqual(main.layer_tail_start(4, {2: 2}, 4), 4)

    def test_03_rank_attainers_and_terminal_purification(self) -> None:
        result = self.primary
        self.assertEqual(result["direct_rank_checks"], 80)
        self.assertEqual(result["direct_attainer_checks"], 80)
        self.assertEqual(result["terminal_purity_checks"], 62)
        self.assertEqual(len(result["rank_replays"]), 80)
        for row in result["rank_replays"]:
            self.assertEqual(row["certified_rank"], row["direct_rank"])
            self.assertEqual(bool(row["nonbaseline_attainers"]),
                             row["certified_rank"] > row["m"])
        self.assertEqual(result["selected_subfamily_rank_checks"], 96)

    def test_04_transient_terminal_tie_is_not_erased(self) -> None:
        rows = self.primary["transient_terminal_tie_replays"]
        self.assertEqual(rows, [{
            "q": 2, "coefficients": {"1": "1/5", "2": "1"},
            "offsets": {"1": -3, "2": -2}, "exact_onsets": {"1": 4, "2": 2},
            "terminal_attainers_at_3": [1, 2], "terminal_attainers_at_4": [2],
            "purity_start": 4}])
        self.assertEqual(self.primary[
            "nonmaximal_offset_terminal_attainers_in_audit"], 1)
        self.assertEqual(main.final_offset(2, 1, "transient_terminal_tie"), -3)
        self.assertEqual(main.exact_onset(2, 1, "transient_terminal_tie"), 4)
        self.assertEqual(main.direct_attainers_audit(2, 3, "transient_terminal_tie"), (1, 2))
        self.assertEqual(main.direct_attainers_audit(2, 4, "transient_terminal_tie"), (2,))

    def test_05_finite_layers_and_global_minimal_families(self) -> None:
        self.assertEqual(len(self.primary["layer_replays"]), 12)
        self.assertEqual(len(self.primary["global_minimal_replays"]), 10)
        for row in self.primary["layer_replays"]:
            self.assertTrue(row["minimize_before_filtering_by_b"])
            self.assertTrue(row["selected_least_terminal_type_b"])
        for row in self.primary["global_minimal_replays"]:
            families = {tuple(x) for x in row[
                "all_inclusion_minimal_representing_subfamilies"]}
            expected = {(1,), (2,)} if row["model"] == "tied_substitutes" else None
            if expected is not None:
                self.assertEqual(families, expected)
            else:
                self.assertEqual(len(families), 1)
        tied = [row for row in self.primary["layer_replays"]
                if row["q"] == 2 and row["model"] == "tied_substitutes"]
        self.assertEqual([row["earliest_terminal_type"] for row in tied], [1, 2])
        self.assertTrue(all(row["all_admissible_minimal_transversals"] == [[1], [2]]
                            for row in tied))

    def test_06_private_orders_and_deletion_failures(self) -> None:
        self.assertEqual(self.primary["private_order_checks"], 12)
        self.assertEqual(self.primary["deletion_failure_checks"], 12)
        for row in self.primary["global_minimal_replays"]:
            q, model = row["q"], row["model"]
            certificate = main.model_certificate(q, model)
            tails = {layer["earliest_terminal_type"]: layer["layer_tail_start"]
                     for layer in certificate["layers"]}
            for family_list in row["all_inclusion_minimal_representing_subfamilies"]:
                family = tuple(family_list)
                terminal = {d for d in family if main.final_offset(q, d, model)
                            == certificate["offset"]}
                tail = tails[min(terminal)]
                private = main.direct_private_orders_audit(q, model, family, tail)
                self.assertTrue(all(private.values()))

    def test_07_abstract_infinite_minimal_transversal_boundary(self) -> None:
        audit = self.primary["abstract_infinite_minimal_transversal_audit"]
        self.assertEqual(audit["checked_orders"], list(range(2, 9)))
        self.assertTrue(audit["global_infinitude_and_minimality_proved_in_theorem"])
        self.assertTrue(audit["finite_window_is_not_a_global_nonexistence_proof"])
        for row in audit["rows"]:
            m = row["m"]
            self.assertEqual(row["full_attainers"], [1, m])
            self.assertEqual(row["infinite_subfamily_rank"], 2 * m)
            self.assertEqual(row["rank_after_deleting_m"], m)
            self.assertEqual(row["singleton_prefix_rank"], 2 * m)
        self.assertFalse(self.primary["scope"][
            "abstract_fixed_prefix_implies_finite_minimal_transversals"])

    def test_08_primary_independent_and_cli_replay(self) -> None:
        self.assertEqual(self.primary, self.independent)
        self.assertEqual(main.canonical_sha256(self.primary),
                         readonly.canonical_sha256(self.independent))
        environment = dict(__import__("os").environ)
        environment["PYTHONPATH"] = str(ROOT / "src")
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_gaussian_minimal_transversal",
             "--audit-json"],
            [sys.executable, str(ROOT / "测试/只读分支01第037轮高斯极小横超验证.py"),
             "--audit-json"],
        ]
        payloads = []
        for command in commands:
            completed = subprocess.run(command, cwd=ROOT, env=environment,
                                       check=True, capture_output=True, text=True)
            payloads.append(json.loads(completed.stdout))
        self.assertEqual(payloads[0]["result"], payloads[1]["result"])
        self.assertEqual(payloads[0]["result"], self.primary)

    def test_09_ast_safety_and_readonly_boundaries(self) -> None:
        main_path = ROOT / "src/typeb/transport/branch01_gaussian_minimal_transversal.py"
        readonly_path = ROOT / "测试/只读分支01第037轮高斯极小横超验证.py"
        main_source = main_path.read_text(encoding="utf-8")
        readonly_source = readonly_path.read_text(encoding="utf-8")
        main_tree = ast.parse(main_source)
        readonly_tree = ast.parse(readonly_source)
        self.assertIsNotNone(main_tree)
        self.assertIsNotNone(readonly_tree)
        for node in main_tree.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name in {
                    "terminal_type_limit", "terminal_purity_start",
                    "minimal_family_cutoff", "layer_tail_start", "model_certificate"}:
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
        self.assertIn("算法顺序不可交换", theorem)
        self.assertIn("A_1=\\frac15", theorem)
        self.assertIn("无限 inclusion-极小代表子族", theorem)
        record = (ROOT / "思维过程/分支01/第037轮-2026-12-13.md").read_text(encoding="utf-8")
        reproduction = (ROOT / "分支01/复现.md").read_text(encoding="utf-8")
        self.assertIn("NO_GIT_METADATA: local commit not performed", record)
        self.assertIn("不自动开始第038轮", record)
        self.assertIn("不集中执行全仓测试", reproduction)


if __name__ == "__main__":
    unittest.main()
