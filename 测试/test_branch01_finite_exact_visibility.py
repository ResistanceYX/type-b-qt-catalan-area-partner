from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import unittest

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from typeb.transport import branch01_finite_exact_visibility as subject

INDEPENDENT = ROOT / "测试/只读分支01第071轮有限精确可见性验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的有限精确可见性.md"
RECORD = ROOT / "思维过程/分支01/第071轮-2026-12-14.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
OWN_CLAIM_IDS = {"B01-T182", "B01-T183"}


def load_independent():
    spec = importlib.util.spec_from_file_location("round071_readonly", INDEPENDENT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class FiniteExactVisibilityTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = subject.audit_payload()
        cls.result = cls.payload["result"]

    def test_general_finite_law(self):
        law = self.result["general_finite_law"]
        self.assertEqual(law["eta_formula"], "eta=min_R v(R)")
        self.assertEqual(law["gamma_formula"], "gamma=min{w(R):v(R)=eta}")
        self.assertEqual(law["exact_visible_formula"], "V_exact=M_*")
        self.assertEqual(law["time_relative_formula"], "V_time={R:v(R)=eta}")
        self.assertEqual(law["left_germ_formula"], "A_{L-}={R:tau(R)<L}")
        self.assertTrue(law["finite_transversal_family"])
        self.assertTrue(law["zero_value_ratio_excluded"])
        self.assertFalse(law["arbitrary_infinite_input_algorithm_claimed"])
        self.assertFalse(law["reads_saved_target"])
        self.assertFalse(law["calls_solver"])
        self.assertEqual(self.result["direct_previous_round"], 70)
        self.assertTrue(self.result["no_formal_round_66_objects"])
        self.assertFalse(self.result["next_round_authorized"])

    def test_main_construction_boundaries(self):
        source = Path(subject.__file__).read_text(encoding="utf-8")
        tree = ast.parse(source)
        imports = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imports.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                imports.add(node.module or "")
        self.assertFalse(imports & {"numpy", "scipy", "requests", "z3"})
        self.assertNotIn("--force", source)
        self.assertEqual(source.count('path.open("xb")'), 1)
        build = next(node for node in tree.body
                     if isinstance(node, ast.FunctionDef) and node.name == "build_audit")
        called = {node.func.attr if isinstance(node.func, ast.Attribute) else
                  getattr(node.func, "id", "")
                  for node in ast.walk(build) if isinstance(node, ast.Call)}
        self.assertFalse(called & {"read_text", "read_bytes", "open"})
        witness = self.payload["witness"]
        self.assertEqual(witness["schema"], subject.WITNESS_SCHEMA)
        self.assertEqual(witness["claim_ids"], ["B01-T182", "B01-T183"])
        self.assertTrue(witness["boundaries"]["unique_witness_written_once"])
        self.assertTrue(witness["boundaries"]["finite_target_audit_separately_named"])
        self.assertFalse(witness["boundaries"]["next_round_authorized"])

    def test_exact_crossing_partition(self):
        result = subject.analyze_finite_model(subject.example_model("crossing"))
        self.assertEqual(result["eta"], "1")
        self.assertEqual(result["gamma"], "3")
        self.assertEqual(result["late"]["strictly_after"], "3")
        self.assertEqual(result["late"]["integer_start"], 4)
        self.assertEqual(result["visibility"]["exact_indices"], [1])
        self.assertEqual(result["visibility"]["time_relative_indices"], [1])
        knots = result["envelope"]["knots"]
        self.assertEqual([row["time"] for row in knots], ["0", "3"])
        self.assertEqual([row["value"] for row in knots], ["0", "6"])
        self.assertEqual(knots[1]["minimizer_indices"], [0, 1])
        intervals = result["envelope"]["intervals"]
        self.assertEqual([(row["weight"], row["direction"]) for row in intervals],
                         [("0", "2"), ("3", "1")])
        for time, expected in ((Fraction(1), Fraction(2)),
                               (Fraction(3), Fraction(6)),
                               (Fraction(9), Fraction(12))):
            optimum, active = subject.active_at(
                subject.transversal_costs(2, ((Fraction(0), Fraction(2)),
                                               (Fraction(3), Fraction(1))), (3,)), time)
            self.assertEqual(optimum, expected)
            if time > 3:
                self.assertEqual(active, (1,))

    def test_visibility_thresholds_and_left_jumps(self):
        hidden = subject.analyze_finite_model(subject.example_model("hidden_positive_slope"))
        self.assertEqual(hidden["visibility"]["exact_indices"], [0])
        self.assertEqual(hidden["visibility"]["time_relative_indices"], [0, 1])
        self.assertEqual(hidden["visibility"]["value_relative_indices"], [0, 1])
        self.assertEqual(hidden["thresholds"], ["0", "1", "infinity"])
        self.assertEqual([row["threshold"] for row in hidden["threshold_spectrum"]], ["0", "1"])
        self.assertEqual([row["left_germ_size"] for row in hidden["threshold_spectrum"]], [0, 1])
        zero = subject.analyze_finite_model(subject.example_model("zero_slope"))
        self.assertEqual(zero["visibility"]["time_relative_indices"], [0, 3, 4])
        self.assertEqual(zero["visibility"]["value_relative_indices"], [0])
        self.assertEqual(zero["thresholds"], ["0", "infinity", "infinity", "1", "3",
                                              "infinity", "infinity"])
        self.assertEqual([row["new_indices"] for row in zero["threshold_spectrum"]],
                         [[0], [3], [4]])
        undefined = subject.analyze_finite_model(subject.example_model("zero_denominator"))
        self.assertEqual(undefined["visibility"]["value_relative_phase"], "zero_value_denominator")
        self.assertIsNone(undefined["visibility"]["value_relative_indices"])
        self.assertFalse(undefined["visibility"]["value_relative_defined"])

    def test_finite_target_census(self):
        finite = self.result["finite_target_census"]
        expected = {"model_count": 93159, "transversal_count": 264231,
                    "late_line_check_count": 264231,
                    "actual_threshold_value_total": 119004,
                    "envelope_model_count": 5679,
                    "envelope_knot_line_check_count": 45549,
                    "envelope_interval_line_check_count": 45549,
                    "violation_count": 0}
        for name, value in expected.items():
            self.assertEqual(finite[name], value, name)
        self.assertEqual([row["model_count"] for row in finite["per_size"]], [9, 567, 92583])
        self.assertEqual([row["transversal_count"] for row in finite["per_size"]], [9, 1053, 263169])
        self.assertEqual(finite["value_relative_phase_counts"],
                         {"positive_slope": 74490, "zero_slope_positive_intercept": 14094,
                          "zero_value_denominator": 4575})
        for size in (1, 2, 3):
            self.assertEqual(subject.census_model_count(size),
                             (2 ** (2 ** size - 1) - 1) * 9 ** size)
            expected_transversals = sum(math.comb(size, k) *
                                        (2 ** (2 ** size - 2 ** (size - k)) - 1)
                                        for k in range(1, size + 1)) * 9 ** size
            self.assertEqual(subject.census_transversal_total(size), expected_transversals)
        self.assertTrue(finite["finite_results_are_not_exported_to_infinite_ground_sets"])

    def test_external_schema_normalization_and_rejection(self):
        model = subject.example_model("rational_two_edge")
        shuffled = {"weights": model["weights"], "edges": [["c"], ["b", "a"]],
                    "vertices": ["c", "a", "b"], "schema": subject.INPUT_SCHEMA}
        self.assertEqual(subject.analyze_finite_model(shuffled), subject.analyze_finite_model(model))
        rational = subject.analyze_finite_model(model)
        self.assertEqual(rational["statistics"]["transversal_count"], 3)
        self.assertEqual(rational["statistics"]["minimal_transversal_count"], 2)
        self.assertEqual(rational["transversals"][0]["weight"], "17/33")
        self.assertEqual(rational["transversals"][0]["direction"], "41/65")
        bad_float = dict(model)
        bad_float["weights"] = dict(model["weights"], a=[0.5, "2/5"])
        with self.assertRaises(AssertionError):
            subject.analyze_finite_model(bad_float)
        duplicate = dict(model)
        duplicate["edges"] = [["a", "b"], ["c"], ["a", "b"]]
        with self.assertRaises(AssertionError):
            subject.analyze_finite_model(duplicate)
        empty_edge = dict(model)
        empty_edge["edges"] = [[]]
        with self.assertRaises(AssertionError):
            subject.analyze_finite_model(empty_edge)

    def test_independent_standard_library(self):
        independent = load_independent()
        source = INDEPENDENT.read_text(encoding="utf-8")
        tree = ast.parse(source)
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                imported.add(node.module or "")
        self.assertFalse(any(name.startswith("typeb") for name in imported))
        self.assertNotIn("--write-witness", source)
        self.assertNotIn("read_text", source)
        self.assertFalse(hasattr(independent, "transversal_masks_by_scan"))
        for size in (1, 2, 3):
            for edges in subject.census_hypergraphs(size):
                self.assertEqual(independent.independent_transversal_masks(size, edges),
                                 subject.transversal_masks_by_scan(size, edges))
        payload = independent.audit_with_modes()
        self.assertEqual(payload, self.payload)
        self.assertEqual(independent.packed(payload), subject.canonical_bytes(self.payload))
        self.assertEqual(self.result["violation_count"], 0)

    def test_cli_audits_external_analyze_and_optional_replays(self):
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=str(ROOT / "src"))
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_finite_exact_visibility", "--audit-json"],
            [sys.executable, str(INDEPENDENT), "--audit-json"],
            [sys.executable, "-m", "typeb.transport.branch01_finite_exact_visibility",
             "--audit-json", "--no-optimization", "--optimization-mode", "combined"],
            [sys.executable, str(INDEPENDENT), "--audit-json", "--no-optimization",
             "--optimization-mode", "combined", "--independent-algorithm"],
        ]
        outputs = [subprocess.run(command, cwd=ROOT, env=env, check=True,
                                  capture_output=True, timeout=240).stdout for command in commands]
        self.assertEqual(len(set(outputs)), 1)
        self.assertEqual(json.loads(outputs[0]), self.payload)
        model = subject.example_model("crossing")
        analyze_outputs = []
        for command in ([sys.executable, "-m", "typeb.transport.branch01_finite_exact_visibility",
                         "--analyze", "-"],
                        [sys.executable, str(INDEPENDENT), "--analyze", "-"]):
            completed = subprocess.run(command, cwd=ROOT, env=env, check=True,
                                       input=subject.canonical_bytes(model), capture_output=True,
                                       timeout=30)
            analyze_outputs.append(completed.stdout)
        self.assertEqual(len(set(analyze_outputs)), 1)
        self.assertEqual(json.loads(analyze_outputs[0]),
                         subject.analyze_finite_model(model))
        if subject.WITNESS.exists():
            replays = []
            for command in ([sys.executable, "-m", "typeb.transport.branch01_finite_exact_visibility", "--verify"],
                            [sys.executable, str(INDEPENDENT), "--verify"],
                            [sys.executable, "-m", "typeb.transport.branch01_finite_exact_visibility",
                             "--verify", "--no-optimization", "--optimization-mode", "replay"],
                            [sys.executable, str(INDEPENDENT), "--verify", "--no-optimization",
                             "--optimization-mode", "replay", "--independent-algorithm"]):
                replays.append(subprocess.run(command, cwd=ROOT, env=env, check=True,
                                              capture_output=True, timeout=240).stdout)
            self.assertEqual(len(set(replays)), 1)
            self.assertEqual(json.loads(replays[0])["status"], "verified")

    def test_unique_witness_and_registry(self):
        if not subject.WITNESS.exists():
            self.skipTest("round-71 unique witness has not been created")
        raw = subject.WITNESS.read_bytes()
        saved = json.loads(raw)
        self.assertEqual(raw, subject.canonical_bytes(saved))
        self.assertEqual(saved, self.payload["witness"])
        self.assertEqual(len(raw), self.payload["witness_bytes"])
        self.assertEqual(digest(subject.WITNESS), self.payload["witness_sha256"])
        self.assertEqual(saved["round"], 71)
        self.assertEqual(saved["claim_ids"], ["B01-T182", "B01-T183"])
        self.assertEqual(saved["audit"]["previous_round_witness_sha256"],
                         subject.PREVIOUS_ROUND_WITNESS_SHA256)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 120)
        self.assertEqual(registry["snapshot"]["claim_count"], 281)
        self.assertEqual(registry["snapshot"]["round066_formal_objects_created"], False)
        self.assertEqual(registry["snapshot"]["round071_direct_predecessor_round"], 70)
        self.assertEqual(len(registry["claims"]), 281)
        own = [row for row in registry["claims"] if row["id"] in OWN_CLAIM_IDS]
        self.assertEqual([row["id"] for row in own], ["B01-T182", "B01-T183"])
        for row in own:
            self.assertEqual(len(row["witnesses"]), 1)
            witness = row["witnesses"][0]
            self.assertEqual(witness["path"],
                             "见证/运输/branch01-finite-exact-visibility.json")
            self.assertEqual(witness["sha256"], digest(subject.WITNESS))
            self.assertFalse(row["reads_target_coefficients"])
            self.assertFalse(row["solver_used"])

    def test_documents_frozen_identities_and_round_boundary(self):
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T182", "B01-T183", "93159", "264231", "119004", "45549",
                      "有限离散", "最终常值", "零分母", "第066轮仍无正式对象",
                      "不声称任意无限输入的统一算法"):
            self.assertIn(token, text)
        record = RECORD.read_text(encoding="utf-8")
        for token in ("开始分支01第071轮", "第070轮", "finite_target_census",
                      "NO_GIT_METADATA: local commit not performed", "不自动开始第072轮"):
            self.assertIn(token, record)
        previous = {
            "src/typeb/transport/branch01_nonsummable_threshold_category.py": "039ab5d1cdbf3e35c4c28de70ed0818caf3f74fc0da17ec6cc5b759f4a35714b",
            "测试/只读分支01第070轮非可和阈值范畴验证.py": "02d0b61cad8d9ab2506df35194ee67e790442cf8cc5bc35e9dec46264feeaecc",
            "文档/分支01/定理/横超射线值的非可和阈值与范畴相变.md": "c5f414fbb3a1571cde7113b4717152828bdf491be37f767184149badf08f4c15",
            "思维过程/分支01/第070轮-2026-12-14.md": "2ffabddbfcc1104bbc2ce32ed43170eef1aacb32f2ca8a34dc0d8ce7c7968b4c",
            "见证/运输/branch01-nonsummable-threshold-category.json": subject.PREVIOUS_ROUND_WITNESS_SHA256,
        }
        for relative, expected in previous.items():
            self.assertEqual(digest(ROOT / relative), expected, relative)
        self.assertEqual(digest(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        self.assertEqual(digest(ROOT / "分支01/主张登记.yaml.wtmp-24FDZZ3F2BAID7JTPF677YP5YL"),
                         "3c067dc1ef291793e31b63fd970a5cfd9de601c48ebc9ac2f86a1c56f04d9868")
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse(list(ROOT.rglob("*.pyc")))
        self.assertFalse(list(ROOT.rglob("__pycache__")))
        self.assertFalse([path for path in ROOT.rglob("*") if "073" in path.name])


if __name__ == "__main__":
    unittest.main()
