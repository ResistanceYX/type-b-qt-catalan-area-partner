from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from typeb.transport import branch01_finite_inverse_realization as subject

INDEPENDENT = ROOT / "测试/只读分支01第072轮有限逆实现验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的有限逆实现.md"
RECORD = ROOT / "思维过程/分支01/第072轮-2026-12-14.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
OWN_CLAIM_IDS = {"B01-T184", "B01-T185"}


def load_independent():
    spec = importlib.util.spec_from_file_location("round072_readonly", INDEPENDENT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class FiniteInverseRealizationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = subject.audit_payload()
        cls.result = cls.payload["result"]

    def test_general_inverse_law(self):
        law = self.result["general_inverse_law"]
        self.assertEqual(law["canonical_realization"],
                         "one hyperedge containing all m labeled vertices, with the prescribed pair at each vertex")
        self.assertTrue(law["unique_normal_form"].startswith("the essential distinct pairs"))
        self.assertIn("knot-only", law["nonidentifiability"])
        self.assertFalse(law["reads_saved_target"])
        self.assertFalse(law["calls_solver"])
        self.assertFalse(law["arbitrary_infinite_inverse_algorithm_claimed"])
        self.assertEqual(self.result["direct_previous_round"], 71)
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
        self.assertEqual(witness["claim_ids"], ["B01-T184", "B01-T185"])
        self.assertTrue(witness["boundaries"]["unique_witness_written_once"])
        self.assertTrue(witness["boundaries"]["finite_target_audit_separately_named"])
        self.assertFalse(witness["boundaries"]["next_round_authorized"])

    def test_canonical_single_edge_inverse(self):
        result = subject.analyze_inverse_family(subject.example_family("kink_trichotomy"))
        self.assertEqual(result["statistics"]["transversal_count"], 15)
        self.assertEqual(result["statistics"]["minimal_transversal_count"], 4)
        model = result["realization"]["model"]
        self.assertEqual(model["edges"], [["hidden", "knot", "left", "right"]])
        transversals = result["realization"]["transversals"]
        minimal = [row for row in transversals if row["minimal"]]
        self.assertEqual([row["vertices"] for row in minimal],
                         [["hidden"], ["knot"], ["left"], ["right"]])
        expected = {item["name"]: (item["weight"], item["direction"])
                    for item in result["target"]["generators"]}
        self.assertEqual({row["vertices"][0]: (row["weight"], row["direction"])
                          for row in minimal}, expected)
        certificate = result["realization"]
        self.assertTrue(certificate["minimal_transversals_are_exactly_singletons"])
        self.assertTrue(certificate["singleton_cost_multiset_equals_target"])
        self.assertEqual(certificate["componentwise_domination_check_count"], 32)
        self.assertTrue(certificate["full_model_envelope_equals_target_envelope"])

    def test_unique_normal_form_and_trichotomy(self):
        result = subject.analyze_inverse_family(subject.example_family("kink_trichotomy"))
        self.assertEqual(result["observational_normal_form"]["pairs"],
                         [{"weight": "0", "direction": "2"},
                          {"weight": "4", "direction": "0"}])
        classes = {(row["weight"], row["direction"]): row
                   for row in result["pair_classifications"]}
        self.assertEqual(classes[("0", "2")]["class"], "essential")
        self.assertEqual(classes[("4", "0")]["class"], "essential")
        self.assertEqual(classes[("2", "1")]["class"], "knot_only")
        self.assertEqual(classes[("2", "1")]["active_knots"], ["2"])
        self.assertEqual(classes[("5", "3")]["class"], "strictly_hidden")
        for pair in (("0", "2"), ("4", "0")):
            witness = classes[pair]["essential_witness"]
            self.assertGreater(Fraction(witness["strict_margin"]), 0)
        rows, _ = subject.normalize_family(subject.example_family("kink_trichotomy"))
        optimum, active = subject.active_at(rows, Fraction(2))
        self.assertEqual(optimum, 4)
        self.assertEqual({rows[i][0] for i in active}, {"left", "right", "knot"})
        self.assertEqual(result["reduction_certificate"]["essential_necessity_witness_count"], 2)

    def test_duplicates_zero_and_rational_crossing(self):
        duplicate = subject.analyze_inverse_family(subject.example_family("duplicate_zero"))
        self.assertEqual(duplicate["statistics"]["generator_count"], 3)
        self.assertEqual(duplicate["statistics"]["distinct_pair_count"], 2)
        self.assertEqual(duplicate["late"]["exact_minimizer_labels"], ["z1", "z2"])
        self.assertEqual(duplicate["observational_normal_form"]["pairs"],
                         [{"weight": "0", "direction": "0"}])
        rational = subject.analyze_inverse_family(subject.example_family("rational_crossing"))
        self.assertEqual([row["time"] for row in rational["envelope"]["knots"]],
                         ["0", "20/21", "10/3"])
        self.assertEqual(rational["late"]["strictly_after"], "10/3")
        single = subject.analyze_inverse_family(subject.example_family("single_rational"))
        self.assertIsNone(single["pair_classifications"][0]["essential_witness"]["strict_margin"])

    def test_finite_inverse_census(self):
        finite = self.result["finite_inverse_census"]
        expected = {"family_count": 129, "generator_total": 333,
                    "transversal_total": 705, "domination_check_total": 1161,
                    "model_line_value_check_total": 2318, "reduction_time_total": 398,
                    "essential_pair_total": 169, "knot_only_pair_total": 43,
                    "strictly_hidden_pair_total": 121,
                    "essential_necessity_witness_total": 169, "violation_count": 0}
        for name, value in expected.items():
            self.assertEqual(finite[name], value, name)
        self.assertEqual([row["family_count"] for row in finite["per_size"]], [9, 36, 84])
        self.assertEqual([row["transversal_total"] for row in finite["per_size"]], [9, 108, 588])
        self.assertEqual([row["canonical_row_sha256"] for row in finite["per_size"]],
                         ["04e1282eb979e3be3c68db1139c5e704c3926eb2277621144c26e8dadb4b98e6",
                          "44034d1c63a80fb5eaf01689640ac31dabf66bda3343500e5652656310f9f723",
                          "052e6c6027405236b5b7536683a62d03f53c85b0fbbc236fc7eefff4a4f6f0a9"])
        self.assertTrue(finite["finite_results_are_not_exported_to_infinite_families"])

    def test_external_schema_normalization_and_rejection(self):
        family = subject.example_family("rational_crossing")
        shuffled = {"schema": subject.INPUT_SCHEMA,
                    "generators": list(reversed(family["generators"]))}
        self.assertEqual(subject.analyze_inverse_family(shuffled),
                         subject.analyze_inverse_family(family))
        duplicate = subject.example_family("duplicate_zero")
        self.assertEqual(subject.analyze_inverse_family(duplicate)["statistics"]["generator_count"], 3)
        bad_values = []
        bad_float = json.loads(json.dumps(family))
        bad_float["generators"][0]["weight"] = 0.5
        bad_values.append(bad_float)
        negative = json.loads(json.dumps(family))
        negative["generators"][0]["direction"] = "-1"
        bad_values.append(negative)
        duplicate_name = json.loads(json.dumps(family))
        duplicate_name["generators"][1]["name"] = duplicate_name["generators"][0]["name"]
        bad_values.append(duplicate_name)
        bad_values.extend([{"schema": subject.INPUT_SCHEMA, "generators": []},
                           dict(family, unknown=True)])
        for bad in bad_values:
            with self.assertRaises((AssertionError, ValueError)):
                subject.analyze_inverse_family(bad)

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
        self.assertFalse(hasattr(independent, "write_unique_witness"))
        payload = independent.audit_with_modes()
        self.assertEqual(payload, self.payload)
        self.assertEqual(independent.packed(payload), subject.canonical_bytes(self.payload))
        self.assertEqual(self.result["violation_count"], 0)

    def test_cli_audits_external_analyze_and_optional_replays(self):
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=str(ROOT / "src"))
        commands = [
            [sys.executable, "-m", "typeb.transport.branch01_finite_inverse_realization", "--audit-json"],
            [sys.executable, str(INDEPENDENT), "--audit-json"],
            [sys.executable, "-m", "typeb.transport.branch01_finite_inverse_realization",
             "--audit-json", "--no-optimization", "--optimization-mode", "combined"],
            [sys.executable, str(INDEPENDENT), "--audit-json", "--no-optimization",
             "--optimization-mode", "combined", "--independent-algorithm"],
        ]
        outputs = [subprocess.run(command, cwd=ROOT, env=env, check=True,
                                  capture_output=True, timeout=60).stdout for command in commands]
        self.assertEqual(len(set(outputs)), 1)
        self.assertEqual(json.loads(outputs[0]), self.payload)
        family = subject.example_family("kink_trichotomy")
        analyze_outputs = []
        for command in ([sys.executable, "-m", "typeb.transport.branch01_finite_inverse_realization",
                         "--analyze", "-"],
                        [sys.executable, str(INDEPENDENT), "--analyze", "-"]):
            completed = subprocess.run(command, cwd=ROOT, env=env, check=True,
                                       input=subject.canonical_bytes(family), capture_output=True,
                                       timeout=30)
            analyze_outputs.append(completed.stdout)
        self.assertEqual(len(set(analyze_outputs)), 1)
        self.assertEqual(json.loads(analyze_outputs[0]),
                         subject.analyze_inverse_family(family))
        if subject.WITNESS.exists():
            replays = []
            for command in ([sys.executable, "-m", "typeb.transport.branch01_finite_inverse_realization", "--verify"],
                            [sys.executable, str(INDEPENDENT), "--verify"],
                            [sys.executable, "-m", "typeb.transport.branch01_finite_inverse_realization",
                             "--verify", "--no-optimization", "--optimization-mode", "replay"],
                            [sys.executable, str(INDEPENDENT), "--verify", "--no-optimization",
                             "--optimization-mode", "replay", "--independent-algorithm"]):
                replays.append(subprocess.run(command, cwd=ROOT, env=env, check=True,
                                              capture_output=True, timeout=60).stdout)
            self.assertEqual(len(set(replays)), 1)
            self.assertEqual(json.loads(replays[0])["status"], "verified")

    def test_unique_witness_and_registry(self):
        if not subject.WITNESS.exists():
            self.skipTest("round-72 unique witness has not been created")
        raw = subject.WITNESS.read_bytes()
        saved = json.loads(raw)
        self.assertEqual(raw, subject.canonical_bytes(saved))
        self.assertEqual(saved, self.payload["witness"])
        self.assertEqual(len(raw), self.payload["witness_bytes"])
        self.assertEqual(digest(subject.WITNESS), self.payload["witness_sha256"])
        self.assertEqual(saved["round"], 72)
        self.assertEqual(saved["claim_ids"], ["B01-T184", "B01-T185"])
        self.assertEqual(saved["audit"]["previous_round_witness_sha256"],
                         subject.PREVIOUS_ROUND_WITNESS_SHA256)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 120)
        self.assertEqual(registry["snapshot"]["claim_count"], 281)
        self.assertEqual(registry["snapshot"]["round066_formal_objects_created"], False)
        self.assertEqual(registry["snapshot"]["round072_direct_predecessor_round"], 71)
        self.assertEqual(len(registry["claims"]), 281)
        own = [row for row in registry["claims"] if row["id"] in OWN_CLAIM_IDS]
        self.assertEqual([row["id"] for row in own], ["B01-T184", "B01-T185"])
        for row in own:
            self.assertEqual(len(row["witnesses"]), 1)
            witness = row["witnesses"][0]
            self.assertEqual(witness["path"],
                             "见证/运输/branch01-finite-inverse-realization.json")
            self.assertEqual(witness["sha256"], digest(subject.WITNESS))
            self.assertFalse(row["reads_target_coefficients"])
            self.assertFalse(row["solver_used"])

    def test_documents_frozen_identities_and_round_boundary(self):
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T184", "B01-T185", "129", "705", "1161", "2318",
                      "knot-only", "唯一", "不恢复", "第066轮仍无正式对象",
                      "不声称任意无限线族"):
            self.assertIn(token, text)
        record = RECORD.read_text(encoding="utf-8")
        for token in ("开始分支01第072轮", "第071轮", "finite_inverse_census",
                      "NO_GIT_METADATA: local commit not performed", "不自动开始第073轮"):
            self.assertIn(token, record)
        previous = {
            "src/typeb/transport/branch01_finite_exact_visibility.py": "16e0b6682ff0f40d7cd89e8e59b3a9963c2b6286f46395d30863e195ecf6d62a",
            "测试/只读分支01第071轮有限精确可见性验证.py": "aef7add188e5aa2d6062ac28906dac0dcc836658f34820aa34606411db78597c",
            "文档/分支01/定理/横超射线值的有限精确可见性.md": "1f5273f0a808510e45d68d6990d55cac5e65c1d35cb6a405f0741feefa67d77d",
            "思维过程/分支01/第071轮-2026-12-14.md": "897a402e9adea1cf87f73e0481e6c1b2dbaa08a321d566164b1c3de439b91ad8",
            "见证/运输/branch01-finite-exact-visibility.json": subject.PREVIOUS_ROUND_WITNESS_SHA256,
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
        self.assertFalse([path for path in ROOT.rglob("*") if "074" in path.name])


if __name__ == "__main__":
    unittest.main()
