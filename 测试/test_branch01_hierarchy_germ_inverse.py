"""Focused pre/post-witness tests for branch 01 round 074."""
import ast
import hashlib
import importlib.util
import inspect
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
MAIN_PATH = ROOT / "src/typeb/transport/branch01_hierarchy_germ_inverse.py"
INDEPENDENT_PATH = ROOT / "测试/只读分支01第074轮层级左胚逆实现验证.py"
WITNESS = ROOT / "见证/运输/branch01-hierarchy-germ-inverse.json"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的层级族与左胚逆实现.md"


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True
main = load_module("branch01_round074_main", MAIN_PATH)
independent = load_module("branch01_round074_independent", INDEPENDENT_PATH)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_json(path, *args, stdin=None):
    completed = subprocess.run(
        [sys.executable, str(path), *map(str, args)], cwd=ROOT, input=stdin,
        capture_output=True, check=True,
        env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
    return json.loads(completed.stdout)


class Round074HierarchyGermInverse(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = main.build_audit()
        cls.independent_result = independent.build_audit()

    def test_01_general_theorem_and_boundary(self):
        law = self.result["general_inverse_law"]
        self.assertEqual(self.result["claims"], ["B01-T188", "B01-T189"])
        self.assertTrue(law["B01-T188"]["A_and_B_reconstruct_same_threshold"])
        self.assertTrue(law["B01-T188"]["sufficiency_uses_round073"])
        self.assertFalse(law["B01-T188"]["original_model_identifiable"])
        self.assertFalse(law["B01-T188"]["nonmetrizable_sufficiency_claimed"])
        self.assertFalse(law["B01-T189"]["uncountable_spectrum_on_second_countable_target_possible"]
                         if "uncountable_spectrum_on_second_countable_target_possible" in law["B01-T189"]
                         else self.result["jump_spectrum_audit"]["uncountable_spectrum_on_second_countable_target_possible"])
        self.assertFalse(law["B01-T189"]["non_second_countable_classification_claimed"])
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T188", "B01-T189", "\\inf(v,\\infty)=v", "至多可数",
                      "最小元素", "强制 \\(\\tau(x_L)=L\\)", "不未经证明声称",
                      "276", "1060", "6434", "113"):
            self.assertIn(token, text)
        self.assertNotIn("左胚数据不能恢复", text)

    def test_02_source_and_file_access_boundaries(self):
        source = MAIN_PATH.read_text(encoding="utf-8")
        independent_source = INDEPENDENT_PATH.read_text(encoding="utf-8")
        ast.parse(source)
        tree = ast.parse(independent_source)
        self.assertEqual(source.count('.open("xb")'), 1)
        self.assertNotIn("write_witness", independent_source)
        self.assertNotIn("--write-witness", independent_source)
        self.assertNotIn("--force", source)
        self.assertNotIn("--force", independent_source)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                self.assertTrue(all(not alias.name.startswith("typeb") for alias in node.names))
            if isinstance(node, ast.ImportFrom):
                self.assertFalse((node.module or "").startswith("typeb"))
        for module in (main, independent):
            construction = inspect.getsource(module.build_audit)
            self.assertNotIn("read_bytes", construction)
            self.assertNotIn("read_text", construction)
            self.assertNotIn("open(", construction)
            self.assertFalse(module.build_audit()["solver_used"])
            self.assertFalse(module.build_audit()["construction_reads_saved_target"])

    def test_03_finite_external_examples(self):
        examples = self.result["finite_external_examples"]["examples"]
        self.assertEqual(len(examples), 3)
        mixed = examples[0]
        self.assertEqual([row["threshold"] for row in mixed["points"]],
                         ["0", "1/2", "infinity", "2"])
        self.assertEqual(mixed["strict_left_jump_spectrum"], ["0", "1/2", "2"])
        self.assertEqual([row["B_membership_ray"]["kind"] for row in mixed["points"]],
                         ["open", "open", "never", "open"])
        zero = next(row for row in mixed["levels"] if row["level"] == "0")
        self.assertEqual(zero["A_points"], ["00"])
        self.assertEqual(zero["B_points"], [])
        half = next(row for row in mixed["levels"] if row["level"] == "1/2")
        self.assertEqual(half["A_points"], ["00", "01"])
        self.assertEqual(half["B_points"], ["00"])
        single = examples[1]
        self.assertEqual(single["strict_left_jump_spectrum"], ["3/2"])
        self.assertEqual(single["global_minimum_threshold"], "3/2")
        infinite = examples[2]
        self.assertEqual(infinite["strict_left_jump_spectrum"], [])
        self.assertEqual(infinite["global_minimum_threshold"], "no finite threshold")
        self.assertTrue(all(not row["A_points"] and not row["B_points"]
                            for row in infinite["levels"]))

    def test_04_dual_rays_exact_limits_and_input_rejections(self):
        for module in (main, independent):
            closed = module.ray(module.Fraction(1), "closed")
            opened = module.ray(module.Fraction(1), "open")
            never = module.ray(None, "closed")
            self.assertEqual(module.ray_threshold(closed), module.Fraction(1))
            self.assertEqual(module.ray_threshold(opened), module.Fraction(1))
            self.assertIsNone(module.ray_threshold(never))
            self.assertTrue(module.ray_member(closed, module.Fraction(1)))
            self.assertFalse(module.ray_member(opened, module.Fraction(1)))
            for certificate in (closed, opened):
                self.assertTrue(module.right_intersection_member(certificate, module.Fraction(1)))
                self.assertFalse(module.right_intersection_member(certificate, module.Fraction(3, 4)))
                self.assertFalse(module.left_union_member(certificate, module.Fraction(1)))
                self.assertTrue(module.left_union_member(certificate, module.Fraction(5, 4)))
            target = {"schema": module.INPUT_SCHEMA, "coordinate_count": 1,
                      "values": ["3/2", "infinity"]}
            report = module.analyze_input_bytes(module.canonical_bytes(target))
            self.assertEqual(report["status"], "PASS")
            self.assertEqual([p["reconstructed_from_B"] for p in report["result"]["points"]],
                             ["3/2", "infinity"])
            bad_values = [
                {"schema": module.INPUT_SCHEMA, "coordinate_count": 1, "values": ["-1", "0"]},
                {"schema": module.INPUT_SCHEMA, "coordinate_count": 1, "values": ["0"]},
                {"schema": module.INPUT_SCHEMA, "coordinate_count": 1, "values": [0.5, "0"]},
                {"schema": module.INPUT_SCHEMA, "coordinate_count": True, "values": ["0", "0"]},
                {"schema": module.INPUT_SCHEMA, "coordinate_count": 0, "values": ["bad"]},
                {"schema": "wrong", "coordinate_count": 0, "values": ["0"]},
                {"schema": module.INPUT_SCHEMA, "coordinate_count": 0, "values": ["0"], "extra": 1},
            ]
            for bad in bad_values:
                with self.assertRaises((AssertionError, ValueError)):
                    module.analyze_target(bad)
            with self.assertRaises(ValueError):
                module.analyze_input_bytes(b"not json")

    def test_05_separate_finite_hierarchy_census(self):
        census = self.result["finite_hierarchy_census"]
        self.assertEqual(census["target_count"], 276)
        self.assertEqual(census["point_count"], 1060)
        self.assertEqual(census["level_count"], 1658)
        self.assertEqual(census["right_continuity_check_count"], 6434)
        self.assertEqual(census["left_germ_closure_check_count"], 6434)
        self.assertEqual(census["pair_compatibility_check_count"], 1658)
        self.assertEqual(census["threshold_reconstruction_check_count"], 2120)
        self.assertEqual(census["strict_jump_level_count"], 549)
        self.assertTrue(self.result["finite_hierarchy_census_is_separate"])
        self.assertEqual([row["target_count"] for row in census["per_size"]], [4, 16, 256])
        self.assertEqual([row["point_count"] for row in census["per_size"]], [4, 32, 1024])
        self.assertEqual([row["level_count"] for row in census["per_size"]], [14, 78, 1566])
        self.assertEqual([row["rows_sha256"] for row in census["per_size"]], [
            "bd4430a804141eae2026b30bcd1e6a5cdaba4efabaa8cb53d669ef63ab5c3185",
            "a71e78dddbdac661f4ff3a9dfda0010a181eff5c922f868afe6d1cb6a88c88a9",
            "b77ad547376c6ead569f8c2d79318b7cbd54a5ed1dfcb48ecb370517336877f5",
        ])

    def test_06_joint_data_and_negative_certificates(self):
        rows = self.result["negative_and_compatibility_certificates"]["rows"]
        self.assertEqual([row["name"] for row in rows], [
            "valid_positive_minimum_open_left_entry",
            "A_open_ray_is_not_right_continuous",
            "B_closed_ray_is_not_a_left_germ",
            "individually_valid_but_incompatible_pair",
        ])
        actual = [(row["A_right_continuous_on_certificate_grid"],
                   row["B_left_closed_on_certificate_grid"],
                   row["pair_compatible_on_certificate_grid"]) for row in rows]
        self.assertEqual(actual, [(True, True, True), (False, True, True),
                                  (True, False, False), (True, True, False)])

    def test_07_jump_spectrum_sharpness_examples(self):
        audit = self.result["jump_spectrum_audit"]
        self.assertTrue(audit["nonempty_spectrum_has_global_minimum"])
        self.assertFalse(audit["uncountable_spectrum_on_second_countable_target_possible"])
        self.assertFalse(audit["non_second_countable_classification_claimed"])
        self.assertEqual(audit["prefix_jump_certificate_count"], 113)
        dense, unbounded, nonjump, single = audit["rows"]
        self.assertEqual(dense["full_spectrum_least_element"], "0")
        self.assertEqual(dense["prefix_basic_open_certificate_count"], 47)
        self.assertEqual(unbounded["full_spectrum"], "all positive integers")
        self.assertEqual(unbounded["prefix_strict_jump_spectrum"][-1], "33")
        self.assertEqual(unbounded["prefix_basic_open_certificate_count"], 33)
        self.assertFalse(nonjump["base_is_strict_left_jump"])
        self.assertNotIn("1", nonjump["prefix_strict_jump_spectrum"])
        self.assertEqual(nonjump["full_spectrum_least_element"], "1/2")
        self.assertEqual(nonjump["prefix_basic_open_certificate_count"], 32)
        self.assertEqual(single["full_spectrum"], "{3/2}")
        self.assertEqual(single["prefix_basic_open_certificate_count"], 1)
        self.assertEqual(audit["empty_spectrum"]["full_spectrum"], [])
        self.assertFalse(audit["empty_spectrum"]["full_spectrum_has_least_element"])

    def test_08_independent_payload_is_byte_identical(self):
        self.assertEqual(main.canonical_bytes(self.result),
                         independent.canonical_bytes(self.independent_result))
        self.assertEqual(main.audit_payload(self.result),
                         independent.audit_payload(self.independent_result))
        self.assertNotEqual(inspect.getsource(main.point_rows),
                            inspect.getsource(independent.point_rows))
        self.assertNotEqual(inspect.getsource(main.ray_threshold),
                            inspect.getsource(independent.ray_threshold))
        self.assertNotEqual(inspect.getsource(main.left_union_member),
                            inspect.getsource(independent.left_union_member))
        self.assertNotEqual(inspect.getsource(main.finite_hierarchy_census),
                            inspect.getsource(independent.finite_hierarchy_census))

    def test_09_cli_and_standard_input_external_analysis(self):
        expected = main.audit_payload(self.result)
        self.assertEqual(run_json(MAIN_PATH), expected)
        self.assertEqual(run_json(INDEPENDENT_PATH), expected)
        target = {"schema": main.INPUT_SCHEMA, "coordinate_count": 2,
                  "values": ["0", "1/2", "infinity", "2"]}
        raw = main.canonical_bytes(target)
        with tempfile.TemporaryDirectory(prefix="branch01-round074-") as folder:
            external = Path(folder) / "target.json"
            external.write_bytes(raw)
            for endpoint in (MAIN_PATH, INDEPENDENT_PATH):
                file_report = run_json(endpoint, "--analyze", external)
                stdin_report = run_json(endpoint, "--analyze", "-", stdin=raw)
                self.assertEqual(file_report, stdin_report)
                self.assertEqual(file_report["result"]["strict_left_jump_spectrum"],
                                 ["0", "1/2", "2"])
        if WITNESS.exists():
            for endpoint in (MAIN_PATH, INDEPENDENT_PATH):
                verified = run_json(endpoint, "--verify")
                replayed = run_json(endpoint, "--replay-read-only", WITNESS)
                self.assertEqual(verified["status"], "PASS")
                self.assertEqual(replayed["witness_sha256"], verified["witness_sha256"])

    def test_10_unique_witness_and_frozen_bytes(self):
        if not WITNESS.exists():
            self.skipTest("round-074 witness has not been created")
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, main.canonical_bytes(self.result))
        self.assertEqual(raw, independent.canonical_bytes(self.independent_result))
        self.assertEqual(main.read_witness(WITNESS), self.result)
        self.assertEqual(independent.read_witness(WITNESS), self.result)
        self.assertEqual(sha256(WITNESS), main.canonical_sha256(self.result))
        witnesses = list(ROOT.glob("见证/运输/*hierarchy-germ-inverse*"))
        self.assertEqual(witnesses, [WITNESS])

    def test_11_previous_frozen_objects_and_round_boundary(self):
        frozen = {
            "src/typeb/transport/branch01_clopen_threshold_inverse.py":
                "b764ba92b88aaa65172229a2b823c973f2e46942adff716b88262ac3dd07b74c",
            "测试/只读分支01第073轮紧零维阈值逆实现验证.py":
                "335f8f22dfb52922f85e4c22bc851ee329ff633acaa149f29fcda9f5eb82cd01",
            "文档/分支01/定理/横超射线值的紧零维阈值逆实现.md":
                "8578c667d9776706386987acd90a6960cd668e7fc27a51c6cb12a208659f416a",
            "思维过程/分支01/第073轮-2026-12-14.md":
                "df341957dc7ad9b78a38f6153e1602f16a6b7da471e00cedf8b55f1bddd0e597",
            "见证/运输/branch01-clopen-threshold-inverse.json":
                "074b302792ff70c02329d3ecbdc1d89979ade58f3c17c23ebb7503eeb5da3c73",
            "README.md": "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6",
        }
        for name, expected in frozen.items():
            self.assertEqual(sha256(ROOT / name), expected, name)
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse([p for p in ROOT.rglob("*") if "076" in p.name])
        self.assertFalse(list(ROOT.rglob("*.pyc")))
        self.assertFalse([p for p in ROOT.rglob("*") if p.name == "__pycache__"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
