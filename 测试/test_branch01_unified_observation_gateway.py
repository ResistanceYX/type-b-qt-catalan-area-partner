from __future__ import annotations

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import yaml

from typeb.transport import branch01_unified_observation_gateway as subject

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT.parent
INDEPENDENT_PATH = ROOT / "测试/只读分支01第080轮统一观测总验收验证.py"
SPEC = importlib.util.spec_from_file_location("round080_independent_test", INDEPENDENT_PATH)
independent = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(independent)
EXPECTED_AUDIT = "4cab8bb23410e6fbd5446eeb0f6b2ab472a2d85e186bc325ad42343e407ca113"
ROOT_README = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND079 = {
    "src/typeb/transport/branch01_path_cover_visibility.py": "ccb1d5f4668b898d1ed3bc4fa6d3d6600d4fe836f210c6beefff3f51674ce8fa",
    "测试/只读分支01第079轮路径覆盖可见性验证.py": "8d97824ee3abff02ef99cdec7b715a6b281bcd48949fcef94550f98e672f03ca",
    "文档/分支01/定理/横超射线值的非标记路径覆盖与混合复合.md": "d5a9d40244070e914a5deab1b499cb5a2ad4d54fef1d84e6d83def8c24207f4c",
    "思维过程/分支01/第079轮-2026-12-14.md": "811ee10946530be9625a4d57df8ad9a7da4a46f4f4b75a4e4027ca06def54b4f",
    "见证/运输/branch01-path-cover-visibility.json": "008144ee736242d7e686c310ee43707715651324f8891cb76cf0e54676d8b61a",
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


class UnifiedObservationGatewayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.audit = subject.build_audit()
        cls.independent_audit = independent.build()
        cls.raw = subject.canonical_bytes(cls.audit)
        cls.independent_raw = independent.canonical_bytes(cls.independent_audit)

    def run_cli(self, script, arguments, stdin=None):
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=str(ROOT / "src"))
        return subprocess.run([sys.executable, "-B", str(script)] + arguments,
                              cwd=ROOT, env=env, input=stdin, capture_output=True)

    def test_01_theorem_record_and_research_boundaries(self):
        theorem = (ROOT / "文档/分支01/定理/横超射线值的统一观测理论与总验收.md").read_text()
        record = (ROOT / "思维过程/分支01/第080轮-2026-12-14.md").read_text()
        for text in (theorem, record):
            self.assertIn("B01-T200", text)
            self.assertIn("B01-T201", text)
            self.assertIn("第066轮", text)
            self.assertIn("不", text)
        self.assertIn("最强可靠三值回答", theorem)
        self.assertIn("细化保持", theorem)
        self.assertIn("witness_payload", theorem)
        self.assertIn("不是把此前全部模型合并成一个万能算法", theorem)
        self.assertIn("开始分支01第080轮", record)

    def test_02_catalog_and_strict_parser(self):
        catalog = subject.public_catalog()
        other = independent.public_catalog()
        self.assertEqual(catalog, other)
        self.assertEqual([row["round"] for row in catalog], list(range(71, 80)))
        self.assertEqual(len({row["input_schema"] for row in catalog}), 9)
        self.assertEqual(sum(len(row["claim_ids"]) for row in catalog), 18)
        self.assertEqual([row["round"] for row in catalog if row["certified_upper_bound_available"]], [76])
        expected = self.audit["invalid_input_audit"]
        self.assertEqual(expected["invalid_input_count"], 8)
        self.assertTrue(all(row["rejected"] for row in expected["rows"]))
        self.assertEqual(expected, self.independent_audit["invalid_input_audit"])
        for endpoint in (subject, independent):
            with self.assertRaises(ValueError):
                endpoint.analyze_input_bytes(b'{"schema":"x","schema":"y"}')
            with self.assertRaises(ValueError):
                endpoint.analyze_input_bytes(b'{"schema":NaN}')

    def test_03_all_nine_native_routes(self):
        rows = self.audit["external_route_census"]["rows"]
        other = self.independent_audit["external_route_census"]["rows"]
        self.assertEqual(rows, other)
        self.assertEqual(len(rows), 9)
        for row in rows:
            result = row["result"]
            self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
            self.assertEqual(result["status"], "PASS")
            self.assertEqual(result["adapter"]["source_round"], row["source_round"])
            self.assertEqual(result["adapter"]["native_output_schema"],
                             result["native_result"]["schema"])
            native_raw = subject.canonical_bytes(result["native_result"])
            self.assertEqual(result["native_result_bytes"], len(native_raw))
            self.assertEqual(result["native_result_sha256"], sha(native_raw))
            self.assertFalse(result["construction_reads_saved_target"])
            self.assertFalse(result["solver_used"])
        self.assertEqual(rows[5]["result"]["decision"]["absolute_level"], "member")
        for row in rows[6:]:
            self.assertEqual(row["result"]["decision"]["absolute_level"], "nonmember")
            self.assertEqual(row["result"]["decision"]["exact_sequence"], "no")
        for row in rows[:5]:
            self.assertEqual(row["result"]["decision"]["absolute_level"], "not_applicable")

    def test_04_finite_extension_semantics_and_refinement(self):
        finite = self.audit["finite_compatible_extension_census"]
        self.assertEqual(finite, self.independent_audit["finite_compatible_extension_census"])
        self.assertEqual(finite["observation_count"], 7)
        self.assertEqual(finite["level_query_count"], 28)
        self.assertEqual(finite["exact_zero_query_count"], 7)
        self.assertEqual(finite["definite_answer_count"], 23)
        self.assertEqual(finite["refinement_pair_count"], 19)
        self.assertEqual(finite["refinement_preservation_check_count"], 95)
        self.assertEqual(finite["violation_count"], 0)
        self.assertFalse(finite["finite_audit_replaces_general_proof"])
        for row in finite["rows"]:
            values = [subject.Fraction(value) for value in row["compatible_thresholds"]]
            self.assertEqual(row["threshold_lower"], str(min(values)))
            self.assertEqual(row["threshold_upper"], str(max(values)))
            for level_text, answer in row["level_answers"].items():
                level = subject.Fraction(level_text)
                expected = ("member" if all(value <= level for value in values) else
                            "nonmember" if all(value > level for value in values) else "undetermined")
                self.assertEqual(answer, expected)
            expected_zero = ("yes" if all(value == 0 for value in values) else
                             "no" if all(value != 0 for value in values) else "undetermined")
            self.assertEqual(row["exact_zero_answer"], expected_zero)

    def test_05_previous_total_acceptance(self):
        total = self.audit["previous_total_acceptance"]
        other = self.independent_audit["previous_total_acceptance"]
        self.assertEqual(total, other)
        self.assertEqual(total["round_count"], 9)
        self.assertEqual(total["claim_count"], 18)
        self.assertEqual(total["witness_count"], 9)
        self.assertEqual(total["fresh_witness_recompute_count"], 9)
        self.assertEqual(total["native_main_module_count"], 9)
        self.assertEqual(total["native_independent_module_count"], 9)
        self.assertEqual([row["round"] for row in total["rows"]], list(range(71, 80)))
        for row, spec in zip(total["rows"], subject.ADAPTER_SPECS):
            self.assertEqual(row["witness_sha256"], spec["witness_sha256"])
            self.assertEqual(sha((ROOT / row["witness_path"]).read_bytes()), row["witness_sha256"])
            self.assertTrue(row["fresh_recompute_byte_identical"])
            self.assertTrue(row["native_module_integrity_verified"])
            self.assertTrue(row["native_independent_integrity_verified"])
            self.assertEqual(row["seal_status"], "FINAL_READONLY_SEAL_OK")

    def test_06_full_dual_endpoint_audit(self):
        self.assertEqual(self.raw, self.independent_raw)
        self.assertEqual(len(self.raw), 50237)
        self.assertEqual(sha(self.raw), EXPECTED_AUDIT)
        self.assertEqual(self.audit["violation_count"], 0)
        self.assertEqual(subject.audit_payload(self.audit),
                         independent.audit_payload(self.independent_audit))
        payload = subject.audit_payload(self.audit)
        self.assertEqual(payload["witness_bytes"], 50237)
        self.assertEqual(payload["witness_sha256"], EXPECTED_AUDIT)
        self.assertEqual(payload["native_route_count"], 9)
        self.assertEqual(payload["previous_witness_recompute_count"], 9)
        self.assertFalse(payload["construction_reads_saved_target"])
        self.assertFalse(payload["solver_used"])

    def test_07_file_access_and_unique_writer_boundaries(self):
        main_source = Path(subject.__file__).read_text()
        independent_source = INDEPENDENT_PATH.read_text()
        self.assertEqual(main_source.count('with WITNESS.open("xb")'), 1)
        self.assertIn('--write-witness', main_source)
        self.assertNotIn('--write-witness', independent_source)
        self.assertNotIn('open("xb")', independent_source)
        self.assertNotIn('import typeb', independent_source)
        self.assertNotIn('from typeb', independent_source)
        self.assertIn('module.build_audit() if number <= 75 else module.build()', independent_source)
        self.assertIn('module.witness_payload(result) if number in (71, 72)', main_source)
        self.assertFalse(self.audit["construction"]["reads_saved_round080_target"])
        self.assertFalse(self.audit["construction"]["solver_used"])
        self.assertTrue(self.audit["construction"]["finite_target_audit_separately_named"])
        self.assertFalse(self.audit["boundaries"]["previous_witnesses_modified"])

    def test_08_external_file_stdin_and_catalog_cli(self):
        request = {"schema": subject.INPUT_SCHEMA,
                   "target_schema": subject.ADAPTER_SPECS[-1]["input_schema"],
                   "payload": subject.samples()[79]}
        raw = subject.canonical_bytes(request)
        expected = subject.canonical_bytes(subject.analyze_input_bytes(raw)) + b"\n"
        with tempfile.TemporaryDirectory(prefix="round080-external-") as directory:
            path = Path(directory) / "request.json"
            path.write_bytes(raw)
            for script in (Path(subject.__file__), INDEPENDENT_PATH):
                for arguments, stdin in ((["--analyze", str(path)], None),
                                         (["--analyze", "-"], raw)):
                    completed = self.run_cli(script, arguments, stdin)
                    self.assertEqual(completed.returncode, 0, completed.stderr)
                    self.assertEqual(completed.stderr, b"")
                    self.assertEqual(completed.stdout, expected)
                catalog = self.run_cli(script, ["--catalog"])
                self.assertEqual(catalog.returncode, 0, catalog.stderr)
                self.assertEqual(json.loads(catalog.stdout)["adapters"], subject.public_catalog())

    def test_09_unique_witness_after_exclusive_creation(self):
        if not subject.WITNESS.exists():
            self.skipTest("round-080 unique witness has not yet been created")
        raw = subject.WITNESS.read_bytes()
        self.assertEqual(raw, self.raw)
        self.assertEqual(len(raw), 50237)
        self.assertEqual(sha(raw), EXPECTED_AUDIT)
        self.assertEqual(subject.read_witness(), self.audit)
        self.assertEqual(independent.read_witness(), self.independent_audit)
        self.assertEqual(subject.audit_payload(self.audit)["witness_sha256"], sha(raw))
        seal = json.loads((WORK / "round079-seal-summary.json").read_text())
        self.assertEqual(seal["status"], "FINAL_READONLY_SEAL_OK")
        self.assertEqual(seal["witness"]["sha256"],
                         ROUND079["见证/运输/branch01-path-cover-visibility.json"])

    def test_10_registry_before_and_after_round080_registration(self):
        registry = yaml.safe_load((ROOT / "分支01/主张登记.yaml").read_text())
        claims = registry["claims"]
        snapshot = registry["snapshot"]
        self.assertIn(snapshot["through_round"], (79, 80))
        if snapshot["through_round"] == 79:
            self.assertEqual(snapshot["claim_count"], len(claims), 199)
            self.assertEqual([row["id"] for row in claims], [f"B01-T{i:03d}" for i in range(1, 200)])
            self.assertNotIn("round080_direct_predecessor_round", snapshot)
        else:
            self.assertEqual(snapshot["claim_count"], len(claims), 201)
            self.assertEqual(snapshot["round080_direct_predecessor_round"], 79)
            self.assertEqual([row["id"] for row in claims], [f"B01-T{i:03d}" for i in range(1, 202)])
            for claim_id in ("B01-T200", "B01-T201"):
                row = claims[int(claim_id[-3:]) - 1]
                self.assertEqual(row["id"], claim_id)
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-unified-observation-gateway.json",
                    "sha256": EXPECTED_AUDIT,
                }])
        for row in claims:
            self.assertTrue((ROOT / row["document"].split("#", 1)[0]).is_file())
            self.assertEqual(len(row["witnesses"]), 1)
            for reference in row["witnesses"]:
                self.assertEqual(sha((ROOT / reference["path"]).read_bytes()), reference["sha256"])

    def test_11_round079_frozen_objects_and_root_readme(self):
        for relative, expected in ROUND079.items():
            self.assertEqual(sha((ROOT / relative).read_bytes()), expected, relative)
        self.assertEqual(sha((ROOT / "README.md").read_bytes()), ROOT_README)
        seal_path = WORK / "round079-seal-summary.json"
        self.assertEqual(sha(seal_path.read_bytes()),
                         "ee1fecd6ef16af5b1670ea6c165937013833f21f11287c30f98dc9210410605f")
        self.assertEqual(subject.PREVIOUS_WITNESS_SHA256,
                         ROUND079["见证/运输/branch01-path-cover-visibility.json"])

    def test_12_empty_future_and_static_boundaries(self):
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse(self.audit["boundaries"]["round066_formal_objects_created"])
        self.assertFalse(self.audit["boundaries"]["next_round_authorized"])
        self.assertFalse(self.audit["boundaries"]["all_arbitrary_infinite_models_classified"])
        self.assertFalse(self.audit["boundaries"]["undetermined_means_no"])
        self.assertFalse(self.audit["boundaries"]["assumed_tail_bounds_inferred_from_prefixes"])
        self.assertFalse(self.audit["boundaries"]["remote_upload_performed"])
        self.assertFalse(self.audit["boundaries"]["package_created"])
        caches = list(ROOT.rglob("__pycache__")) + list(ROOT.rglob("*.pyc"))
        self.assertEqual(caches, [])
        for base in ("src", "测试", "文档", "思维过程", "见证"):
            for path in (ROOT / base).rglob("*"):
                if path.is_file():
                    self.assertNotIn("066", path.name)
                    self.assertNotIn("081", path.name)


if __name__ == "__main__":
    unittest.main()
