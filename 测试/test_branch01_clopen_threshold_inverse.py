"""Focused pre/post-witness tests for branch 01 round 073."""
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
MAIN_PATH = ROOT / "src/typeb/transport/branch01_clopen_threshold_inverse.py"
INDEPENDENT_PATH = ROOT / "测试/只读分支01第073轮紧零维阈值逆实现验证.py"
WITNESS = ROOT / "见证/运输/branch01-clopen-threshold-inverse.json"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的紧零维阈值逆实现.md"


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True
main = load_module("branch01_round073_main", MAIN_PATH)
independent = load_module("branch01_round073_independent", INDEPENDENT_PATH)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_json(path, *args, stdin=None):
    completed = subprocess.run(
        [sys.executable, str(path), *map(str, args)], cwd=ROOT, input=stdin,
        capture_output=True, check=True,
        env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
    return json.loads(completed.stdout)


class Round073ClopenThresholdInverse(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = main.build_audit()
        cls.independent_result = independent.build_audit()

    def test_01_general_theorem_and_boundary(self):
        law = self.result["general_inverse_law"]
        self.assertEqual(self.result["claims"], ["B01-T186", "B01-T187"])
        self.assertTrue(law["B01-T186"]["arbitrary_cardinality"])
        self.assertFalse(law["B01-T186"]["whole_ambient_zero_direction_space_homeomorphic_to_K"])
        self.assertEqual(law["B01-T186"]["threshold_identity"],
                         "tau_M(iota(x))=sum_{x in C_lambda}a_lambda=tau(x)")
        self.assertTrue(law["B01-T187"]["countable_model"])
        self.assertFalse(law["B01-T187"]["nonmetrizable_arbitrary_lower_semicontinuous_targets_claimed"])
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T186", "B01-T187", "g_n(x)", "f_n=\\max", "非可度量化",
                      "不声称整个环境零方向状态空间", "任意有限标记坐标子集",
                      "1035", "16725", "663"):
            self.assertIn(token, text)
        self.assertNotIn("候选只激活有限多个标记坐标", text)

    def test_02_source_and_file_access_boundaries(self):
        source = MAIN_PATH.read_text(encoding="utf-8")
        independent_source = INDEPENDENT_PATH.read_text(encoding="utf-8")
        ast.parse(source)
        tree = ast.parse(independent_source)
        self.assertEqual(source.count('.open("xb")'), 1)
        self.assertNotIn("write_witness", independent_source)
        self.assertNotIn("--write-witness", independent_source)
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
        overlap = examples[0]["analysis"]
        self.assertEqual([row["threshold"] for row in overlap["points"]],
                         ["5/6", "17/6", "1/3", "7/3"])
        self.assertTrue(overlap["embedding_injective"])
        self.assertTrue(overlap["embedding_is_closed_homeomorphism_onto_image"])
        self.assertEqual(overlap["statistics"]["gap_identity_check_count"], 12)
        zero = examples[1]["analysis"]
        self.assertEqual([row["threshold"] for row in zero["points"]], ["0", "0"])
        self.assertEqual(zero["exact_optimal_embedded_points"], ["0", "1"])
        nested = examples[2]["analysis"]
        self.assertEqual(nested["points"][1]["threshold"], "125/42")
        self.assertEqual(nested["points"][-1]["threshold"], "5/2")

    def test_04_external_contract_and_rejections(self):
        target = {"schema": main.INPUT_SCHEMA, "coordinate_count": 1,
                  "certificates": [{"name": "left", "fixed": {"0": 0}, "weight": "3/7"}]}
        raw = main.canonical_bytes(target)
        for module in (main, independent):
            report = module.analyze_input_bytes(raw)
            self.assertEqual(report["status"], "PASS")
            self.assertEqual([p["threshold"] for p in report["result"]["points"]],
                             ["3/7", "0"])
            self.assertFalse(report["solver_used"])
            bad_values = [
                {"schema": main.INPUT_SCHEMA, "coordinate_count": 1,
                 "certificates": [{"name": "bad", "fixed": {}, "weight": "-1"}]},
                {"schema": main.INPUT_SCHEMA, "coordinate_count": 1,
                 "certificates": [{"name": "bad", "fixed": {"1": 0}, "weight": "1"}]},
                {"schema": main.INPUT_SCHEMA, "coordinate_count": 1,
                 "certificates": [{"name": "bad", "fixed": {"0": 2}, "weight": "1"}]},
            ]
            for bad in bad_values:
                with self.assertRaises((AssertionError, ValueError)):
                    module.analyze_target(bad)
            with self.assertRaises(ValueError):
                module.analyze_input_bytes(b"not json")

    def test_05_separate_finite_target_census(self):
        census = self.result["finite_target_census"]
        self.assertEqual(census["target_count"], 93)
        self.assertEqual(census["point_count"], 345)
        self.assertEqual(census["gap_identity_check_count"], 1035)
        self.assertEqual(census["metric_approximation_check_count"], 16725)
        self.assertTrue(self.result["finite_target_census_is_separate"])
        self.assertEqual([row["target_count"] for row in census["per_size"]], [3, 9, 81])
        self.assertEqual([row["rows_sha256"] for row in census["per_size"]], [
            "fb8352cb35a3d839dbb3caaebf64586335473cd42dbc673d2654efda67983e9b",
            "349cb8fb626c82bc95fcc579ce377499ae59c4859fde6047c6f0cd8337ef7ec6",
            "1b742872d5d111ccde36e01de9eaea062dd389d52c126814aa93d6b3c385ae67",
        ])

    def test_06_infinite_clopen_series(self):
        audit = self.result["infinite_clopen_series"]
        self.assertEqual(audit["statistics"],
                         {"partial_sum_check_count": 663,
                          "cutoff_gap_check_count": 663,
                          "cylinder_check_count": 48})
        jump = audit["cantor_jump"]
        self.assertTrue(jump["lower_semicontinuous"])
        self.assertFalse(jump["upper_semicontinuous"])
        self.assertEqual(jump["rows"][0]["full_threshold"], "0")
        self.assertEqual(jump["rows"][1]["full_threshold"], "1")
        nested = audit["nested_infinite"]
        self.assertEqual(nested["rows"][0]["full_threshold"], "infinity")
        self.assertEqual(nested["rows"][0]["partial_sums"][-1], "16")
        self.assertEqual(nested["rows"][4]["full_threshold"], "4")
        binary = audit["binary_address_value"]["rows"]
        self.assertEqual([row["full_threshold"] for row in binary], ["0", "1", "2/3"])
        self.assertEqual(binary[1]["partial_sums"][-1], "65535/65536")
        self.assertEqual(binary[2]["partial_sums"][-1], "21845/32768")

    def test_07_metric_envelope_and_simple_approximation(self):
        example = self.result["metric_approximation_example"]
        self.assertEqual(len(example["steps"]), 4)
        self.assertEqual(example["steps"][-1]["g_n"], ["0", "1/3", "3/2", "2"])
        self.assertEqual(example["steps"][-1]["f_n"], ["0", "13/48", "23/16", "31/16"])
        self.assertTrue(example["general_clopen_partition_proof_required"])
        for size, values in ((0, (0,)), (1, (0, 2)), (2, (2, 0, 1, 0))):
            for module in (main, independent):
                certificate = module.metric_simple_certificate(size, values)
                self.assertEqual(certificate["steps"][-1]["g_n"],
                                 [str(main.Fraction(v)) for v in values])

    def test_08_independent_payload_is_byte_identical(self):
        self.assertEqual(main.canonical_bytes(self.result),
                         main.canonical_bytes(self.independent_result))
        self.assertEqual(main.audit_payload(self.result),
                         independent.audit_payload(self.independent_result))
        self.assertNotEqual(inspect.getsource(main.point_rows),
                            inspect.getsource(independent.point_rows))
        self.assertNotEqual(inspect.getsource(main.threshold_at),
                            inspect.getsource(independent.threshold_at))
        self.assertNotEqual(inspect.getsource(main.metric_simple_certificate),
                            inspect.getsource(independent.metric_simple_certificate))

    def test_09_cli_and_standard_input_external_analysis(self):
        expected = main.audit_payload(self.result)
        self.assertEqual(run_json(MAIN_PATH), expected)
        self.assertEqual(run_json(INDEPENDENT_PATH), expected)
        target = {"schema": main.INPUT_SCHEMA, "coordinate_count": 2,
                  "certificates": [{"name": "diagonal_free", "fixed": {"0": 1}, "weight": "2/5"}]}
        raw = main.canonical_bytes(target)
        with tempfile.TemporaryDirectory(prefix="branch01-round073-") as folder:
            external = Path(folder) / "target.json"
            external.write_bytes(raw)
            for endpoint in (MAIN_PATH, INDEPENDENT_PATH):
                file_report = run_json(endpoint, "--analyze", external)
                stdin_report = run_json(endpoint, "--analyze", "-", stdin=raw)
                self.assertEqual(file_report, stdin_report)
                self.assertEqual([p["threshold"] for p in file_report["result"]["points"]],
                                 ["0", "0", "2/5", "2/5"])
        if WITNESS.exists():
            for endpoint in (MAIN_PATH, INDEPENDENT_PATH):
                verified = run_json(endpoint, "--verify")
                replayed = run_json(endpoint, "--replay-read-only", WITNESS)
                self.assertEqual(verified["status"], "PASS")
                self.assertEqual(replayed["witness_sha256"], verified["witness_sha256"])

    def test_10_unique_witness_and_frozen_bytes(self):
        if not WITNESS.exists():
            self.skipTest("round-073 witness has not been created")
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, main.canonical_bytes(self.result))
        self.assertEqual(raw, independent.canonical_bytes(self.independent_result))
        self.assertEqual(main.read_witness(WITNESS), self.result)
        self.assertEqual(independent.read_witness(WITNESS), self.result)
        self.assertEqual(sha256(WITNESS), main.canonical_sha256(self.result))
        witnesses = list(ROOT.glob("见证/运输/*clopen-threshold-inverse*"))
        self.assertEqual(witnesses, [WITNESS])

    def test_11_previous_frozen_objects_and_round_boundary(self):
        frozen = {
            "src/typeb/transport/branch01_finite_inverse_realization.py":
                "cf86534d1db0e904e71ba6fbee3c2b60fc48b7abb8d1344f36d43209a3bd8073",
            "测试/只读分支01第072轮有限逆实现验证.py":
                "2e7cde67e6d079ba9ea5288d07f285f9f51eb22868b775165c83e9f2fc74f539",
            "文档/分支01/定理/横超射线值的有限逆实现.md":
                "ace987c7b312e1c4da9823f448193f17897db3fbf83e5aefcda1866f01727fde",
            "思维过程/分支01/第072轮-2026-12-14.md":
                "f471b823abe11e101db95fb196cfe50d30e3f0260516e2a8c8c947d7837c4395",
            "见证/运输/branch01-finite-inverse-realization.json":
                "6560d02e3adde5ff48d618a3b130d07477aef02664b06bdc095fca21bb23f254",
            "README.md": "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6",
        }
        for name, expected in frozen.items():
            self.assertEqual(sha256(ROOT / name), expected, name)
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse([p for p in ROOT.rglob("*") if "075" in p.name])
        self.assertFalse(list(ROOT.rglob("*.pyc")))
        self.assertFalse([p for p in ROOT.rglob("*") if p.name == "__pycache__"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
