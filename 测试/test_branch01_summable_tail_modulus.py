"""Focused pre/post-witness tests for branch 01 round 076."""
import ast
import hashlib
import importlib.util
import inspect
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
MAIN_PATH = ROOT / "src/typeb/transport/branch01_summable_tail_modulus.py"
INDEPENDENT_PATH = ROOT / "测试/只读分支01第076轮可和尾界模验证.py"
WITNESS = ROOT / "见证/运输/branch01-summable-tail-modulus.json"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的可和尾界模.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True
main = load_module("branch01_round076_main", MAIN_PATH)
independent = load_module("branch01_round076_independent", INDEPENDENT_PATH)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def packed(module, value):
    return module.canonical_bytes(value) if hasattr(module, "canonical_bytes") else module.packed(value)


def evaluate(module, value):
    return module.analyze_target(value) if hasattr(module, "analyze_target") else module.evaluate(value)


def analyze_bytes(module, value):
    return module.analyze_input_bytes(value) if hasattr(module, "analyze_input_bytes") else module.analyze_bytes(value)


def input_schema(module):
    return module.INPUT_SCHEMA if hasattr(module, "INPUT_SCHEMA") else module.IN_SCHEMA


def run_raw(path, *args, stdin=None):
    return subprocess.run(
        [sys.executable, str(path), *map(str, args)], cwd=ROOT, input=stdin,
        capture_output=True, check=True,
        env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}).stdout


def run_json(path, *args, stdin=None):
    return json.loads(run_raw(path, *args, stdin=stdin))


class Round076SummableTailModulus(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = main.build_audit()
        cls.independent_result = independent.build()

    def test_01_general_theorem_and_boundaries(self):
        self.assertEqual(self.result["claims"], ["B01-T192", "B01-T193"])
        law = self.result["construction"]
        self.assertEqual(law["gap"], "c_n(s)")
        self.assertTrue(law["prefix_and_cutoff_decoupled"])
        self.assertFalse(law["reads_saved_target"])
        self.assertFalse(law["solver_used"])
        decisions = self.result["decision_laws"]
        self.assertEqual(decisions["member"], "c_n(s)+R_n <= L")
        self.assertEqual(decisions["nonmember"], "c_n(s) > L")
        self.assertFalse(decisions["zero_and_boundary_decision_promised"])
        self.assertTrue(decisions["off_boundary_eventual_decision"])
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T192", "B01-T193", "双参数有限构造",
                      "d_{2^k}(S_{n,k})=c_n(s)", "0\\le c(s)-d_{2^k}(S_{n,k})\\le R_n",
                      "有限视图本身不能验证", "只知道“可和”不足以", "undetermined",
                      "边界未定不是实现懒惰", "不承诺最终可判定", "第077轮", "496"):
            self.assertIn(token, text)
        self.assertNotIn("全部精确问题在任意无限输入上可判定。", text)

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
        for function in (main.build_audit, independent.build):
            construction = inspect.getsource(function)
            self.assertNotIn("read_bytes", construction)
            self.assertNotIn("read_text", construction)
            self.assertNotIn("open(", construction)
        self.assertFalse(self.result["construction"]["reads_saved_target"])
        self.assertFalse(self.result["construction"]["solver_used"])

    def test_03_exact_sequence_identities_and_decoupling(self):
        threshold = main.Fraction(1, 2)
        total = main.Fraction(5, 2)
        tail = main.Fraction(3, 4)
        row = main.sequence_certificate(threshold, total, tail, 4)
        self.assertEqual(row["gap"], "1/2")
        self.assertEqual(row["base_cost"], "73/16")
        self.assertEqual(row["optimal_ray"], "81/16")
        self.assertEqual(row["time_relative_ratio"], "1/32")
        self.assertEqual(row["value_relative_ratio"], "8/81")
        self.assertEqual(row["threshold_minus_gap_absolute_bound"], "3/4")
        zero = main.sequence_certificate(main.Fraction(0), total, tail, 4)
        self.assertTrue(zero["exact_optimal"])
        for module in (main, independent):
            base = {"schema": input_schema(module), "prefix_weights": ["1", "1/2", "1/4"],
                    "active_prefix": [1, 0, 1], "tail_bound": "1/4",
                    "level": "5/4", "time_exponent": 2}
            result = evaluate(module, base)
            self.assertEqual(result["sequence_certificate"]["gap"], "5/4")
            self.assertEqual(result["prefix"]["threshold_upper"], "3/2")
            changed = dict(base)
            changed["time_exponent"] = 4
            later = evaluate(module, changed)
            self.assertEqual(later["prefix"]["threshold_lower"], "5/4")
            self.assertEqual(later["sequence_certificate"]["gap"], "5/4")
            self.assertEqual(later["sequence_certificate"]["time_relative_ratio"], "5/64")

    def test_04_exact_input_validation(self):
        for module in (main, independent):
            schema = input_schema(module)
            valid = {"schema": schema, "prefix_weights": ["1", "2/3"],
                     "active_prefix": [0, 1], "tail_bound": "1/9",
                     "level": "1/2", "time_exponent": 3}
            result = analyze_bytes(module, packed(module, valid))
            self.assertEqual(result["prefix"]["threshold_lower"], "2/3")
            bad_values = [
                {"schema": "wrong"},
                {**valid, "extra": 1},
                {**valid, "prefix_weights": ["1"]},
                {**valid, "prefix_weights": ["-1", "2/3"]},
                {**valid, "prefix_weights": [0.5, "2/3"]},
                {**valid, "prefix_weights": [True, "2/3"]},
                {**valid, "active_prefix": [0, True]},
                {**valid, "active_prefix": [0, 2]},
                {**valid, "tail_bound": "-1"},
                {**valid, "tail_bound": 0.5},
                {**valid, "level": "-1/2"},
                {**valid, "time_exponent": -1},
                {**valid, "time_exponent": 1.0},
                {**valid, "time_exponent": True},
                {**valid, "tail_bound": "1/0"},
            ]
            for bad in bad_values:
                with self.assertRaises((AssertionError, ValueError)):
                    evaluate(module, bad)
            with self.assertRaises(ValueError):
                analyze_bytes(module, b"not json")
            with self.assertRaises((AssertionError, ValueError)):
                analyze_bytes(module, b'{"schema":"x","schema":"y"}')

    def test_05_separate_finite_tail_view_census(self):
        census = self.result["finite_tail_view_census"]
        expected = {
            "family_count": 4, "view_count": 124, "sequence_certificate_count": 496,
            "exact_optimal_certificate_count": 80, "relative_bound_check_count": 992,
            "level_query_count": 496, "level_endpoint_check_count": 992,
            "threshold_endpoint_check_count": 248,
            "exact_visibility_endpoint_check_count": 248,
            "exact_visibility_yes": 5, "exact_visibility_no": 104,
            "exact_visibility_undetermined": 15, "level_member": 206,
            "level_nonmember": 248, "level_undetermined": 42, "violation_count": 0,
            "all_rows_sha256": "b50ae0601562e9c18c9d6f326502031fd1417ab12517c09c0c24e3588da6816d",
        }
        for name, value in expected.items():
            self.assertEqual(census[name], value, name)
        self.assertFalse(census["finite_views_replace_general_proof"])
        self.assertEqual([row["rows_sha256"] for row in census["per_family"]], [
            "315c2e8ced07877a75ac242a808e5eeb769722edbb851a616bcc54b08606e660",
            "dce01f37540b344b0c4162128c41cba0dc12be9de8a5433671b934f828d4f3b6",
            "925daab68f2594804e796865724a16c32f7efadeb2bf3237396497a20464cb3a",
            "9264faab21f93161376af6409cfc4ff0934e2d1b03e64771cc0e00b6891e6af6",
        ])

    def test_06_sharpness_and_no_modulus_certificates(self):
        sharp = self.result["sharpness"]
        self.assertEqual(sharp["zero_limit_undetermined_count"], 7)
        self.assertEqual(sharp["boundary_undetermined_count"], 7)
        self.assertTrue(sharp["unbounded_error_without_tail_modulus"])
        self.assertFalse(sharp["zero_threshold_decision_promised"])
        self.assertFalse(sharp["boundary_decision_promised"])
        self.assertFalse(sharp["finite_prefix_can_certify_infinite_tail_bound"])
        self.assertTrue(all(row["exact_sequence"] == "undetermined"
                            for row in sharp["zero_limit_rows"]))
        self.assertEqual([row["exact_sequence"] for row in sharp["nonzero_detection_rows"]],
                         ["undetermined"] + ["no"] * 6)
        self.assertEqual([row["answer"] for row in sharp["below_boundary_rows"]],
                         ["undetermined", "undetermined"] + ["member"] * 5)
        self.assertEqual([row["answer"] for row in sharp["above_boundary_rows"]],
                         ["undetermined"] + ["nonmember"] * 6)
        self.assertEqual([row["active_tail_state_threshold"] for row in sharp["no_tail_modulus_rows"]],
                         ["1", "5", "25"])

    def test_07_external_examples_and_diagonal_relative_bounds(self):
        examples = self.result["external_examples"]
        self.assertEqual([row["name"] for row in examples],
                         ["boundary", "member", "nonmember", "zero_tail",
                          "zero_tail_positive", "slack_tail"])
        self.assertEqual([row["result"]["visibility"]["absolute_level"] for row in examples],
                         ["undetermined", "member", "nonmember", "member", "nonmember", "undetermined"])
        self.assertEqual(examples[3]["result"]["visibility"]["exact_sequence"], "yes")
        self.assertEqual(examples[4]["result"]["visibility"]["exact_sequence"], "no")
        self.assertEqual(examples[5]["result"]["prefix"]["threshold_interval_width"], "1/3")
        for n in range(1, 7):
            result = main.analyze_target(main.geometric_view(2, n, 0b101, main.Fraction(2), n))
            certificate = result["sequence_certificate"]
            self.assertLessEqual(main.Fraction(certificate["time_relative_ratio"]),
                                 main.Fraction(2, 2 ** n))
            self.assertLessEqual(main.Fraction(certificate["value_relative_ratio"]),
                                 main.Fraction(2) / (n + 1 + main.Fraction(1, 2 ** n)))

    def test_08_independent_payload_is_byte_identical(self):
        self.assertEqual(packed(main, self.result), packed(independent, self.independent_result))
        self.assertEqual(main.audit_payload(self.result), independent.payload(self.independent_result))
        for left, right in (("normalize_view", "normalize"), ("geometric_view", "geometric"),
                            ("finite_tail_view_census", "census"),
                            ("sharpness_certificates", "sharpness")):
            self.assertNotEqual(inspect.getsource(getattr(main, left)),
                                inspect.getsource(getattr(independent, right)), left)

    def test_09_cli_file_and_standard_input_external_analysis(self):
        expected = main.audit_payload(self.result)
        self.assertEqual(run_json(MAIN_PATH), expected)
        self.assertEqual(run_json(INDEPENDENT_PATH), expected)
        self.assertEqual(run_json(MAIN_PATH, "--audit"), expected)
        self.assertEqual(run_json(INDEPENDENT_PATH, "--audit"), expected)
        target = main.geometric_view(2, 3, 0b101, main.Fraction(5, 4), 2)
        raw = main.canonical_bytes(target)
        with tempfile.TemporaryDirectory(prefix="branch01-round076-") as folder:
            external = Path(folder) / "target.json"
            external.write_bytes(raw)
            for endpoint in (MAIN_PATH, INDEPENDENT_PATH):
                file_raw = run_raw(endpoint, "--analyze", external)
                stdin_raw = run_raw(endpoint, "--analyze", "-", stdin=raw)
                flag_raw = run_raw(endpoint, "--stdin", stdin=raw)
                self.assertEqual(file_raw, stdin_raw)
                self.assertEqual(file_raw, flag_raw)
                report = json.loads(file_raw)
                self.assertEqual(report["prefix"]["threshold_lower"], "5/4")
                self.assertEqual(report["visibility"]["absolute_level"], "undetermined")
        if WITNESS.exists():
            for endpoint in (MAIN_PATH, INDEPENDENT_PATH):
                self.assertEqual(run_json(endpoint, "--verify"), expected)
                self.assertEqual(run_json(endpoint, "--replay", "--witness", WITNESS), expected)

    def test_10_unique_witness_and_frozen_bytes(self):
        if not WITNESS.exists():
            self.skipTest("round-076 witness has not been created")
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, packed(main, self.result))
        self.assertEqual(raw, packed(independent, self.independent_result))
        self.assertEqual(main.read_witness(WITNESS), self.result)
        self.assertEqual(independent.read_witness(WITNESS), self.result)
        self.assertEqual(sha256(WITNESS), hashlib.sha256(packed(main, self.result)).hexdigest())
        self.assertEqual(list(ROOT.glob("见证/运输/*summable-tail-modulus*")), [WITNESS])
        main.verify_witness(main.read_witness(WITNESS))

    def test_11_previous_frozen_objects_and_round_boundary(self):
        frozen = {
            "src/typeb/transport/branch01_finite_coordinate_sequence.py":
                "9bde54f324c01b2a01c651fd6aac1f28adb3b4a2541013aa2b3b69d0a9371065",
            "测试/只读分支01第075轮有限坐标序列可见性验证.py":
                "536cf8d572d9771949c89c53ee48a188f4d27567ac57990e762366687a62ea90",
            "文档/分支01/定理/横超射线值的有限坐标序列可见性.md":
                "3e00390645d3d7dae3cc8cf17160cfa63e57d64ee32b0d7fb6a917c95e749474",
            "思维过程/分支01/第075轮-2026-12-14.md":
                "c92314ba71161037382a927bfbdd54d066d8a698770a0559587b24ded95839eb",
            "见证/运输/branch01-finite-coordinate-sequence.json":
                "07fe3c69a49e999652281d4546a7a31eba29f8666b3c17c754b20c29dc6d9285",
            "README.md": "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6",
        }
        for name, expected in frozen.items():
            self.assertEqual(sha256(ROOT / name), expected, name)
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse([p for p in ROOT.rglob("*") if "078" in p.name])
        self.assertFalse(list(ROOT.rglob("*.pyc")))
        self.assertFalse([p for p in ROOT.rglob("*") if p.name == "__pycache__"])

    def test_12_cumulative_claim_registry(self):
        text = REGISTRY.read_text(encoding="utf-8")
        through = int(re.search(r"(?m)^  through_round: (\d+)$", text).group(1))
        count = int(re.search(r"(?m)^  claim_count: (\d+)$", text).group(1))
        claims = re.findall(r"(?m)^  - id: (B01-T\d+)$", text)
        self.assertEqual(claims[:191], [f"B01-T{i:03d}" for i in range(1, 192)])
        if through == 75:
            self.assertEqual(count, 191)
            self.assertEqual(len(claims), 191)
        elif through == 76:
            self.assertEqual(count, 193)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 194)])
            self.assertIn("round076_direct_predecessor_round: 75", text)
            self.assertIn("path: 见证/运输/branch01-summable-tail-modulus.json", text)
            self.assertTrue(WITNESS.exists())
            self.assertIn(f"sha256: {sha256(WITNESS)}", text)
        elif through == 77:
            self.assertEqual(count, 195)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 196)])
            self.assertIn("round077_direct_predecessor_round: 76", text)
            self.assertIn("path: 见证/运输/branch01-nonsummable-validity.json", text)
            current_witness = ROOT / "见证/运输/branch01-nonsummable-validity.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 78:
            self.assertEqual(count, 197)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 198)])
            self.assertIn("round078_direct_predecessor_round: 77", text)
            self.assertIn("path: 见证/运输/branch01-composition-visibility.json", text)
            current_witness = ROOT / "见证/运输/branch01-composition-visibility.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 79:
            self.assertEqual(count, 199)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 200)])
            self.assertIn("round079_direct_predecessor_round: 78", text)
            self.assertIn("path: 见证/运输/branch01-path-cover-visibility.json", text)
            current_witness = ROOT / "见证/运输/branch01-path-cover-visibility.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 80:
            self.assertEqual(count, 201)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 202)])
            self.assertIn("round080_direct_predecessor_round: 79", text)
            self.assertIn("path: 见证/运输/branch01-unified-observation-gateway.json", text)
            current_witness = ROOT / "见证/运输/branch01-unified-observation-gateway.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 81:
            self.assertEqual(count, 203)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 204)])
            self.assertIn("round081_direct_predecessor_round: 80", text)
            self.assertIn("path: 见证/运输/branch01-finite-sharp-decision.json", text)
            current_witness = ROOT / "见证/运输/branch01-finite-sharp-decision.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 82:
            self.assertEqual(count, 205)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 206)])
            self.assertIn("round082_direct_predecessor_round: 81", text)
            self.assertIn("path: 见证/运输/branch01-certificate-composition.json", text)
            current_witness = ROOT / "见证/运输/branch01-certificate-composition.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 83:
            self.assertEqual(count, 207)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 208)])
            self.assertIn("round083_direct_predecessor_round: 82", text)
            self.assertIn("path: 见证/运输/branch01-incremental-refinement.json", text)
            current_witness = ROOT / "见证/运输/branch01-incremental-refinement.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 84:
            self.assertEqual(count, 209)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 210)])
            self.assertIn("round084_direct_predecessor_round: 83", text)
            self.assertIn("path: 见证/运输/branch01-finite-composite-transport.json", text)
            current_witness = ROOT / "见证/运输/branch01-finite-composite-transport.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 85:
            self.assertEqual(count, 211)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 212)])
            self.assertIn("round085_direct_predecessor_round: 84", text)
            self.assertIn("path: 见证/运输/branch01-stale-cutoff-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-stale-cutoff-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 86:
            self.assertEqual(count, 213)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 214)])
            self.assertIn("round086_direct_predecessor_round: 85", text)
            self.assertIn("path: 见证/运输/branch01-algebraic-tail-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-algebraic-tail-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 87:
            self.assertEqual(count, 215)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 216)])
            self.assertIn("round087_direct_predecessor_round: 86", text)
            self.assertIn("path: 见证/运输/branch01-general-algebraic-tail.json", text)
            current_witness = ROOT / "见证/运输/branch01-general-algebraic-tail.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 88:
            self.assertEqual(count, 217)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 218)])
            self.assertIn("round088_direct_predecessor_round: 87", text)
            self.assertIn("path: 见证/运输/branch01-heterogeneous-algebraic-tail.json", text)
            current_witness = ROOT / "见证/运输/branch01-heterogeneous-algebraic-tail.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 89:
            self.assertEqual(count, 219)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 220)])
            self.assertIn("round089_direct_predecessor_round: 88", text)
            self.assertIn("path: 见证/运输/branch01-common-time-recovery-modulus.json", text)
            current_witness = ROOT / "见证/运输/branch01-common-time-recovery-modulus.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 90:
            self.assertEqual(count, 221)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 222)])
            self.assertIn("round090_direct_predecessor_round: 89", text)
            self.assertIn("path: 见证/运输/branch01-joint-recovery-patterns.json", text)
            current_witness = ROOT / "见证/运输/branch01-joint-recovery-patterns.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 91:
            self.assertEqual(count, 223)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 224)])
            self.assertIn("round091_direct_predecessor_round: 90", text)
            self.assertIn("path: 见证/运输/branch01-certified-recovery-observation.json", text)
            current_witness = ROOT / "见证/运输/branch01-certified-recovery-observation.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 92:
            self.assertEqual(count, 225)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 226)])
            self.assertIn("round092_direct_predecessor_round: 91", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-phases.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-phases.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 93:
            self.assertEqual(count, 227)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 228)])
            self.assertIn("round093_direct_predecessor_round: 92", text)
            self.assertIn("path: 见证/运输/branch01-exact-recovery-limsup-triples.json", text)
            current_witness = ROOT / "见证/运输/branch01-exact-recovery-limsup-triples.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 94:
            self.assertEqual(count, 229)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 230)])
            self.assertIn("round094_direct_predecessor_round: 93", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-value-projections.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-value-projections.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 95:
            self.assertEqual(count, 231)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 232)])
            self.assertIn("round095_direct_predecessor_round: 94", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-joint-regions.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-joint-regions.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 96:
            self.assertEqual(count, 233)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 234)])
            self.assertIn("round096_direct_predecessor_round: 95", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-interval-regions.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-interval-regions.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 97:
            self.assertEqual(count, 235)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 236)])
            self.assertIn("round097_direct_predecessor_round: 96", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-interval-projections.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-interval-projections.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 98:
            self.assertEqual(count, 237)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 238)])
            self.assertIn("round098_direct_predecessor_round: 97", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-interval-pair-projections.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-interval-pair-projections.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 99:
            self.assertEqual(count, 239)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 240)])
            self.assertIn("round099_direct_predecessor_round: 98", text)
            self.assertIn("path: 见证/运输/branch01-recovery-limsup-realization-fibers.json", text)
            current_witness = ROOT / "见证/运输/branch01-recovery-limsup-realization-fibers.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 100:
            self.assertEqual(count, 241)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 242)])
            self.assertIn("round100_direct_predecessor_round: 99", text)
            self.assertIn("path: 见证/运输/branch01-independent-time-envelope.json", text)
            current_witness = ROOT / "见证/运输/branch01-independent-time-envelope.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 101:
            self.assertEqual(count, 243)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 244)])
            self.assertIn("round101_direct_predecessor_round: 100", text)
            self.assertIn("path: 见证/运输/branch01-local-value-shifted-time.json", text)
            current_witness = ROOT / "见证/运输/branch01-local-value-shifted-time.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 102:
            self.assertEqual(count, 245)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 246)])
            self.assertIn("round102_direct_predecessor_round: 101", text)
            self.assertIn("path: 见证/运输/branch01-independent-time-synchronization.json", text)
            current_witness = ROOT / "见证/运输/branch01-independent-time-synchronization.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 103:
            self.assertEqual(count, 247)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 248)])
            self.assertIn("round103_direct_predecessor_round: 102", text)
            self.assertIn("path: 见证/运输/branch01-real-order-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-real-order-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 104:
            self.assertEqual(count, 249)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 250)])
            self.assertIn("round104_direct_predecessor_round: 103", text)
            self.assertIn("path: 见证/运输/branch01-mixed-real-order-classification.json", text)
            current_witness = ROOT / "见证/运输/branch01-mixed-real-order-classification.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 105:
            self.assertEqual(count, 251)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 252)])
            self.assertIn("round105_direct_predecessor_round: 104", text)
            self.assertIn("path: 见证/运输/branch01-log-algebraic-tail-foundation.json", text)
            current_witness = ROOT / "见证/运输/branch01-log-algebraic-tail-foundation.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 106:
            self.assertEqual(count, 253)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 254)])
            self.assertIn("round106_direct_predecessor_round: 105", text)
            self.assertIn("path: 见证/运输/branch01-log-tail-recovery-uniqueness.json", text)
            current_witness = ROOT / "见证/运输/branch01-log-tail-recovery-uniqueness.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 107:
            self.assertEqual(count, 255)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 256)])
            self.assertIn("round107_direct_predecessor_round: 106", text)
            self.assertIn("path: 见证/运输/branch01-iterated-log-tail-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-iterated-log-tail-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 108:
            self.assertEqual(count, 257)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 258)])
            self.assertIn("round108_direct_predecessor_round: 107", text)
            self.assertIn("path: 见证/运输/branch01-finite-log-tower-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-finite-log-tower-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 109:
            self.assertEqual(count, 259)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 260)])
            self.assertIn("round109_direct_predecessor_round: 108", text)
            self.assertIn("path: 见证/运输/branch01-weighted-log-tower-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-weighted-log-tower-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 110:
            self.assertEqual(count, 261)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 262)])
            self.assertIn("round110_direct_predecessor_round: 109", text)
            self.assertIn("path: 见证/运输/branch01-critical-log-tower-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-critical-log-tower-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 111:
            self.assertEqual(count, 263)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 264)])
            self.assertIn("round111_direct_predecessor_round: 110", text)
            self.assertIn("path: 见证/运输/branch01-signed-log-tower-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-signed-log-tower-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 112:
            self.assertEqual(count, 265)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 266)])
            self.assertIn("round112_direct_predecessor_round: 111", text)
            self.assertIn("path: 见证/运输/branch01-nonnegative-signed-tower-recovery.json", text)
            current_witness = ROOT / "见证/运输/branch01-nonnegative-signed-tower-recovery.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 113:
            self.assertEqual(count, 267)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 268)])
            self.assertIn("round113_direct_predecessor_round: 112", text)
            self.assertIn("path: 见证/运输/branch01-zero-order-initial-factor-correction.json", text)
            current_witness = ROOT / "见证/运输/branch01-zero-order-initial-factor-correction.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 114:
            self.assertEqual(count, 269)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 270)])
            self.assertIn("round114_direct_predecessor_round: 113", text)
            self.assertIn("path: 见证/运输/branch01-all-real-order-terminal-growth.json", text)
            current_witness = ROOT / "见证/运输/branch01-all-real-order-terminal-growth.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 115:
            self.assertEqual(count, 271)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 272)])
            self.assertIn("round115_direct_predecessor_round: 114", text)
            self.assertIn("path: 见证/运输/branch01-independent-time-scalarization.json", text)
            current_witness = ROOT / "见证/运输/branch01-independent-time-scalarization.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 116:
            self.assertEqual(count, 273)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 274)])
            self.assertIn("round116_direct_predecessor_round: 115", text)
            self.assertIn("path: 见证/运输/branch01-independent-time-cost-allocation.json", text)
            current_witness = ROOT / "见证/运输/branch01-independent-time-cost-allocation.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 117:
            self.assertEqual(count, 275)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 276)])
            self.assertIn("round117_direct_predecessor_round: 116", text)
            self.assertIn("path: 见证/运输/branch01-zero-residual-allocation-fiber.json", text)
            current_witness = ROOT / "见证/运输/branch01-zero-residual-allocation-fiber.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 118:
            self.assertEqual(count, 277)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 278)])
            self.assertIn("round118_direct_predecessor_round: 117", text)
            self.assertIn("path: 见证/运输/branch01-zero-residual-allocation-face-lattice.json", text)
            current_witness = ROOT / "见证/运输/branch01-zero-residual-allocation-face-lattice.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 119:
            self.assertEqual(count, 279)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 280)])
            self.assertIn("round119_direct_predecessor_round: 118", text)
            self.assertIn("path: 见证/运输/branch01-zero-residual-allocation-normal-fan.json", text)
            current_witness = ROOT / "见证/运输/branch01-zero-residual-allocation-normal-fan.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        elif through == 120:
            self.assertEqual(count, 281)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 282)])
            self.assertIn("round120_direct_predecessor_round: 119", text)
            self.assertIn("path: 见证/运输/branch01-zero-residual-allocation-essential-fan.json", text)
            current_witness = ROOT / "见证/运输/branch01-zero-residual-allocation-essential-fan.json"
            self.assertTrue(current_witness.exists())
            self.assertIn(f"sha256: {sha256(current_witness)}", text)
        else:
            self.fail(f"unexpected registry boundary: {through}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
