"""Focused pre/post-witness tests for branch 01 round 077."""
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
MAIN_PATH = ROOT / "src/typeb/transport/branch01_nonsummable_validity.py"
INDEPENDENT_PATH = ROOT / "测试/只读分支01第077轮非可和有效边界验证.py"
WITNESS = ROOT / "见证/运输/branch01-nonsummable-validity.json"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的非可和有效边界.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True
main = load_module("branch01_round077_main", MAIN_PATH)
independent = load_module("branch01_round077_independent", INDEPENDENT_PATH)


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


class Round077NonsummableValidity(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = main.build_audit()
        cls.independent_result = independent.build()

    def test_01_general_theorem_and_boundaries(self):
        self.assertEqual(self.result["claims"], ["B01-T194", "B01-T195"])
        law = self.result["construction"]
        self.assertEqual(law["adaptive_cutoff"], "k_n=n+ceiling(n*c_n(s))")
        self.assertEqual(law["gap"], "c_n(s)")
        self.assertEqual(law["adaptive_time_ratio_bound"], "1/n")
        self.assertEqual(law["absolute_error_upper_bound"], "infinity in general")
        self.assertFalse(law["reads_saved_target"])
        self.assertFalse(law["solver_used"])
        decisions = self.result["decision_laws"]
        self.assertEqual(decisions["member_from_prefix_only"], "never safe")
        self.assertEqual(decisions["exact_yes_from_prefix_only"], "never safe")
        self.assertFalse(decisions["member_or_zero_eventually_decidable"])
        text = THEOREM.read_text(encoding="utf-8")
        for token in ("B01-T194", "B01-T195", "非可和不等于", "外部承诺",
                      "c_n(s)>L", "兼容扩展", "整段流的下限无界",
                      "k_n=n+\\lceil nc_n(s)\\rceil", "固定对角表的两类反例",
                      "任意输入无关固定截止表都失败", "H_j=j", "496", "第078轮"):
            self.assertIn(token, text)
        self.assertNotIn("非可和输入的每个状态阈值都是无限。", text)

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

    def test_03_exact_adaptive_identity_and_decisions(self):
        for module in (main, independent):
            view = {"schema": input_schema(module), "prefix_weights": ["1", "2/3"],
                    "active_prefix": [1, 1], "level": "1"}
            result = evaluate(module, view)
            self.assertEqual(result["prefix"]["threshold_lower"], "5/3")
            self.assertEqual(result["prefix"]["threshold_upper"], "infinity")
            self.assertEqual(result["visibility"]["absolute_level"], "nonmember")
            self.assertEqual(result["visibility"]["exact_sequence"], "no")
            cert = result["adaptive_sequence_certificate"]
            self.assertEqual(cert["time_exponent"], 6)
            self.assertEqual(cert["time"], "64")
            self.assertEqual(cert["gap"], "5/3")
            self.assertEqual(cert["base_cost"], "1475/192")
            self.assertEqual(cert["optimal_ray"], "449/64")
            self.assertEqual(cert["time_relative_ratio"], "5/192")
            self.assertEqual(cert["value_relative_ratio"], "320/1347")
            self.assertEqual(cert["absolute_error_upper_bound"], "infinity")
            diagonal = result["fixed_diagonal_certificate"]
            self.assertEqual(diagonal["time_exponent"], 2)
            self.assertEqual(diagonal["time_relative_ratio"], "5/12")
            zero = dict(view)
            zero["active_prefix"] = [0, 0]
            zero["level"] = "10"
            result = evaluate(module, zero)
            self.assertEqual(result["visibility"]["absolute_level"], "undetermined")
            self.assertEqual(result["visibility"]["exact_sequence"], "undetermined")
            self.assertFalse(result["prefix"]["finite_threshold_certified"])
            self.assertFalse(result["prefix"]["infinite_threshold_certified"])

    def test_04_exact_input_validation(self):
        for module in (main, independent):
            schema = input_schema(module)
            valid = {"schema": schema, "prefix_weights": ["1", "2/3"],
                     "active_prefix": [0, 1], "level": "1/2"}
            result = analyze_bytes(module, packed(module, valid))
            self.assertEqual(result["prefix"]["threshold_lower"], "2/3")
            bad_values = [
                {"schema": "wrong"}, {**valid, "extra": 1},
                {**valid, "prefix_weights": ["1"]},
                {**valid, "prefix_weights": ["0", "2/3"]},
                {**valid, "prefix_weights": ["-1", "2/3"]},
                {**valid, "prefix_weights": [0.5, "2/3"]},
                {**valid, "prefix_weights": [True, "2/3"]},
                {**valid, "active_prefix": [0, True]},
                {**valid, "active_prefix": [0, 2]},
                {**valid, "level": "-1/2"}, {**valid, "level": 0.5},
                {**valid, "tail_bound": "1"}, {**valid, "time_exponent": 2},
                {**valid, "prefix_weights": ["1/0", "2/3"]},
            ]
            for bad in bad_values:
                with self.assertRaises((AssertionError, ValueError)):
                    evaluate(module, bad)
            with self.assertRaises(ValueError):
                analyze_bytes(module, b"not json")
            with self.assertRaises((AssertionError, ValueError)):
                analyze_bytes(module, b'{"schema":"x","schema":"y"}')

    def test_05_separate_finite_nonsummable_view_census(self):
        census = self.result["finite_nonsummable_view_census"]
        expected = {
            "family_count": 4, "view_count": 124, "prefix_formula_check_count": 20,
            "adaptive_sequence_count": 124, "diagonal_sequence_count": 124,
            "adaptive_gap_identity_check_count": 124,
            "diagonal_gap_identity_check_count": 124,
            "adaptive_relative_bound_check_count": 240,
            "adaptive_exact_optimal_count": 20, "diagonal_exact_optimal_count": 20,
            "diagonal_one_over_n_time_failure_count": 41,
            "diagonal_one_over_n_value_failure_count": 76,
            "level_query_count": 496, "level_soundness_check_count": 992,
            "level_member": 0, "level_nonmember": 355, "level_undetermined": 141,
            "exact_visibility_yes": 0, "exact_visibility_no": 104,
            "exact_visibility_undetermined": 20,
            "compatibility_alternative_check_count": 248, "violation_count": 0,
            "all_rows_sha256": "f07011b7c648041bd432f5a68d89b17d1f0aea6f31722b020459d8622304f89c",
        }
        for name, value in expected.items():
            self.assertEqual(census[name], value, name)
        self.assertFalse(census["finite_views_replace_general_proof"])
        self.assertEqual([row["rows_sha256"] for row in census["per_family"]], [
            "02b165db5b6c918b0aef6f092c1abd2e00bc3f38c0c2cadc51e2f41010db59c2",
            "cfed43dbccff27f4f03f36d28681046581604a7fe5073486e34efde39a676145",
            "bfb95d5ba5699343410e4a2c663a2410c0a81f5ecd2bcb9484988d69ca3fa693",
            "7a7e8731aea345f135bde56c692d7243fcf57fbb5079e10771557c671f809fec",
        ])

    def test_06_sharp_streams_and_finite_thresholds(self):
        sharp = self.result["sharpness"]
        self.assertEqual(sharp["zero_threshold_undetermined_count"], 7)
        self.assertEqual(sharp["finite_member_undetermined_count"], 7)
        self.assertEqual(sharp["finite_support_boundary_undetermined_count"], 7)
        self.assertEqual(sharp["single_view_infinity_certificate_count"], 0)
        self.assertTrue(sharp["infinite_threshold_stream_has_unbounded_lower_bounds"])
        self.assertFalse(sharp["finite_prefix_can_validate_nonsummable_promise"])
        self.assertTrue(all(row["exact_answer"] == "undetermined"
                            for row in sharp["zero_threshold_rows"]))
        self.assertEqual([row["level_answer"] for row in sharp["infinite_threshold_rows"]],
                         ["undetermined"] * 4 + ["nonmember"] * 3)
        self.assertEqual([row["threshold_lower"]
                          for row in sharp["finite_threshold_infinite_support_rows"]],
                         ["0", "0", "1/2", "1/2", "3/4", "3/4", "7/8"])
        self.assertTrue(all(row["level_answer"] == "undetermined"
                            for row in sharp["finite_threshold_finite_support_rows"]))

    def test_07_nonuniformity_and_adaptive_recovery(self):
        nonuniform = self.result["nonuniformity"]
        self.assertEqual(nonuniform["unit_diagonal_time_limit"], "0")
        self.assertEqual(nonuniform["unit_diagonal_value_limit"], "1")
        self.assertEqual(nonuniform["exponential_diagonal_time_limit"], "infinity")
        self.assertEqual(nonuniform["sampled_schedule_count"], 4)
        self.assertEqual(nonuniform["sampled_schedule_certificate_count"], 16)
        self.assertFalse(nonuniform["fixed_diagonal_is_universally_consistent"])
        self.assertFalse(nonuniform["input_independent_fixed_schedule_is_universally_consistent"])
        for row in nonuniform["arbitrary_fixed_schedule_rows"]:
            self.assertGreaterEqual(main.Fraction(row["time_ratio"]), row["stage"])
            self.assertGreaterEqual(main.Fraction(row["value_ratio"]), row["stage"])
        for family in ("unit", "exponential_4"):
            for n in range(1, 5):
                result = main.analyze_target(main.family_view(family, n, 2 ** n - 1))
                cert = result["adaptive_sequence_certificate"]
                self.assertLessEqual(main.Fraction(cert["time_relative_ratio"]), main.Fraction(1, n))
                self.assertLessEqual(main.Fraction(cert["value_relative_ratio"]), main.Fraction(1, n))

    def test_08_independent_payload_is_byte_identical(self):
        self.assertEqual(packed(main, self.result), packed(independent, self.independent_result))
        self.assertEqual(main.audit_payload(self.result), independent.payload(self.independent_result))
        for left, right in (("normalize_view", "normalize"), ("family_view", "make_view"),
                            ("finite_nonsummable_view_census", "census"),
                            ("sharpness_certificates", "sharpness"),
                            ("nonuniformity_certificates", "nonuniformity")):
            self.assertNotEqual(inspect.getsource(getattr(main, left)),
                                inspect.getsource(getattr(independent, right)), left)

    def test_09_cli_file_and_standard_input_external_analysis(self):
        expected = main.audit_payload(self.result)
        self.assertEqual(run_json(MAIN_PATH), expected)
        self.assertEqual(run_json(INDEPENDENT_PATH), expected)
        self.assertEqual(run_json(MAIN_PATH, "--audit"), expected)
        self.assertEqual(run_json(INDEPENDENT_PATH, "--audit"), expected)
        target = main.family_view("unit", 3, 0b101, main.Fraction(3, 2))
        raw = main.canonical_bytes(target)
        with tempfile.TemporaryDirectory(prefix="branch01-round077-") as folder:
            external = Path(folder) / "target.json"
            external.write_bytes(raw)
            for endpoint in (MAIN_PATH, INDEPENDENT_PATH):
                file_raw = run_raw(endpoint, "--analyze", external)
                stdin_raw = run_raw(endpoint, "--analyze", "-", stdin=raw)
                flag_raw = run_raw(endpoint, "--stdin", stdin=raw)
                self.assertEqual(file_raw, stdin_raw)
                self.assertEqual(file_raw, flag_raw)
                report = json.loads(file_raw)
                self.assertEqual(report["prefix"]["threshold_lower"], "2")
                self.assertEqual(report["visibility"]["absolute_level"], "nonmember")
        if WITNESS.exists():
            for endpoint in (MAIN_PATH, INDEPENDENT_PATH):
                self.assertEqual(run_json(endpoint, "--verify"), expected)
                self.assertEqual(run_json(endpoint, "--replay", "--witness", WITNESS), expected)

    def test_10_unique_witness_and_frozen_bytes(self):
        if not WITNESS.exists():
            self.skipTest("round-077 witness has not been created")
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, packed(main, self.result))
        self.assertEqual(raw, packed(independent, self.independent_result))
        self.assertEqual(main.read_witness(WITNESS), self.result)
        self.assertEqual(independent.read_witness(WITNESS), self.result)
        self.assertEqual(sha256(WITNESS), hashlib.sha256(packed(main, self.result)).hexdigest())
        self.assertEqual(list(ROOT.glob("见证/运输/*nonsummable-validity*")), [WITNESS])
        main.verify_witness(main.read_witness(WITNESS))

    def test_11_previous_frozen_objects_and_round_boundary(self):
        frozen = {
            "src/typeb/transport/branch01_summable_tail_modulus.py":
                "3135ba148ae2ab3a2e37b8265fc839f519cc1d6255f77bbae672051773c5f5a0",
            "测试/只读分支01第076轮可和尾界模验证.py":
                "ce6c9afd434f1ba70888138c257f60f2f0025d121b1232ea0e290b75acce30d0",
            "文档/分支01/定理/横超射线值的可和尾界模.md":
                "eb9d27fa505e66cb9bab28aad7fa754e25fe74d0a47e0ebc30e1beedd6066b28",
            "思维过程/分支01/第076轮-2026-12-14.md":
                "1d54342d29383536fceb6a2a8090fc103a324b950fe1e0c8312ea7a704b5691c",
            "见证/运输/branch01-summable-tail-modulus.json":
                "cab62258c6e6cc2cf4b492ab8355a2847c836c889f22c326ca6a7922920340f5",
            "README.md": "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6",
        }
        for name, expected in frozen.items():
            self.assertEqual(sha256(ROOT / name), expected, name)
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse([p for p in ROOT.rglob("*") if "079" in p.name])
        self.assertFalse(list(ROOT.rglob("*.pyc")))
        self.assertFalse([p for p in ROOT.rglob("*") if p.name == "__pycache__"])

    def test_12_cumulative_claim_registry(self):
        text = REGISTRY.read_text(encoding="utf-8")
        through = int(re.search(r"(?m)^  through_round: (\d+)$", text).group(1))
        count = int(re.search(r"(?m)^  claim_count: (\d+)$", text).group(1))
        claims = re.findall(r"(?m)^  - id: (B01-T\d+)$", text)
        self.assertEqual(claims[:193], [f"B01-T{i:03d}" for i in range(1, 194)])
        if through == 76:
            self.assertEqual(count, 193)
            self.assertEqual(len(claims), 193)
        elif through == 77:
            self.assertEqual(count, 195)
            self.assertEqual(claims, [f"B01-T{i:03d}" for i in range(1, 196)])
            self.assertIn("round077_direct_predecessor_round: 76", text)
            self.assertIn("path: 见证/运输/branch01-nonsummable-validity.json", text)
            self.assertTrue(WITNESS.exists())
            self.assertIn(f"sha256: {sha256(WITNESS)}", text)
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
