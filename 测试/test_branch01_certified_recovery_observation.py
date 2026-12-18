from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

sys.dont_write_bytecode = True
from typeb.transport import branch01_certified_recovery_observation as subject

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT.parent
INDEPENDENT_PATH = ROOT / "测试/只读分支01第091轮可认证恢复观测验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的可认证恢复观测与三值判定.md"
RECORD = ROOT / "思维过程/分支01/第091轮-2026-12-15.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_WITNESS = "7660009568ff82d7c8ce613ad899f028604506633515a144852b8b763b10f0c5"
EXPECTED_CENSUS_ROWS = "5d0319eb23ad387ddfb2bae01f10918abe943647c22143c9f6603403cd641337"
EXPECTED_REALIZATION_ROWS = "efa7227a739b66266b3955203bbea2eb4bb26723528765bf2d61896d13e45afb"
EXPECTED_PREFIX_ROWS = "db1cded9c9163abef898365a3154c5b175f8f1da0628bd2536ef9f9846a099d8"
EXPECTED_EXTERNAL_ROWS = "2bc65dfa942b648e29c61afaf85c1b5fae07db6ea46b2385dab6241be8b5e52f"
ROOT_README = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND090 = {
    "src/typeb/transport/branch01_joint_recovery_patterns.py":
        "5c28eefd62882483fc5967753cc481bd467fd0e2dba2ad0c75e5e59c481aa2e9",
    "测试/只读分支01第090轮联合恢复模式验证.py":
        "6ce6e0a8208693e0b94633a5bfa3268a2d23ab5beca5aa2cc67fe1352cf896e8",
    "文档/分支01/定理/横超射线值的绝对—时间—值恢复联合模式.md":
        "196b90028d3dee8d01dc54ab5762f697d38600bdf0d942c88e821a718fe08824",
    "思维过程/分支01/第090轮-2026-12-15.md":
        "307bb13587f343a020902227647725fd657bb59b9f6f0c7708fd7a004dcae11d",
    "见证/运输/branch01-joint-recovery-patterns.json": subject.PREVIOUS_WITNESS_SHA256,
}
ROUND090_COMPATIBLE_TEST = "6d91020a162d6208f3e259965b0379c5ea527c90ee4d2c79c81b1a0f63a5454e"
ENV = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONPATH": str(ROOT / "src")}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load_independent():
    spec = importlib.util.spec_from_file_location("round091_test_independent", INDEPENDENT_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class CertifiedRecoveryObservationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.dont_write_bytecode = True
        cls.audit = subject.build_audit()
        cls.census = cls.audit["certificate_state_census"]
        cls.realizations = cls.audit["certificate_realization_certificates"]
        cls.prefixes = cls.audit["finite_prefix_invariance_audit"]

    def run_cli(self, endpoint, *args, raw=None):
        completed = subprocess.run(
            [sys.executable, "-B", str(endpoint), *map(str, args)],
            cwd=ROOT, env=ENV, input=raw, capture_output=True, timeout=180,
        )
        self.assertEqual(completed.returncode, 0, completed.stderr.decode())
        self.assertEqual(completed.stderr, b"")
        return completed.stdout

    def certs(self, A="free", V="free", T="free", bounds=None):
        return subject.state_certificates({"A": A, "V": V, "T": T}, bounds)

    def answers(self, certificates):
        result = subject.analyze_target(subject.make_query(certificates=certificates))
        return {name: result["answers"][name]["answer"] for name in subject.PROPERTIES}

    def test_01_theorem_record_and_research_boundaries(self):
        theorem = THEOREM.read_text(encoding="utf-8")
        record = RECORD.read_text(encoding="utf-8")
        for token in (
            "B01-T222", "B01-T223", "最强可靠三值回答", "有限前缀不变性",
            "零上极限证书", "正下极限证书", "undetermined", "contradiction",
            "A1V0T0、A1V0T1", "A0V1T0、A0V1T1", "安全整数缩放", "不替代",
            "第066轮", "不自动开始第092轮", "有限目标审计",
            "typeb.branch01.certified-recovery-observation-query.v1",
        ):
            self.assertIn(token, theorem)
        for token in (
            "开始分支01第091轮", "唯一正式见证尚未创建", "不能在未通过前当作已登记成果",
            "不集中执行全仓测试", "NO_GIT_METADATA: local commit not performed",
            "元数据命名不准确", "有限样本只核对代数恒等式", "不是唯一正式见证",
        ):
            self.assertIn(token, record)

    def test_02_source_access_solver_and_dual_algorithm_constraints(self):
        main_source = Path(subject.__file__).read_text(encoding="utf-8")
        independent_source = INDEPENDENT_PATH.read_text(encoding="utf-8")
        ast.parse(main_source)
        ast.parse(independent_source)
        self.assertEqual(main_source.count('WITNESS.open("xb")'), 1)
        self.assertNotIn("--force", main_source)
        self.assertNotIn("--force", independent_source)
        for forbidden in ("scipy", "ortools", "z3", "sympy", "np.linalg"):
            self.assertNotIn(forbidden, main_source)
            self.assertNotIn(forbidden, independent_source)
        self.assertIn("from typeb.transport import branch01_joint_recovery_patterns as base", main_source)
        self.assertNotIn("import typeb", independent_source)
        self.assertNotIn("from typeb", independent_source)
        self.assertIn("只读分支01第090轮联合恢复模式验证.py", independent_source)
        self.assertNotIn("--write-witness", independent_source)
        self.assertNotIn('open("xb")', independent_source)
        self.assertIn("while answer < value:", independent_source)
        build_source = main_source.split("def build_audit():", 1)[1].split("def main", 1)[0]
        self.assertNotIn("read_witness", build_source)
        self.assertNotIn("read_bytes", build_source)
        ordinary = main_source.split("def analyze_target(query):", 1)[1].split(
            "def analyze_input_bytes", 1)[0]
        self.assertNotIn("read_witness", ordinary)
        self.assertNotIn("read_bytes", ordinary)
        construction = self.audit["construction"]
        self.assertTrue(construction["main_reuses_round090_pure_prefix_analysis"])
        self.assertTrue(construction["independent_reuses_round090_non_typeb_prefix_analysis"])
        self.assertTrue(construction["main_pattern_filter_and_integer_scaling"])
        self.assertTrue(construction["independent_bitmask_propagation_and_integer_ceiling_scan"])
        self.assertNotIn("independent_bitmask_propagation_and_reverse_witness_scan", construction)
        self.assertFalse(construction["reads_saved_round091_target"])
        self.assertFalse(construction["solver_used"])
        self.assertTrue(construction["finite_target_audit_separately_named"])
        self.assertTrue(construction["realization_certificate_audit_separately_named"])
        self.assertTrue(construction["finite_prefix_audit_separately_named"])
        self.assertFalse(construction["finite_samples_used_as_general_limit_proof"])

    def test_03_strict_schema_dual_analysis_and_invalid_inputs(self):
        independent = load_independent()
        result = subject.analyze_target(subject.sample_query())
        other = independent.analyze_target(subject.sample_query())
        self.assertEqual(subject.canonical_bytes(result), independent.canonical_bytes(other))
        self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
        valid = subject.sample_query()
        invalid = [
            dict(valid, schema="wrong"), dict(valid, extra=0), dict(valid, components=[]),
            dict(valid, level=True), dict(valid, level="-1"), dict(valid, stages={}),
            dict(valid, certificates=[]), dict(valid, certificates={}),
        ]
        duplicate = subject.sample_query()
        duplicate["components"][1]["component"] = "a"
        invalid.append(duplicate)
        for name in subject.PROPERTIES:
            query = subject.sample_query()
            del query["certificates"][name]
            invalid.append(query)
            query = subject.sample_query()
            query["certificates"][name]["unknown"] = 0
            invalid.append(query)
            for field, bad in (("zero_limsup", 1), ("zero_limsup", None),
                               ("positive_limsup_lower_bound", 0),
                               ("positive_limsup_lower_bound", True),
                               ("positive_limsup_lower_bound", 1.0),
                               ("positive_limsup_lower_bound", "1/0")):
                query = subject.sample_query()
                query["certificates"][name][field] = bad
                invalid.append(query)
        for query in invalid:
            with self.assertRaises(ValueError):
                subject.analyze_target(query)
            with self.assertRaises(ValueError):
                independent.analyze_target(query)
        raw = subject.canonical_bytes(valid)
        malformed = [
            raw.replace(b'"level":"1"', b'"level":"1","level":"1"'),
            raw.replace(b'"zero_limsup":false', b'"zero_limsup":false,"zero_limsup":false', 1),
            raw.replace(b'"order":1', b'"order":1.0', 1),
            raw.replace(b'"zero_limsup":false', b'"zero_limsup":1.0', 1),
            b"\xff", b'{"schema":NaN}', b"[]",
        ]
        for value in malformed:
            with self.assertRaises(ValueError):
                subject.analyze_input_bytes(value)
            with self.assertRaises(ValueError):
                independent.analyze_input_bytes(value)
        invalid_audit = self.audit["invalid_input_audit"]
        self.assertEqual(invalid_audit["invalid_input_count"], 73)
        self.assertEqual(invalid_audit["rejected_count"], 73)
        self.assertEqual(invalid_audit["violation_count"], 0)
        self.assertTrue(all(row["rejected"] for row in invalid_audit["rows"]))

    def test_04_four_local_states_and_complete_64_row_census(self):
        independent = load_independent()
        for states in itertools.product(subject.STATE_NAMES, repeat=3):
            certificates = self.certs(*states)
            query = subject.make_query(certificates=certificates, components=(("a", 2),))
            main = subject.analyze_target(query)
            other = independent.analyze_target(query)
            self.assertEqual(subject.canonical_bytes(main), independent.canonical_bytes(other))
            self.assertEqual([main["certificate_states"][name] for name in subject.PROPERTIES],
                             list(states))
        counts = self.census["counts"]
        expected = {
            "observation_count": 64, "consistent_count": 24, "contradiction_count": 40,
            "consistent_answer_checks": 72, "possible_pattern_occurrence_count": 48,
            "state_free_count": 48, "state_zero_count": 48,
            "state_positive_count": 48, "state_contradictory_count": 48,
            "violation_count": 0,
        }
        for key, value in expected.items():
            self.assertEqual(counts[key], value, key)
        self.assertEqual(len(self.census["rows"]), 64)
        self.assertEqual(self.census["rows_sha256"], EXPECTED_CENSUS_ROWS)
        self.assertTrue(self.census["all_four_local_states_per_property_covered"])
        self.assertFalse(self.census["finite_pattern_filter_replaces_general_proof"])

    def test_05_strongest_answers_and_cross_property_sharpening(self):
        cases = [
            (self.certs(), {"A": "undetermined", "V": "undetermined", "T": "undetermined"}),
            (self.certs(A="zero"), {"A": "yes", "V": "yes", "T": "undetermined"}),
            (self.certs(V="positive"), {"A": "no", "V": "no", "T": "undetermined"}),
            (self.certs(T="positive"), {"A": "undetermined", "V": "undetermined", "T": "no"}),
            (self.certs(V="zero", T="zero"), {"A": "undetermined", "V": "yes", "T": "yes"}),
            (self.certs(V="zero", T="positive"), {"A": "undetermined", "V": "yes", "T": "no"}),
            (self.certs(A="positive", V="zero", T="zero"),
             {"A": "no", "V": "yes", "T": "yes"}),
            (self.certs(A="zero", T="positive"), {"A": "yes", "V": "yes", "T": "no"}),
            (self.certs(A="zero", V="zero", T="zero"), {"A": "yes", "V": "yes", "T": "yes"}),
            (self.certs(A="positive", V="positive", T="positive"),
             {"A": "no", "V": "no", "T": "no"}),
        ]
        for certificates, expected in cases:
            self.assertEqual(self.answers(certificates), expected)
        sharpened = subject.analyze_target(subject.make_query(certificates=self.certs(A="zero")))
        self.assertTrue(sharpened["answers"]["V"]["cross_property_sharpened"])
        self.assertFalse(sharpened["answers"]["A"]["cross_property_sharpened"])
        undetermined = subject.analyze_target(subject.make_query(
            certificates=self.certs(V="zero", T="zero")))
        answer = undetermined["answers"]["A"]
        self.assertEqual(answer["answer"], "undetermined")
        self.assertEqual((answer["no_witness_pattern"], answer["yes_witness_pattern"]),
                         ("A0V1T1", "A1V1T1"))

    def test_06_all_six_patterns_with_arbitrary_positive_rational_bounds(self):
        independent = load_independent()
        bounds = {"A": "101/7", "V": "203/5", "T": "307/9"}
        selections = [
            ("A0V0T0", self.certs(A="positive", V="positive", T="positive", bounds=bounds)),
            ("A0V0T1", self.certs(A="positive", V="positive", T="zero", bounds=bounds)),
            ("A0V1T0", self.certs(A="positive", V="zero", T="positive", bounds=bounds)),
            ("A0V1T1", self.certs(A="positive", V="zero", T="zero", bounds=bounds)),
            ("A1V1T0", self.certs(A="zero", V="zero", T="positive", bounds=bounds)),
            ("A1V1T1", self.certs(A="zero", V="zero", T="zero", bounds=bounds)),
        ]
        for key, certificates in selections:
            for order in subject.ORDERS:
                query = subject.make_query(certificates=certificates, components=(("a", order),))
                main = subject.analyze_target(query)
                other = independent.analyze_target(query)
                self.assertEqual(subject.canonical_bytes(main), independent.canonical_bytes(other))
                self.assertEqual(main["possible_pattern_keys"], [key])
                realization = main["pattern_realizations"][0]
                self.assertTrue(realization["all_supplied_certificates_satisfied"])
                self.assertTrue(realization["scale_is_safe_not_necessarily_minimal"])
                for name in subject.PROPERTIES:
                    value = realization["error_limsup"][name]
                    lower = main["certificates"][name]["positive_limsup_lower_bound"]
                    if main["certificates"][name]["zero_limsup"]:
                        self.assertEqual(value, "0")
                    if lower is not None:
                        self.assertTrue(value == "infinity" or Fraction(value) >= Fraction(lower))
                for n in (1, 2, 3):
                    common_time, gap = subject.realization_law_values(realization, n)
                    self.assertGreaterEqual(common_time, 0)
                    self.assertGreaterEqual(gap, 0)
        counts = self.realizations["counts"]
        self.assertEqual(counts["realization_family_count"], 192)
        self.assertEqual(counts["analytic_limsup_certificate_count"], 576)
        self.assertEqual(counts["finite_law_row_count"], 576)
        self.assertEqual(counts["pointwise_law_identity_count"], 2304)
        self.assertEqual(counts["violation_count"], 0)
        self.assertEqual(self.realizations["rows_sha256"], EXPECTED_REALIZATION_ROWS)
        self.assertFalse(self.realizations["finite_law_rows_replace_limsup_proof"])
        self.assertTrue(self.realizations["limits_proved_by_analytic_limsup_formulas"])

    def test_07_minimal_contradiction_cores_are_not_ordinary_no(self):
        local = subject.analyze_target(subject.make_query(
            certificates=self.certs(A="contradictory")))
        self.assertEqual(local["observation_status"], "contradiction")
        self.assertEqual(local["contradiction_cores"], [["A.zero", "A.positive"]])
        cross = subject.analyze_target(subject.make_query(
            certificates=self.certs(A="zero", V="positive")))
        self.assertEqual(cross["observation_status"], "contradiction")
        self.assertEqual(cross["contradiction_cores"], [["A.zero", "V.positive"]])
        for result in (local, cross):
            for name in subject.PROPERTIES:
                self.assertEqual(result["answers"][name]["answer"], "not_applicable")
        ordinary_no = subject.analyze_target(subject.make_query(
            certificates=self.certs(V="positive")))
        self.assertEqual(ordinary_no["observation_status"], "consistent")
        self.assertEqual(ordinary_no["answers"]["V"]["answer"], "no")

        def allowed(literals):
            answer = []
            for pattern in subject.PATTERNS:
                if all(pattern["bits"][literal.split(".")[0]] ==
                       (1 if literal.endswith("zero") else 0) for literal in literals):
                    answer.append(pattern["key"])
            return answer

        contradiction_rows = [row for row in self.census["rows"] if row["status"] == "contradiction"]
        self.assertEqual(len(contradiction_rows), 40)
        for row in contradiction_rows:
            self.assertTrue(row["contradiction_cores"])
            for core in row["contradiction_cores"]:
                self.assertEqual(allowed(core), [])
                for index in range(len(core)):
                    self.assertTrue(allowed(core[:index] + core[index + 1:]))
        self.assertFalse(self.audit["boundaries"]["contradiction_means_ordinary_nonrecovery"])

    def test_08_finite_prefix_invariance_and_no_prefix_limit_inference(self):
        counts = self.prefixes["counts"]
        self.assertEqual(counts["prefixed_observation_count"], 96)
        self.assertEqual(counts["semantic_invariance_check_count"], 192)
        self.assertEqual(counts["free_observation_undetermined_answer_count"], 12)
        self.assertEqual(counts["violation_count"], 0)
        self.assertEqual(self.prefixes["rows_sha256"], EXPECTED_PREFIX_ROWS)
        self.assertTrue(self.prefixes["finite_prefix_changes_no_limsup_certificate"])
        self.assertFalse(self.prefixes["finite_prefix_alone_decides_a_limit"])
        prefixes = [
            [],
            [subject.stage([("a", 0), ("b", 0)], 0)],
            [subject.stage([("a", 1), ("b", "1/2")], 0)],
            [subject.stage([("a", 100), ("b", 0)], 1),
             subject.stage([("a", 0), ("b", 0)], 0),
             subject.stage([("a", "1/7"), ("b", "2/9")], 19)],
        ]
        for stages in prefixes:
            result = subject.analyze_target(subject.make_query(stages=stages))
            self.assertEqual(result["finite_prefix"]["stage_count"], len(stages))
            self.assertFalse(result["finite_prefix"]["finite_prefix_proves_recovery_limits"])
            self.assertTrue(all(result["answers"][name]["answer"] == "undetermined"
                                for name in subject.PROPERTIES))

    def test_09_external_examples_permutations_and_exact_scientific_notation(self):
        examples = self.audit["external_examples"]
        self.assertEqual(examples["row_count"], len(examples["rows"]), 14)
        self.assertEqual(examples["rows_sha256"], EXPECTED_EXTERNAL_ROWS)
        self.assertTrue(examples["component_record_and_certificate_order_permutation_invariant"])
        self.assertTrue(examples["empty_or_noisy_finite_prefix_alone_is_never_decisive"])
        rows = {row["name"]: row["result"] for row in examples["rows"]}
        self.assertEqual(set(rows), {
            "empty_free", "noisy_prefix_free", "absolute_zero", "value_positive",
            "time_positive", "value_and_time_zero", "value_zero_time_positive",
            "only_A0V1T1", "only_A1V1T0", "all_zero", "all_positive",
            "local_contradiction", "cross_contradiction", "large_exact_bounds",
        })
        large = rows["large_exact_bounds"]
        self.assertEqual(large["certificates"]["A"]["positive_limsup_lower_bound"], "100")
        self.assertEqual(large["certificates"]["V"]["positive_limsup_lower_bound"], "125/3")
        self.assertEqual(large["certificates"]["T"]["positive_limsup_lower_bound"], "17/2")
        self.assertEqual(large["pattern_realizations"][0]["scale"], "100")
        for row in examples["rows"]:
            result = row["result"]
            if result["observation_status"] == "consistent":
                for name in subject.PROPERTIES:
                    answer = result["answers"][name]
                    if answer["answer"] == "undetermined":
                        self.assertTrue(answer["yes_witness_pattern"])
                        self.assertTrue(answer["no_witness_pattern"])

    def test_10_independent_full_audit_byte_equality(self):
        independent = load_independent()
        other = independent.build_audit()
        self.assertEqual(independent.canonical_bytes(other), subject.canonical_bytes(self.audit))
        self.assertEqual(independent.canonical_bytes(independent.audit_payload(other)),
                         subject.canonical_bytes(subject.audit_payload(self.audit)))
        self.assertEqual(self.audit["status"], "PASS")
        self.assertEqual(self.audit["violation_count"], 0)
        self.assertEqual(len(subject.canonical_bytes(self.audit)), 249779)
        self.assertEqual(sha(subject.canonical_bytes(self.audit)), EXPECTED_WITNESS)
        print("FULL_AUDIT_EQUAL", independent.canonical_bytes(other) ==
              subject.canonical_bytes(self.audit))

    def test_11_external_routes_unique_witness_and_read_only_replay(self):
        raw = subject.canonical_bytes(subject.sample_query())
        expected = subject.canonical_bytes(subject.analyze_input_bytes(raw)) + b"\n"
        with tempfile.TemporaryDirectory(prefix="round091-test-") as folder:
            path = Path(folder) / "input.json"
            path.write_bytes(raw)
            outputs = [
                self.run_cli(Path(subject.__file__), "--analyze", path),
                self.run_cli(INDEPENDENT_PATH, "--analyze", path),
                self.run_cli(Path(subject.__file__), "--analyze", "-", raw=raw),
                self.run_cli(INDEPENDENT_PATH, "--analyze", "-", raw=raw),
            ]
        self.assertEqual(len(set(outputs)), 1)
        self.assertEqual(outputs[0], expected)
        decoded = json.loads(outputs[0])
        self.assertEqual(decoded["finite_prefix"]["stage_count"], 4)
        self.assertEqual(decoded["possible_pattern_keys"], ["A1V1T0", "A1V1T1"])
        if not subject.WITNESS.exists():
            self.skipTest("unique round-091 witness has not yet been created")
        saved = subject.read_witness()
        independent = load_independent()
        self.assertEqual(subject.canonical_bytes(saved), subject.canonical_bytes(self.audit))
        self.assertEqual(sha(subject.canonical_bytes(saved)), EXPECTED_WITNESS)
        replay_expected = subject.canonical_bytes(subject.audit_payload(saved)) + b"\n"
        replays = [
            self.run_cli(Path(subject.__file__), "--verify"),
            self.run_cli(INDEPENDENT_PATH, "--verify"),
            self.run_cli(Path(subject.__file__), "--replay-read-only"),
            self.run_cli(INDEPENDENT_PATH, "--replay-read-only"),
        ]
        self.assertTrue(all(output == replay_expected for output in replays))
        self.assertEqual(independent.read_witness(), saved)

    def test_12_registry_round090_frozen_and_static_boundaries(self):
        for relative, expected in ROUND090.items():
            self.assertEqual(sha((ROOT / relative).read_bytes()), expected, relative)
        self.assertEqual(sha((ROOT / "测试/test_branch01_joint_recovery_patterns.py").read_bytes()),
                         ROUND090_COMPATIBLE_TEST)
        self.assertEqual(sha((WORK / "round090-seal-summary.json").read_bytes()),
                         "432c4075f07bbe72e915a645abe2958a6fa7f5497f60cb1483ac0ba128f6da34")
        self.assertEqual(sha((WORK / "round090-postseal-readback.json").read_bytes()),
                         "c0aa07225a4a990168fdfdd60e8f8d02b910c6892c9224a9d6918e1ceacd9706")
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        claims = registry["claims"]
        snapshot = registry["snapshot"]
        self.assertIn(snapshot["through_round"], (90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120))
        if snapshot["through_round"] == 90:
            self.assertEqual(snapshot["claim_count"], len(claims), 221)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 222)])
            self.assertNotIn("round091_direct_predecessor_round", snapshot)
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 89)
        elif snapshot["through_round"] == 91:
            self.assertEqual(snapshot["claim_count"], len(claims), 223)
            self.assertEqual(snapshot["round091_direct_predecessor_round"], 90)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 224)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 90)
            for claim_id in ("B01-T222", "B01-T223"):
                row = claims[int(claim_id[-3:]) - 1]
                self.assertEqual(row["id"], claim_id)
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-certified-recovery-observation.json",
                    "sha256": EXPECTED_WITNESS,
                }])
        elif snapshot["through_round"] == 92:
            self.assertEqual(snapshot["claim_count"], len(claims), 225)
            self.assertEqual(snapshot["round092_direct_predecessor_round"], 91)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 226)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 91)
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-recovery-limsup-phases.json",
                    "sha256": "710d5aedf0f593698ad84b105639ac14e4ae15c71de772bc020b70cb3463b010",
                }])
        elif snapshot["through_round"] == 93:
            self.assertEqual(snapshot["claim_count"], len(claims), 227)
            self.assertEqual(snapshot["round093_direct_predecessor_round"], 92)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 228)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 92)
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-exact-recovery-limsup-triples.json",
                    "sha256": "bc629a82f0aa15ceda840f0067aa332183cfa10a81ad2684490ca1955a1317c6",
                }])
        elif snapshot["through_round"] == 94:
            self.assertEqual(snapshot["claim_count"], len(claims), 229)
            self.assertEqual(snapshot["round094_direct_predecessor_round"], 93)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 230)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 93)
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-recovery-limsup-value-projections.json",
                    "sha256": "707bf0d9c4e1d705eba2de7d40d9fe3cbe489bb2f365907ba6d8ffa463ff8890",
                }])
        elif snapshot["through_round"] == 95:
            self.assertEqual(snapshot["claim_count"], len(claims), 231)
            self.assertEqual(snapshot["round095_direct_predecessor_round"], 94)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 232)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 94)
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-recovery-limsup-joint-regions.json",
                    "sha256": "2e8e05ef12454d741c7059be66f9d10e6d4ccfd59089b0432455de90a0bec140",
                }])
        elif snapshot["through_round"] == 96:
            self.assertEqual(snapshot["claim_count"], len(claims), 233)
            self.assertEqual(snapshot["round096_direct_predecessor_round"], 95)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 234)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 95)
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-recovery-limsup-interval-regions.json",
                    "sha256": "0dd6d79e3b23f3d1d47a5adf3fe35d16b74adecc29de6f3f9ad35126e898bf06",
                }])
        elif snapshot["through_round"] == 97:
            self.assertEqual(snapshot["claim_count"], len(claims), 235)
            self.assertEqual(snapshot["round097_direct_predecessor_round"], 96)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 236)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 96)
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-recovery-limsup-interval-projections.json",
                    "sha256": "81bc853987df3c7b4b1ae4c162f35fef1d9a3258c1c29a685e6d1c8d0bd5702e",
                }])
        elif snapshot["through_round"] == 98:
            self.assertEqual(snapshot["claim_count"], len(claims), 237)
            self.assertEqual(snapshot["round098_direct_predecessor_round"], 97)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 238)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 97)
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-recovery-limsup-interval-pair-projections.json",
                    "sha256": "9ebadd94d3f0fb4e73aa5af6371aa57e849041d7a5f80379cb9114e7aca8caa8",
                }])
        elif snapshot["through_round"] == 99:
            self.assertEqual(snapshot["claim_count"], len(claims), 239)
            self.assertEqual(snapshot["round099_direct_predecessor_round"], 98)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 240)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 98)
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-recovery-limsup-realization-fibers.json",
                    "sha256": "6a2eece172e7f663aca764c488247161f00dd2540f2a2a2be888db249e2a3dc1",
                }])
        elif snapshot["through_round"] == 100:
            self.assertEqual(snapshot["claim_count"], len(claims), 241)
            self.assertEqual(snapshot["round100_direct_predecessor_round"], 99)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 242)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 99)
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-independent-time-envelope.json",
                    "sha256": "3597af436c7897698711cd26cc60d63502bd9f9d8ec0f536825da874886120f9",
                }])
        elif snapshot["through_round"] == 101:
            self.assertEqual(snapshot["claim_count"], len(claims), 243)
            self.assertEqual(len(snapshot), 591)
            self.assertEqual(snapshot["round101_direct_predecessor_round"], 100)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 244)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 100)
            self.assertTrue(snapshot["bounded_cost_local_value_shifted_time_equivalence_proved"])
            self.assertTrue(snapshot["positive_cost_stall_separates_local_and_shifted_recovery_from_T"])
            self.assertFalse(snapshot["shifted_time_modulus_replaces_extended_time_relative"])
            self.assertFalse(snapshot["local_value_shifted_time_exact_limsup_triples_classified"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-local-value-shifted-time.json",
                    "sha256": "649c65a31aaf42fb1eb70ff829b86360664a857c083c8c567c75e47e971beed7",
                }])
        elif snapshot["through_round"] == 102:
            self.assertEqual(snapshot["claim_count"], len(claims), 245)
            self.assertEqual(len(snapshot), 607)
            self.assertEqual(snapshot["round102_direct_predecessor_round"], 101)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 246)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 101)
            self.assertTrue(snapshot["positive_gap_fixed_cost_exact_transfer_iff_zero_residual_proved"])
            self.assertTrue(snapshot["cost_independent_universal_exact_transfer_iff_common_time_proved"])
            self.assertFalse(snapshot["independent_time_synchronization_exact_limsup_triples_classified"])
            self.assertFalse(snapshot["further_independent_time_projection_tower_authorized"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-independent-time-synchronization.json",
                    "sha256": "a2a053d93055b2bacfa00ef616063f67155df4c1c0f29e62fcf8298be519276f",
                }])
        elif snapshot["through_round"] == 103:
            self.assertEqual(snapshot["claim_count"], len(claims), 247)
            self.assertEqual(len(snapshot), 623)
            self.assertEqual(snapshot["round103_direct_predecessor_round"], 102)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 248)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 102)
            self.assertTrue(snapshot["all_positive_real_orders_covered_by_theorem"])
            self.assertTrue(snapshot["real_order_subunit_old_D_lower_bound_counterexample_proved"])
            self.assertFalse(snapshot["real_order_arbitrary_real_order_syntax_accepted"])
            self.assertFalse(snapshot["real_order_independent_component_times_covered"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-real-order-recovery.json",
                    "sha256": "97c464d04aea85389ace26369d3cf7fc103334d3950135059c83b5682520b022",
                }])
        elif snapshot["through_round"] == 104:
            self.assertEqual(snapshot["claim_count"], len(claims), 249)
            self.assertEqual(len(snapshot), 640)
            self.assertEqual(snapshot["round104_direct_predecessor_round"], 103)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 250)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 103)
            self.assertTrue(snapshot["mixed_order_global_sandwich_proved"])
            self.assertTrue(snapshot["mixed_order_adaptive_dual_rate_spectrum_proved"])
            self.assertFalse(snapshot["mixed_order_nonextreme_orders_enter_leading_constants"])
            self.assertFalse(snapshot["general_positive_rational_order_exact_cutoff_evaluator_implemented"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-mixed-real-order-classification.json",
                    "sha256": "a1d89be6a60e36afd0fa06c0e1c28afa3cd584863782af1e378c019c3453d871",
                }])
        elif snapshot["through_round"] == 105:
            self.assertEqual(snapshot["claim_count"], len(claims), 251)
            self.assertEqual(len(snapshot), 658)
            self.assertEqual(snapshot["round105_direct_predecessor_round"], 104)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 252)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 104)
            self.assertTrue(snapshot["log_algebraic_tail_product_closure_proved"])
            self.assertTrue(snapshot["log_algebraic_envelope_asymptotic_proved"])
            self.assertTrue(snapshot["log_recovery_modulus_zero_limit_criterion_proved"])
            self.assertTrue(snapshot["bounded_cost_old_modulus_equivalence_restored"])
            self.assertTrue(snapshot["unbounded_cost_old_modulus_counterexample_proved"])
            self.assertFalse(snapshot["log_algebraic_tail_arbitrary_sum_closure"])
            self.assertFalse(snapshot["generic_log_tail_exact_fold_evaluator_implemented"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-log-algebraic-tail-foundation.json",
                    "sha256": "c5508ef278d175a369b3e0a065083803d2f57760515d39b770d96e595124e4f3",
                }])
        elif snapshot["through_round"] == 106:
            self.assertEqual(snapshot["claim_count"], len(claims), 253)
            self.assertEqual(len(snapshot), 676)
            self.assertEqual(snapshot["round106_direct_predecessor_round"], 105)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 254)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 105)
            self.assertTrue(snapshot["log_tail_limsup_constant_transfer_proved"])
            self.assertTrue(snapshot["log_tail_arbitrary_sequence_phase_equivalence_proved"])
            self.assertTrue(snapshot["log_tail_candidate_two_exponent_uniqueness_proved"])
            self.assertTrue(snapshot["log_tail_lower_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["log_tail_upper_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["log_tail_old_algebraic_exact_embedding_preserved"])
            self.assertTrue(snapshot["log_tail_old_modulus_positive_log_failure_proved"])
            self.assertFalse(snapshot["log_tail_finite_query_limit_inference_used"])
            self.assertFalse(snapshot["log_tail_bounded_time_constant_transfer_claimed"])
            self.assertFalse(snapshot["log_tail_uniqueness_all_observables_claimed"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-log-tail-recovery-uniqueness.json",
                    "sha256": "c643226c63da0fe5fc27fc5c27994b2a058a6a870167a57ce4adcd84fde86e90",
                }])
        elif snapshot["through_round"] == 107:
            self.assertEqual(snapshot["claim_count"], len(claims), 255)
            self.assertEqual(len(snapshot), 697)
            self.assertEqual(snapshot["round107_direct_predecessor_round"], 106)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 256)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 106)
            self.assertTrue(snapshot["iterated_log_three_layer_dominance_proved"])
            self.assertTrue(snapshot["iterated_log_full_envelope_asymptotic_proved"])
            self.assertTrue(snapshot["iterated_log_second_layer_constant_independence_proved"])
            self.assertTrue(snapshot["iterated_log_constant_power_excludes_r_denominator"])
            self.assertTrue(snapshot["iterated_log_recovery_limsup_constant_transfer_proved"])
            self.assertTrue(snapshot["iterated_log_arbitrary_sequence_phase_equivalence_proved"])
            self.assertTrue(snapshot["iterated_log_three_exponent_unique_calibration_proved"])
            self.assertTrue(snapshot["iterated_log_lower_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["iterated_log_upper_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["iterated_log_round106_componentwise_embedding_proved"])
            self.assertTrue(snapshot["iterated_log_round106_law_only_embedding_distinguished"])
            self.assertTrue(snapshot["iterated_log_old_double_exponent_failure_proved"])
            self.assertFalse(snapshot["iterated_log_finite_query_limit_inference_used"])
            self.assertFalse(snapshot["iterated_log_bounded_time_constant_transfer_claimed"])
            self.assertFalse(snapshot["iterated_log_uniqueness_all_observables_claimed"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-iterated-log-tail-recovery.json",
                    "sha256": "44a04e193ce3e8ecb1d2ea0b135484bd5009edc53a37a274b631e6393c6d0aa1",
                }])
        elif snapshot["through_round"] == 108:
            self.assertEqual(snapshot["claim_count"], len(claims), 257)
            self.assertEqual(len(snapshot), 721)
            self.assertEqual(snapshot["round108_direct_predecessor_round"], 107)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 258)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 107)
            self.assertTrue(snapshot["finite_log_tower_arbitrary_finite_depth_dominance_proved"])
            self.assertTrue(snapshot["finite_log_tower_trailing_zero_canonicalization_proved"])
            self.assertTrue(snapshot["finite_log_tower_full_envelope_asymptotic_proved"])
            self.assertTrue(snapshot["finite_log_tower_deeper_levels_constant_independence_proved"])
            self.assertTrue(snapshot["finite_log_tower_canonical_constant_power_scope_proved"])
            self.assertFalse(snapshot["finite_log_tower_absolute_least_rational_power_claimed"])
            self.assertTrue(snapshot["finite_log_tower_recovery_limsup_constant_transfer_proved"])
            self.assertTrue(snapshot["finite_log_tower_arbitrary_sequence_phase_equivalence_proved"])
            self.assertTrue(snapshot["finite_log_tower_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["finite_log_tower_lower_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["finite_log_tower_upper_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["finite_log_tower_round107_componentwise_embedding_proved"])
            self.assertTrue(snapshot["finite_log_tower_round107_law_only_embedding_distinguished"])
            self.assertTrue(snapshot["finite_log_tower_fixed_depth_noncoverage_proved"])
            self.assertFalse(snapshot["finite_log_tower_finite_query_limit_inference_used"])
            self.assertFalse(snapshot["finite_log_tower_bounded_time_constant_transfer_claimed"])
            self.assertFalse(snapshot["finite_log_tower_uniqueness_all_observables_claimed"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-finite-log-tower-recovery.json",
                    "sha256": "cfebdc140fe0d2863bf46fdaede1994e2e2daac38c65e6aaaf419ca27a5ecca9",
                }])
        elif snapshot["through_round"] == 109:
            self.assertEqual(snapshot["claim_count"], len(claims), 259)
            self.assertEqual(len(snapshot), 750)
            self.assertEqual(snapshot["round109_direct_predecessor_round"], 108)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 260)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 108)
            self.assertTrue(snapshot["weighted_log_tower_arbitrary_positive_real_amplitudes_proved"])
            self.assertTrue(snapshot["weighted_log_tower_amplitude_independent_dominance_proved"])
            self.assertTrue(snapshot["weighted_log_tower_dominant_root_sum_proved"])
            self.assertTrue(snapshot["weighted_log_tower_equal_amplitude_constant_power_scope_proved"])
            self.assertFalse(snapshot["weighted_log_tower_nonuniform_single_radical_power_claimed"])
            self.assertFalse(snapshot["weighted_log_tower_general_rational_power_nonexistence_claimed"])
            self.assertTrue(snapshot["weighted_log_tower_amplitude_blind_recovery_modulus_proved"])
            self.assertTrue(snapshot["weighted_log_tower_recovery_limsup_constant_transfer_proved"])
            self.assertTrue(snapshot["weighted_log_tower_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["weighted_log_tower_two_explicit_amplitude_blind_separation_families_proved"])
            self.assertTrue(snapshot["weighted_log_tower_round108_unit_amplitude_embedding_proved"])
            self.assertTrue(snapshot["weighted_log_tower_component_decomposition_nonidentifiability_proved"])
            self.assertFalse(snapshot["weighted_log_tower_finite_query_limit_inference_used"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-weighted-log-tower-recovery.json",
                    "sha256": "93bc9c0e23c4f90a6b5fa7f7fd8665b304420c5826f69e38a1f72089aed71a71",
                }])
        elif snapshot["through_round"] == 110:
            self.assertEqual(snapshot["claim_count"], len(claims), 261)
            self.assertEqual(len(snapshot), 784)
            self.assertEqual(snapshot["round110_direct_predecessor_round"], 109)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 262)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 109)
            self.assertTrue(snapshot["critical_log_tower_nonnegative_real_orders_proved"])
            self.assertTrue(snapshot["critical_log_tower_zero_order_constant_tail_exact_envelope_proved"])
            self.assertTrue(snapshot["critical_log_tower_zero_order_nonzero_strict_convexity_proved"])
            self.assertTrue(snapshot["critical_log_tower_zero_order_pure_log_asymptotic_proved"])
            self.assertTrue(snapshot["critical_log_tower_complete_mixed_dominance_proved"])
            self.assertTrue(snapshot["critical_log_tower_zero_order_amplitude_sum_proved"])
            self.assertTrue(snapshot["critical_log_tower_positive_order_root_sum_preserved"])
            self.assertFalse(snapshot["critical_log_tower_zero_order_root_sum_used"])
            self.assertFalse(snapshot["critical_log_tower_positive_formula_substituted_at_zero"])
            self.assertTrue(snapshot["critical_log_tower_amplitude_blind_recovery_modulus_proved"])
            self.assertTrue(snapshot["critical_log_tower_recovery_limsup_constant_transfer_proved"])
            self.assertTrue(snapshot["critical_log_tower_candidate_unique_calibration_including_zero_order_proved"])
            self.assertTrue(snapshot["critical_log_tower_two_explicit_amplitude_blind_separation_families_proved"])
            self.assertTrue(snapshot["critical_log_tower_round109_positive_order_embedding_proved"])
            self.assertTrue(snapshot["critical_log_tower_component_decomposition_nonidentifiability_proved"])
            self.assertFalse(snapshot["critical_log_tower_finite_query_limit_inference_used"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-critical-log-tower-recovery.json",
                    "sha256": "d9101461a1ba34a7a47d723608dde6bf6d4bf66d281c059639f6933c4a087b0d",
                }])
        elif snapshot["through_round"] == 111:
            self.assertEqual(snapshot["claim_count"], len(claims), 263)
            self.assertEqual(len(snapshot), 819)
            self.assertEqual(snapshot["round111_direct_predecessor_round"], 110)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 264)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 110)
            self.assertTrue(snapshot["signed_log_tower_strictly_positive_real_orders_proved"])
            self.assertTrue(snapshot["signed_log_tower_arbitrary_real_log_powers_proved"])
            self.assertTrue(snapshot["signed_log_tower_eventual_monotonicity_proved"])
            self.assertTrue(snapshot["signed_log_tower_eventual_strict_convexity_proved"])
            self.assertTrue(snapshot["signed_log_tower_large_time_unique_continuous_global_minimizer_proved"])
            self.assertFalse(snapshot["signed_log_tower_integer_minimizer_uniqueness_claimed"])
            self.assertTrue(snapshot["signed_log_tower_complete_signed_mixed_dominance_proved"])
            self.assertTrue(snapshot["signed_log_tower_negative_first_exact_reciprocal_constant_power_proved"])
            self.assertTrue(snapshot["signed_log_tower_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["signed_log_tower_two_explicit_amplitude_blind_signed_separation_families_proved"])
            self.assertTrue(snapshot["signed_log_tower_round110_strictly_positive_nonnegative_embedding_proved"])
            self.assertTrue(snapshot["signed_log_tower_signed_nonidentifiability_pair_proved"])
            self.assertFalse(snapshot["signed_log_tower_finite_query_limit_inference_used"])
            self.assertFalse(snapshot["signed_log_tower_zero_order_covered"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-signed-log-tower-recovery.json",
                    "sha256": "942cc2b431adfe1afa20fd4dbcf406dc04daa8fd10ca0f8946b972166e5046df",
                }])
        elif snapshot["through_round"] == 112:
            self.assertEqual(snapshot["claim_count"], len(claims), 265)
            self.assertEqual(len(snapshot), 861)
            self.assertEqual(snapshot["round112_direct_predecessor_round"], 111)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 266)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 111)
            self.assertTrue(snapshot["nonnegative_signed_tower_all_nonnegative_real_orders_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_arbitrary_real_log_powers_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_zero_order_three_phase_transition_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_negative_first_Q_min_existence_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_negative_first_eventual_exact_affine_envelope_proved"])
            self.assertFalse(snapshot["nonnegative_signed_tower_general_Q_min_closed_form_claimed"])
            self.assertFalse(snapshot["nonnegative_signed_tower_general_Q_min_numeric_evaluation_used"])
            self.assertTrue(snapshot["nonnegative_signed_tower_positive_first_eventual_shape_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_zero_and_positive_three_tier_dominance_proved"])
            self.assertFalse(snapshot["nonnegative_signed_tower_zero_order_root_sum_used"])
            self.assertFalse(snapshot["nonnegative_signed_tower_nondecaying_raw_powers_enter_recovery_modulus"])
            self.assertTrue(snapshot["nonnegative_signed_tower_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_round111_strictly_positive_signed_embedding_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_zero_phase_nonidentifiability_proved"])
            self.assertFalse(snapshot["nonnegative_signed_tower_finite_query_limit_inference_used"])
            self.assertFalse(snapshot["nonnegative_signed_tower_negative_orders_covered"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-nonnegative-signed-tower-recovery.json",
                    "sha256": "acd4d7832d8622cf46ee961bdeb0b9198f9ce33952be17bf2c10200bf88abb1e",
                }])
        elif snapshot["through_round"] == 113:
            self.assertEqual(snapshot["claim_count"], len(claims), 267)
            self.assertEqual(len(snapshot), 907)
            self.assertEqual(snapshot["round113_direct_predecessor_round"], 112)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 268)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 112)
            self.assertTrue(snapshot["zero_order_initial_factor_all_nonpositive_q0_formula_proved"])
            self.assertTrue(snapshot["zero_order_initial_factor_all_nonpositive_exact_envelope_proved"])
            self.assertFalse(snapshot["zero_order_initial_factor_q0_equals_c_for_every_all_nonpositive_claimed"])
            self.assertTrue(snapshot["zero_order_initial_factor_first_level_only_q0_equals_c_proved"])
            self.assertTrue(snapshot["zero_order_initial_factor_deep_negative_q0_strictly_greater_than_c_proved"])
            self.assertTrue(snapshot["zero_order_initial_factor_standard_constant_corrected"])
            self.assertTrue(snapshot["zero_order_initial_factor_candidate_uniqueness_rechecked"])
            self.assertTrue(snapshot["zero_order_initial_factor_round110_embedding_rechecked"])
            self.assertTrue(snapshot["zero_order_initial_factor_round111_embedding_rechecked"])
            self.assertTrue(snapshot["zero_order_initial_factor_old_nonidentifiability_pair_retired"])
            self.assertTrue(snapshot["zero_order_initial_factor_replacement_nonidentifiability_pair_proved"])
            self.assertFalse(snapshot["round112_final_closure_is_complete_math_proof"])
            self.assertFalse(snapshot["zero_order_initial_factor_round112_witness_overwritten"])
            self.assertFalse(snapshot["zero_order_initial_factor_round112_claims_silently_rewritten"])
            self.assertFalse(snapshot["zero_order_initial_factor_round114_formal_objects_created"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-zero-order-initial-factor-correction.json",
                    "sha256": "c8142080800623db05e879a82285662dcf4f07fe1b9cb70128e1ef8268ef4426",
                }])
        elif snapshot["through_round"] == 114:
            self.assertEqual(snapshot["claim_count"], len(claims), 269)
            self.assertEqual(len(snapshot), 953)
            self.assertEqual(snapshot["round114_direct_predecessor_round"], 113)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 270)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 113)
            self.assertTrue(snapshot["all_real_order_negative_growth_log_asymptotic_proved"])
            self.assertTrue(snapshot["all_real_order_negative_Q_min_finite_positive_proved"])
            self.assertTrue(snapshot["all_real_order_negative_eventual_exact_affine_envelope_proved"])
            self.assertFalse(snapshot["all_real_order_negative_continuous_minimizer_uniqueness_claimed"])
            self.assertFalse(snapshot["all_real_order_negative_general_Q_min_closed_form_claimed"])
            self.assertTrue(snapshot["all_real_order_negative_all_nonpositive_q0_formula_proved"])
            self.assertTrue(snapshot["all_real_order_negative_all_nonpositive_exact_envelope_proved"])
            self.assertTrue(snapshot["all_real_order_negative_deep_initial_factors_preserved"])
            self.assertTrue(snapshot["all_real_order_terminal_linear_layer_unified"])
            self.assertTrue(snapshot["all_real_order_nonnegative_round113_embedding_exact"])
            self.assertTrue(snapshot["all_real_order_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["all_real_order_cross_order_exact_envelope_nonidentifiability_proved"])
            self.assertFalse(snapshot.get("all_real_order_algebraic_order_sign_identifiable_claimed"))
            self.assertFalse(snapshot.get("all_real_order_nonidentifiability_all_observables_claimed"))
            self.assertFalse(snapshot["all_real_order_round112_witness_overwritten"])
            self.assertFalse(snapshot["all_real_order_round113_witness_overwritten"])
            self.assertFalse(snapshot["all_real_order_round115_formal_objects_created"])
            for row in list(claims):
                if row.get("extends") is None:
                    continue
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-all-real-order-terminal-growth.json",
                    "sha256": "e19aa424ebda1a212a3326bb17880b6ed9c480ed1d5a7d534df83018b81a9f7a",
                }])
        elif snapshot["through_round"] == 115:
            self.assertEqual(snapshot["claim_count"], len(claims), 271)
            self.assertEqual(len(snapshot), 996)
            self.assertEqual(snapshot["round115_direct_predecessor_round"], 114)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 272)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 114)
            self.assertTrue(snapshot["independent_time_component_envelope_continuity_proved"])
            self.assertTrue(snapshot["independent_time_component_envelope_strict_increase_proved"])
            self.assertTrue(snapshot["independent_time_component_envelope_unboundedness_proved"])
            self.assertTrue(snapshot["independent_time_unique_common_time_scalarization_proved"])
            self.assertTrue(snapshot["independent_time_all_nonpositive_weighted_mean_proved"])
            self.assertTrue(snapshot["independent_time_deep_initial_factors_preserved"])
            self.assertTrue(snapshot["independent_time_all_nonpositive_all_time_ratio_proved"])
            self.assertTrue(snapshot["independent_time_round114_recovery_transfer_proved"])
            self.assertTrue(snapshot["independent_time_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["independent_time_fixed_cost_residual_criterion_proved"])
            self.assertTrue(snapshot["independent_time_universal_all_cost_iff_common_time_proved"])
            self.assertTrue(snapshot["all_real_order_round115_formal_objects_created"])
            self.assertFalse(snapshot["independent_time_general_symbolic_inverse_numerically_evaluated"])
            self.assertFalse(snapshot.get("independent_time_all_nonpositive_q0_equals_c_claimed"))
            self.assertFalse(snapshot.get("independent_time_fixed_cost_implies_universal_claimed"))
            self.assertFalse(snapshot.get("independent_time_zero_cost_implies_universal_claimed"))
            self.assertFalse(snapshot.get("independent_time_raw_vector_identifiable_claimed"))
            self.assertFalse(snapshot.get("independent_time_raw_modulus_identifiable_claimed"))
            self.assertFalse(snapshot.get("independent_time_nonidentifiability_all_observables_claimed"))
            self.assertFalse(snapshot["independent_time_round112_witness_overwritten"])
            self.assertFalse(snapshot["independent_time_round113_witness_overwritten"])
            self.assertFalse(snapshot["independent_time_round114_witness_overwritten"])
            self.assertFalse(snapshot["independent_time_round116_formal_objects_created"])
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-independent-time-scalarization.json",
                    "sha256": "d81c57386b09eb3f40c5e336597696eaef9b53af5a2f8d19430468126146de9c",
                }])
        elif snapshot["through_round"] == 116:
            self.assertEqual(snapshot["claim_count"], len(claims), 273)
            self.assertEqual(len(snapshot), 1037)
            self.assertEqual(snapshot["round116_direct_predecessor_round"], 115)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 274)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 115)
            self.assertTrue(snapshot["cost_allocation_finite_raw_interval_sharp_proved"])
            self.assertTrue(snapshot["cost_allocation_zero_time_cost_forcing_proved"])
            self.assertTrue(snapshot["cost_allocation_existence_criterion_proved"])
            self.assertTrue(snapshot["cost_allocation_all_positive_existence_proved"])
            self.assertTrue(snapshot["cost_allocation_two_term_formula_proved"])
            self.assertTrue(snapshot["cost_allocation_monotone_full_support_proved"])
            self.assertTrue(snapshot["cost_allocation_deep_initial_factors_preserved"])
            self.assertTrue(snapshot["cost_allocation_uniqueness_classified"])
            self.assertTrue(snapshot["cost_allocation_cost_vector_nonidentifiable"])
            self.assertTrue(snapshot["cost_allocation_support_nonidentifiable"])
            self.assertTrue(snapshot["cost_allocation_round115_full_result_embedding_exact"])
            self.assertTrue(snapshot["independent_time_round116_formal_objects_created"])
            self.assertFalse(snapshot.get("cost_allocation_nonidentifiability_all_observables_claimed"))
            self.assertFalse(snapshot.get("cost_allocation_zero_time_full_support_extension_claimed"))
            self.assertFalse(snapshot.get("cost_allocation_existence_implies_actual_claimed"))
            self.assertFalse(snapshot.get("cost_allocation_existence_implies_universal_claimed"))
            self.assertFalse(snapshot.get("cost_allocation_fixed_actual_existential_universal_conflated"))
            self.assertFalse(snapshot.get("cost_allocation_all_lossless_unique_claimed"))
            self.assertFalse(snapshot.get("cost_allocation_general_inverse_numerically_evaluated"))
            self.assertFalse(snapshot.get("cost_allocation_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("cost_allocation_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("cost_allocation_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("cost_allocation_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("cost_allocation_round117_formal_objects_created"))
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-independent-time-cost-allocation.json",
                    "sha256": "5c92e4c234ce13067f7f2dfa6236627307c73c265322f7cd0165c6e83e765bed",
                }])
        elif snapshot["through_round"] == 117:
            self.assertEqual(snapshot["claim_count"], len(claims), 275)
            self.assertEqual(len(snapshot), 1085)
            self.assertEqual(snapshot["round117_direct_predecessor_round"], 116)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 276)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 116)
            self.assertTrue(snapshot["allocation_fiber_complete_region_classification_proved"])
            self.assertTrue(snapshot["allocation_fiber_affine_dimension_classified"])
            self.assertTrue(snapshot["allocation_fiber_strict_interior_dimension_m_minus_two_proved"])
            self.assertTrue(snapshot["allocation_fiber_zero_time_components_excluded_from_dimension"])
            self.assertTrue(snapshot["allocation_fiber_extreme_support_at_most_two_proved"])
            self.assertTrue(snapshot["allocation_fiber_single_component_extreme_points_included"])
            self.assertTrue(snapshot["allocation_fiber_cross_time_pair_extreme_points_included"])
            self.assertTrue(snapshot["allocation_fiber_extreme_point_completeness_proved"])
            self.assertTrue(snapshot["allocation_fiber_extreme_point_convex_hull_proved"])
            self.assertTrue(snapshot["allocation_fiber_caratheodory_m_minus_one_bound_proved"])
            self.assertTrue(snapshot["allocation_fiber_support_structure_classified"])
            self.assertTrue(snapshot["allocation_fiber_exact_face_peeling_certified"])
            self.assertTrue(snapshot["allocation_fiber_standard_two_extreme_points_certified"])
            self.assertTrue(snapshot["allocation_fiber_standard_full_support_decomposition_certified"])
            self.assertTrue(snapshot["allocation_fiber_general_symbolic_boundaries_conditional"])
            self.assertTrue(snapshot["allocation_fiber_round116_full_result_embedding_exact"])
            self.assertTrue(snapshot["cost_allocation_round117_formal_objects_created"])
            self.assertFalse(snapshot.get("allocation_fiber_empty_dimension_or_uniqueness_boolean_emitted"))
            self.assertFalse(snapshot.get("allocation_fiber_every_point_two_term_claimed"))
            self.assertFalse(snapshot.get("allocation_fiber_face_peeling_called_solver"))
            self.assertFalse(snapshot.get("allocation_fiber_symbolic_template_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_fiber_general_inverse_numerically_evaluated"))
            self.assertFalse(snapshot.get("allocation_fiber_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_fiber_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_fiber_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_fiber_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_fiber_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_fiber_round118_formal_objects_created"))
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-zero-residual-allocation-fiber.json",
                    "sha256": "8873fcc3dd4894fa4735600fbf3a0e6c55942a8e156e3bfc9d96d97e36a9c246",
                }])
        elif snapshot["through_round"] == 118:
            self.assertEqual(snapshot["claim_count"], len(claims), 277)
            self.assertEqual(len(snapshot), 1135)
            self.assertEqual(snapshot["round118_direct_predecessor_round"], 117)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 278)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 117)
            self.assertTrue(snapshot["allocation_face_lattice_all_nonempty_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_coordinate_support_theorem_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_time_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_crossing_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_dimensions_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_face_extreme_points_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_meet_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_join_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_simplex_geometric_join_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_combinatorial_product_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_f_vector_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_total_face_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_duplicate_levels_preserved"])
            self.assertTrue(snapshot["allocation_face_lattice_symbolic_regimes_complete"])
            self.assertTrue(snapshot["allocation_face_lattice_round117_full_result_embedding_exact"])
            self.assertTrue(snapshot["allocation_fiber_round118_formal_objects_created"])
            self.assertFalse(snapshot.get("allocation_face_lattice_affine_product_equivalence_claimed"))
            self.assertFalse(snapshot.get("allocation_face_lattice_all_faces_claimed_simplex"))
            self.assertFalse(snapshot.get("allocation_face_lattice_empty_dimension_or_uniqueness_emitted"))
            self.assertFalse(snapshot.get("allocation_face_lattice_symbolic_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round117_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round119_formal_objects_created"))
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-zero-residual-allocation-face-lattice.json",
                    "sha256": "919b593f4dc4b018feb5aeed6d6c9689055f5b542a6047969c93a2771c8155d5",
                }])
        elif snapshot["through_round"] == 119:
            self.assertEqual(snapshot["claim_count"], len(claims), 279)
            self.assertEqual(len(snapshot), 1190)
            self.assertEqual(snapshot["round119_direct_predecessor_round"], 118)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 280)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 118)
            self.assertTrue(snapshot["allocation_face_lattice_all_nonempty_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_coordinate_support_theorem_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_time_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_crossing_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_dimensions_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_face_extreme_points_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_meet_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_join_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_simplex_geometric_join_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_combinatorial_product_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_f_vector_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_total_face_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_duplicate_levels_preserved"])
            self.assertTrue(snapshot["allocation_face_lattice_symbolic_regimes_complete"])
            self.assertTrue(snapshot["allocation_face_lattice_round117_full_result_embedding_exact"])
            self.assertTrue(snapshot["allocation_fiber_round118_formal_objects_created"])
            self.assertFalse(snapshot.get("allocation_face_lattice_affine_product_equivalence_claimed"))
            self.assertFalse(snapshot.get("allocation_face_lattice_all_faces_claimed_simplex"))
            self.assertFalse(snapshot.get("allocation_face_lattice_empty_dimension_or_uniqueness_emitted"))
            self.assertFalse(snapshot.get("allocation_face_lattice_symbolic_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round117_witness_overwritten"))
            self.assertTrue(snapshot["allocation_face_lattice_round119_formal_objects_created"])
            self.assertTrue(snapshot["allocation_normal_fan_all_exact_nonempty_linear_objectives_classified"])
            self.assertTrue(snapshot["allocation_normal_fan_optimal_extreme_point_hull_proved"])
            self.assertTrue(snapshot["allocation_normal_fan_strict_dual_certified"])
            self.assertTrue(snapshot["allocation_normal_fan_equal_time_dual_interval_constructed"])
            self.assertTrue(snapshot["allocation_normal_fan_all_nonempty_face_normal_cones_classified"])
            self.assertTrue(snapshot["allocation_normal_fan_dimension_complement_proved"])
            self.assertTrue(snapshot["allocation_normal_fan_explicit_relative_interior_witnesses"])
            self.assertTrue(snapshot["allocation_normal_fan_complete"])
            self.assertTrue(snapshot["allocation_normal_fan_relative_interiors_partition_objective_space"])
            self.assertTrue(snapshot["allocation_normal_fan_nested_conditions_expanded_to_leaves"])
            self.assertTrue(snapshot["allocation_normal_fan_round118_full_result_embedding_exact"])
            self.assertFalse(snapshot.get("allocation_normal_fan_equal_time_mu_universally_zero"))
            self.assertFalse(snapshot.get("allocation_normal_fan_pointed_or_essentialized_claimed"))
            self.assertFalse(snapshot.get("allocation_normal_fan_empty_optimum_emitted"))
            self.assertFalse(snapshot.get("allocation_normal_fan_empty_face_cone_emitted"))
            self.assertFalse(snapshot.get("allocation_normal_fan_conditional_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round117_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round118_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round120_formal_objects_created"))
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-zero-residual-allocation-normal-fan.json",
                    "sha256": "eb66e0c990ebc64f49a9fc2a94baf7be08d34d60072b963c717277b4a6a9085e",
                }])
        else:
            self.assertEqual(snapshot["claim_count"], len(claims), 281)
            self.assertEqual(len(snapshot), 1254)
            self.assertEqual(snapshot["round120_direct_predecessor_round"], 119)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 282)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 119)
            self.assertTrue(snapshot["allocation_face_lattice_all_nonempty_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_coordinate_support_theorem_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_time_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_crossing_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_dimensions_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_face_extreme_points_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_meet_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_join_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_simplex_geometric_join_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_combinatorial_product_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_f_vector_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_total_face_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_duplicate_levels_preserved"])
            self.assertTrue(snapshot["allocation_face_lattice_symbolic_regimes_complete"])
            self.assertTrue(snapshot["allocation_face_lattice_round117_full_result_embedding_exact"])
            self.assertTrue(snapshot["allocation_fiber_round118_formal_objects_created"])
            self.assertFalse(snapshot.get("allocation_face_lattice_affine_product_equivalence_claimed"))
            self.assertFalse(snapshot.get("allocation_face_lattice_all_faces_claimed_simplex"))
            self.assertFalse(snapshot.get("allocation_face_lattice_empty_dimension_or_uniqueness_emitted"))
            self.assertFalse(snapshot.get("allocation_face_lattice_symbolic_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round117_witness_overwritten"))
            self.assertTrue(snapshot["allocation_face_lattice_round119_formal_objects_created"])
            self.assertTrue(snapshot["allocation_normal_fan_all_exact_nonempty_linear_objectives_classified"])
            self.assertTrue(snapshot["allocation_normal_fan_optimal_extreme_point_hull_proved"])
            self.assertTrue(snapshot["allocation_normal_fan_strict_dual_certified"])
            self.assertTrue(snapshot["allocation_normal_fan_equal_time_dual_interval_constructed"])
            self.assertTrue(snapshot["allocation_normal_fan_all_nonempty_face_normal_cones_classified"])
            self.assertTrue(snapshot["allocation_normal_fan_dimension_complement_proved"])
            self.assertTrue(snapshot["allocation_normal_fan_explicit_relative_interior_witnesses"])
            self.assertTrue(snapshot["allocation_normal_fan_complete"])
            self.assertTrue(snapshot["allocation_normal_fan_relative_interiors_partition_objective_space"])
            self.assertTrue(snapshot["allocation_normal_fan_nested_conditions_expanded_to_leaves"])
            self.assertTrue(snapshot["allocation_normal_fan_round118_full_result_embedding_exact"])
            self.assertFalse(snapshot.get("allocation_normal_fan_equal_time_mu_universally_zero"))
            self.assertFalse(snapshot.get("allocation_normal_fan_pointed_or_essentialized_claimed"))
            self.assertFalse(snapshot.get("allocation_normal_fan_empty_optimum_emitted"))
            self.assertFalse(snapshot.get("allocation_normal_fan_empty_face_cone_emitted"))
            self.assertFalse(snapshot.get("allocation_normal_fan_conditional_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round117_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round118_witness_overwritten"))
            self.assertTrue(snapshot["allocation_normal_fan_round120_formal_objects_created"])
            self.assertTrue(snapshot["allocation_essential_fan_all_exact_nonempty_fibers_classified"])
            self.assertTrue(snapshot["allocation_essential_fan_common_lineality_quotient_proved"])
            self.assertTrue(snapshot["allocation_essential_fan_complete"])
            self.assertTrue(snapshot["allocation_essential_fan_pointed_after_quotient"])
            self.assertTrue(snapshot["allocation_essential_fan_dimension_complement_proved"])
            self.assertTrue(snapshot["allocation_essential_fan_chambers_exactly_vertex_cones"])
            self.assertTrue(snapshot["allocation_essential_fan_rays_exactly_facet_cones_positive_dimension"])
            self.assertTrue(snapshot["allocation_essential_fan_zero_dimensional_single_zero_chamber_no_rays"])
            self.assertTrue(snapshot["allocation_essential_fan_round119_full_result_embedding_exact"])
            self.assertTrue(snapshot["allocation_support_function_face_barycenter_formula_proved"])
            self.assertTrue(snapshot["allocation_support_function_convex"])
            self.assertTrue(snapshot["allocation_support_function_positive_homogeneous"])
            self.assertTrue(snapshot["allocation_support_function_subgradient_inequality_proved"])
            self.assertTrue(snapshot["allocation_support_function_lineality_covariance_proved"])
            self.assertFalse(snapshot.get("allocation_essential_fan_original_fan_pointed_claimed"))
            self.assertFalse(snapshot.get("allocation_essential_fan_repeated_layers_merged"))
            self.assertFalse(snapshot.get("allocation_essential_fan_empty_fiber_essential_fan_emitted"))
            self.assertFalse(snapshot.get("allocation_essential_fan_conditional_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_support_function_descends_to_quotient"))
            self.assertFalse(snapshot.get("allocation_support_function_empty_minus_infinity_convention_used"))
            self.assertFalse(snapshot.get("allocation_support_function_symbolic_comparison_numerically_decided"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round117_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round118_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round119_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round121_formal_objects_created"))
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-zero-residual-allocation-essential-fan.json",
                    "sha256": "f33ad311293cc295348a42d824dccf0dd1143a8a271c4b82e9ab3a520089814b",
                }])
        for row in claims:
            self.assertTrue((ROOT / row["document"].split("#", 1)[0]).is_file())
            self.assertEqual(len(row["witnesses"]), 1)
            for reference in row["witnesses"]:
                self.assertEqual(sha((ROOT / reference["path"]).read_bytes()), reference["sha256"])
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha((ROOT / "README.md").read_bytes()), ROOT_README)
        self.assertEqual(sha((ROOT / "src/typeb/transport/branch01_unified_observation_gateway.py").read_bytes()),
                         "83cfff0fd5ec6a432bf51401df0d504530939cc5659a4a01e0d53e765f23e767")
        for key, value in self.audit["boundaries"].items():
            self.assertFalse(value, key)
        caches = list(ROOT.rglob("__pycache__")) + list(ROOT.rglob("*.pyc"))
        self.assertEqual(caches, [])
        future = []
        formal66 = []
        for base in ("src", "测试", "文档", "思维过程", "见证"):
            for path in (ROOT / base).rglob("*"):
                if path.is_file() and ("093" in path.name or "round093" in path.name):
                    future.append(path)
                if path.is_file() and ("066" in path.name or "round066" in path.name):
                    formal66.append(path)
        self.assertEqual(future, [])
        self.assertEqual(formal66, [])


if __name__ == "__main__":
    unittest.main()
