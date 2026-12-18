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
import tempfile
import unittest

import yaml

sys.dont_write_bytecode = True
from typeb.transport import branch01_exact_recovery_limsup_triples as subject

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT.parent
INDEPENDENT_PATH = ROOT / "测试/只读分支01第093轮精确恢复上极限验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的精确恢复上极限三元组.md"
RECORD = ROOT / "思维过程/分支01/第093轮-2026-12-15.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_WITNESS = "bc629a82f0aa15ceda840f0067aa332183cfa10a81ad2684490ca1955a1317c6"
EXPECTED_BOUNDARY_ROWS = "24a6967c3d2e65a82eb8fb0ebc46469e6b7c0cd86749777ef37378942bef9138"
EXPECTED_CENSUS_ROWS = "96f34578a1da9ad824ef12a40129735e2ce632693520979c74d582cfe1c14779"
EXPECTED_REALIZATION_ROWS = "fdf6a10c9299c90a23d24f035bb46be1afb540f5589a2cd685c11266c5190304"
EXPECTED_PREFIX_ROWS = "1f1e7b0213cdfb6d814511d03845cc47a51bc02c7fe9dcbfd53e04d38fdf6486"
EXPECTED_EXTERNAL_ROWS = "bdc0b90d44e0921a950c87459ff52cf90e23b0c5b640fa6d2a5c0fdab2ef2f26"
ROOT_README = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND092 = {
    "src/typeb/transport/branch01_recovery_limsup_phases.py":
        "16ebd04cea99a4069cb4069fcb70c475a1e1e604236466079d9458966165d84c",
    "测试/只读分支01第092轮恢复上极限相位验证.py":
        "b7ba50e9f54ea3bf5a35041cf9e4d78e97013ec36e899dc5f7e250358bca3588",
    "文档/分支01/定理/横超射线值的恢复上极限相位与十七模式.md":
        "69937f4abc1a66644aa81468df6e177fe26bb6efb7078b43cd6f74a8f8bc616f",
    "思维过程/分支01/第092轮-2026-12-15.md":
        "b3f6f7b11455c69b40f1695f1ed77b29e4ce1ead0753585de17fbe742a1be9b8",
    "见证/运输/branch01-recovery-limsup-phases.json": subject.PREVIOUS_WITNESS_SHA256,
}
ROUND092_COMPATIBLE_TEST = "0ec9f385de73b267b865959a6a502f51f99cefef7848c29b588767a9f2106d1c"
ENV = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONPATH": str(ROOT / "src")}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load_independent():
    spec = importlib.util.spec_from_file_location("round093_test_independent", INDEPENDENT_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class ExactRecoveryLimsupTripleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.dont_write_bytecode = True
        cls.audit = subject.build_audit()
        cls.boundaries = cls.audit["exact_triple_boundary_audit"]
        cls.census = cls.audit["optional_exact_certificate_census"]
        cls.realizations = cls.audit["realization_certificate_audit"]
        cls.prefixes = cls.audit["finite_prefix_invariance_audit"]

    def run_cli(self, endpoint, *args, raw=None):
        completed = subprocess.run(
            [sys.executable, "-B", str(endpoint), *map(str, args)],
            cwd=ROOT, env=ENV, input=raw, capture_output=True, timeout=240,
        )
        self.assertEqual(completed.returncode, 0, completed.stderr.decode())
        self.assertEqual(completed.stderr, b"")
        return completed.stdout

    def answers(self, certificates):
        result = subject.analyze_target(subject.make_query(certificates=certificates))
        return {name: result["answers"][name]["answer"] for name in subject.PROPERTIES}

    def test_01_theorem_record_and_research_boundaries(self):
        theorem = THEOREM.read_text(encoding="utf-8")
        record = RECORD.read_text(encoding="utf-8")
        for token in (
            "B01-T226", "B01-T227", "B_m(a,r)", "\\frac{ar}{a^{m+1}-r}",
            "严格更强", "r=a^{m+1}", "任意正有理数", "自由", "肯定与否定显式实现",
            "不处理任意实数精确值", "不自动开始第094轮", "NO_GIT_METADATA",
        ):
            self.assertIn(token, theorem)
        for token in (
            "开始分支01第093轮", "正式对象尚不存在", "不集中执行全仓测试",
            "NO_GIT_METADATA: local commit not performed", "不读取保存目标反推公式",
            "有限目标审计", "后续必须按实际发生顺序追加", "xb",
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
        self.assertIn("from typeb.transport import branch01_recovery_limsup_phases as previous", main_source)
        self.assertNotIn("import typeb", independent_source)
        self.assertNotIn("from typeb", independent_source)
        self.assertIn("只读分支01第092轮恢复上极限相位验证.py", independent_source)
        self.assertIn("base3_code", independent_source)
        self.assertIn("_numeric_region_feasible", independent_source)
        self.assertNotIn("base3_code", main_source)
        self.assertNotIn("--write-witness", independent_source)
        self.assertNotIn('open("xb")', independent_source)
        self.assertNotIn("def write_witness", independent_source)
        build_source = main_source.split("def build_audit():", 1)[1].split("def main", 1)[0]
        self.assertNotIn("read_witness", build_source)
        self.assertNotIn("read_bytes", build_source)
        ordinary = main_source.split("def analyze_target(query):", 1)[1].split(
            "def analyze_input_bytes", 1)[0]
        self.assertNotIn("read_witness", ordinary)
        self.assertNotIn("read_bytes", ordinary)
        construction = self.audit["construction"]
        self.assertTrue(construction["main_reuses_round092_strict_parsing_and_prefix_analysis"])
        self.assertTrue(construction["independent_reuses_round092_non_typeb_prefix_analysis"])
        self.assertTrue(construction["main_symbolic_phases_exact_rational_arithmetic_and_closed_form_selection"])
        self.assertTrue(construction["independent_base3_phase_codes_and_numeric_region_dispatch"])
        self.assertFalse(construction["reads_saved_round093_target"])
        self.assertFalse(construction["solver_used"])
        self.assertFalse(construction["finite_samples_used_as_general_limit_proof"])

    def test_03_strict_schema_dual_analysis_and_invalid_inputs(self):
        independent = load_independent()
        valid = subject.sample_query()
        result = subject.analyze_target(valid)
        other = independent.analyze_target(valid)
        self.assertEqual(subject.canonical_bytes(result), independent.canonical_bytes(other))
        self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
        invalid = [
            dict(valid, schema="wrong"), dict(valid, extra=0), dict(valid, components=[]),
            dict(valid, level=True), dict(valid, level="-1"), dict(valid, stages={}),
            dict(valid, exact_certificates=[]), dict(valid, exact_certificates={}),
        ]
        duplicate = json.loads(subject.canonical_bytes(valid))
        duplicate["components"][1]["component"] = "a"
        invalid.append(duplicate)
        for name in subject.PROPERTIES:
            for row in (
                None, [], {}, {"value": True}, {"value": 1.0}, {"value": -1},
                {"value": "-1/2"}, {"value": "1/0"}, {"value": []},
                {"value": {}}, {"value": None, "extra": 0},
            ):
                query = json.loads(subject.canonical_bytes(valid))
                query["exact_certificates"][name] = row
                invalid.append(query)
        for query in invalid:
            with self.assertRaises(ValueError):
                subject.analyze_target(query)
            with self.assertRaises(ValueError):
                independent.analyze_target(query)
        raw = subject.canonical_bytes(valid)
        malformed = [
            raw.replace(b'"level":"1"', b'"level":"1","level":"1"'),
            raw.replace(b'"value":"2"', b'"value":"2","value":"2"', 1),
            raw.replace(b'"order":1', b'"order":1.0', 1),
            raw.replace(b'"value":"2"', b'"value":2.0', 1),
            b"\xff", b'{"schema":NaN}', b"[]",
        ]
        for value in malformed:
            with self.assertRaises(ValueError):
                subject.analyze_input_bytes(value)
            with self.assertRaises(ValueError):
                independent.analyze_input_bytes(value)
        invalid_audit = self.audit["invalid_input_audit"]
        self.assertEqual(invalid_audit["invalid_input_count"], 70)
        self.assertEqual(invalid_audit["rejected_count"], 70)
        self.assertEqual(invalid_audit["normalization_check_count"], 9)
        self.assertEqual(invalid_audit["violation_count"], 0)
        self.assertTrue(all(row["rejected"] for row in invalid_audit["rows"]))

    def test_04_sharp_boundary_and_840_exact_triple_targets(self):
        rows = self.boundaries["rows"]
        self.assertEqual(len(rows), 840)
        self.assertEqual(self.boundaries["rows_sha256"], EXPECTED_BOUNDARY_ROWS)
        self.assertEqual(self.boundaries["counts"], {
            "analytic_law_limsup_check_count": 1068,
            "consistent_exact_triple_count": 356,
            "contradictory_exact_triple_count": 484,
            "core_minimality_check_count": 1038,
            "exact_triple_count": 840,
            "finite_target_audit_row_count": 840,
            "named_sharp_boundary_check_count": 5,
            "violation_count": 0,
        })
        cases = [
            ("2", "1", "2/3", True), ("2", "1", "1/3", False),
            ("2", "4", "infinity", True), ("2", "4", "1", False),
            ("2", "5", "0", False), ("2", "5", "infinity", False),
            ("0", "0", "3/2", True), ("0", "1", "0", False),
            ("infinity", "infinity", "0", True),
        ]
        for a, r, tau, expected in cases:
            self.assertEqual(subject.theoretical_exact_feasible(a, r, tau, 1), expected)
            result = subject.analyze_target(subject.make_query(
                certificates=subject.exact_certificates(a, r, tau), components=(("a", 1),)))
            self.assertEqual(result["observation_status"] == "consistent", expected)
        equality = subject.analyze_target(subject.make_query(
            certificates=subject.exact_certificates("2", "1", "2/3"), components=(("a", 1),)))
        witness = equality["pattern_realizations"][0]
        self.assertEqual(witness["sharp_boundary"], "2/3")
        self.assertIsNone(witness["law"]["spike"])
        self.assertEqual(subject.pointwise_errors(witness["law"], 1, 7),
                         (Fraction(3), Fraction(2), Fraction(1), Fraction(2, 3)))
        self.assertTrue(self.boundaries["strictly_sharper_than_round092_lower_bound"])
        self.assertFalse(self.boundaries["finite_rows_replace_general_rational_parameter_proof"])

    def test_05_complete_64_kind_census_and_dual_realizations(self):
        counts = self.census["counts"]
        self.assertEqual(counts, {
            "consistent_count": 200, "contradiction_count": 56,
            "core_minimality_check_count": 120,
            "cross_property_sharpened_answer_count": 56,
            "observation_count": 256, "possible_pattern_occurrence_count": 536,
            "surviving_realization_count": 536,
            "undetermined_dual_realization_check_count": 124,
            "violation_count": 0,
        })
        self.assertEqual(len(self.census["rows"]), 256)
        self.assertEqual(self.census["rows_sha256"], EXPECTED_CENSUS_ROWS)
        self.assertTrue(self.census["all_64_certificate_kind_combinations_covered_per_order"])
        self.assertTrue(self.census["every_undetermined_has_explicit_yes_and_no_realizations"])
        for row in self.census["rows"]:
            result = subject.analyze_target(subject.make_query(
                certificates=row["exact_certificates"], components=(("a", row["minimum_order"]),)))
            for name, answer in row["answers"].items():
                if answer == "undetermined":
                    yes = result["answers"][name]["yes_witness_pattern"]
                    no = result["answers"][name]["no_witness_pattern"]
                    self.assertTrue(yes and no)
                    self.assertNotEqual(yes, no)

    def test_06_all_17_patterns_and_68_explicit_realization_families(self):
        independent = load_independent()
        for order in subject.ORDERS:
            for pattern in subject.PATTERNS:
                canonical = subject.make_realization(pattern, order, subject.free_certificates())
                selected = canonical["selected_limsup"]
                query = subject.make_query(
                    certificates=subject.exact_certificates(selected["A"], selected["V"], selected["T"]),
                    components=(("a", order),),
                )
                main = subject.analyze_target(query)
                other = independent.analyze_target(query)
                self.assertEqual(subject.canonical_bytes(main), independent.canonical_bytes(other))
                self.assertEqual(main["possible_pattern_keys"], [pattern["key"]])
                realization = main["pattern_realizations"][0]
                self.assertTrue(realization["all_supplied_exact_certificates_satisfied"])
                self.assertFalse(realization["finite_rows_used_to_infer_limits"])
                self.assertEqual(subject.analytic_law_limsup(realization["law"], order), selected)
                for n in (1, 2, 3, 4, 5, 9):
                    t, c, r, tau = subject.pointwise_errors(realization["law"], order, n)
                    self.assertGreaterEqual(t, 0)
                    self.assertGreaterEqual(c, 0)
                    self.assertEqual(r, c ** (order + 1) / (1 + t))
        counts = self.realizations["counts"]
        self.assertEqual(counts, {
            "pattern_count": 17, "realization_family_count": 68,
            "explicit_numeric_witness_count": 68,
            "analytic_limsup_certificate_count": 204, "finite_law_row_count": 408,
            "pointwise_law_identity_count": 2040, "violation_count": 0,
        })
        self.assertEqual(self.realizations["rows_sha256"], EXPECTED_REALIZATION_ROWS)
        self.assertFalse(self.realizations["finite_law_rows_replace_limsup_proof"])

    def test_07_minimal_contradiction_cores_are_not_ordinary_no(self):
        exact_cross = [
            (("0", "1", None), ["A", "V"]),
            (("0", "infinity", None), ["A", "V"]),
            (("2", "5", "infinity"), ["A", "V"]),
            (("2", "1", "1/3"), ["A", "V", "T"]),
            (("2", "4", "1"), ["A", "V", "T"]),
        ]
        for triple, properties in exact_cross:
            result = subject.analyze_target(subject.make_query(
                certificates=subject.exact_certificates(*triple), components=(("a", 1),)))
            self.assertEqual([core["properties"] for core in result["contradiction_cores"]], [properties])
            for name in subject.PROPERTIES:
                self.assertEqual(result["answers"][name]["answer"], "not_applicable")
        ordinary_no = subject.analyze_target(subject.make_query(
            certificates=subject.exact_certificates("2", "1", "2/3"), components=(("a", 1),)))
        self.assertEqual(ordinary_no["observation_status"], "consistent")
        self.assertEqual(ordinary_no["answers"]["V"]["answer"], "no")
        self.assertEqual(ordinary_no["contradiction_cores"], [])
        self.assertFalse(self.audit["boundaries"]["contradiction_means_ordinary_nonrecovery"])

    def test_08_finite_prefix_invariance_and_no_prefix_limsup_inference(self):
        self.assertEqual(self.prefixes["counts"], {
            "prefix_variant_count": 4, "prefixed_observation_count": 272,
            "semantic_invariance_check_count": 1360,
            "free_observation_undetermined_answer_count": 12, "violation_count": 0,
        })
        self.assertEqual(self.prefixes["rows_sha256"], EXPECTED_PREFIX_ROWS)
        self.assertTrue(self.prefixes["finite_prefix_changes_no_exact_limsup_certificate"])
        self.assertFalse(self.prefixes["finite_prefix_alone_decides_an_exact_limsup"])
        prefixes = [
            [], [subject.stage([("a", 0), ("b", 0)], 0)],
            [subject.stage([("a", 1), ("b", "1/2")], 0)],
            [subject.stage([("a", 100), ("b", 0)], 1),
             subject.stage([("a", 0), ("b", 0)], 0),
             subject.stage([("a", "1/7"), ("b", "2/9")], 19)],
        ]
        for stages in prefixes:
            result = subject.analyze_target(subject.make_query(stages=stages))
            self.assertEqual(result["finite_prefix"]["stage_count"], len(stages))
            self.assertFalse(result["finite_prefix"]["finite_prefix_proves_exact_limsups"])
            self.assertTrue(all(result["answers"][name]["answer"] == "undetermined"
                                for name in subject.PROPERTIES))

    def test_09_external_examples_permutations_and_exact_semantics(self):
        examples = self.audit["external_examples"]
        self.assertEqual(examples["row_count"], len(examples["rows"]), 28)
        self.assertEqual(examples["rows_sha256"], EXPECTED_EXTERNAL_ROWS)
        self.assertTrue(examples["component_record_and_certificate_order_permutation_invariant"])
        self.assertTrue(examples["finite_prefix_alone_is_never_decisive"])
        self.assertTrue(examples["numeric_sharp_boundary_strength_preserved"])
        rows = {row["name"]: row for row in examples["rows"]}
        self.assertEqual(rows["free_absolute_fixed_value_zero_time"]["possible_pattern_keys"],
                         ["AIVFT0"])
        self.assertEqual(rows["fixed_absolute_free_value_fixed_time"]["possible_pattern_keys"],
                         ["AFV0TF", "AFVFTF"])
        self.assertEqual(rows["free_absolute_fixed_value_and_time"]["possible_pattern_keys"],
                         ["AFVFTF", "AIVFTF"])
        self.assertEqual(rows["fixed_absolute_and_value_free_time"]["possible_pattern_keys"],
                         ["AFVFTF", "AFVFTI"])
        self.assertEqual(rows["below_sharp_boundary"]["contradiction_cores"][0]["properties"],
                         ["A", "V", "T"])

    def test_10_independent_full_audit_byte_equality(self):
        independent = load_independent()
        other = independent.build_audit()
        self.assertEqual(independent.canonical_bytes(other), subject.canonical_bytes(self.audit))
        self.assertEqual(independent.canonical_bytes(independent.audit_payload(other)),
                         subject.canonical_bytes(subject.audit_payload(self.audit)))
        self.assertEqual(self.audit["status"], "PASS")
        self.assertEqual(self.audit["violation_count"], 0)
        self.assertEqual(len(subject.canonical_bytes(self.audit)), 517841)
        self.assertEqual(sha(subject.canonical_bytes(self.audit)), EXPECTED_WITNESS)
        print("FULL_AUDIT_EQUAL", independent.canonical_bytes(other) ==
              subject.canonical_bytes(self.audit))

    def test_11_external_routes_unique_witness_and_read_only_replay(self):
        raw = subject.canonical_bytes(subject.sample_query())
        expected = subject.canonical_bytes(subject.analyze_input_bytes(raw)) + b"\n"
        with tempfile.TemporaryDirectory(prefix="round093-test-") as folder:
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
        self.assertEqual(len(outputs[0]), 7817)
        self.assertEqual(sha(outputs[0][:-1]),
                         "0b7b5eccbd37ed181730cff148bae999ca3724b0d4926c70374f0c132a6cbad9")
        decoded = json.loads(outputs[0])
        self.assertEqual(decoded["finite_prefix"]["stage_count"], 4)
        self.assertEqual(decoded["possible_pattern_keys"], ["AFVFTF"])
        self.assertEqual(decoded["pattern_realizations"][0]["selected_limsup"],
                         {"A": "2", "V": "1", "T": "2/3"})
        if not subject.WITNESS.exists():
            self.skipTest("unique round-093 witness has not yet been created")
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

    def test_12_registry_round092_frozen_and_static_boundaries(self):
        for relative, expected in ROUND092.items():
            self.assertEqual(sha((ROOT / relative).read_bytes()), expected, relative)
        self.assertEqual(sha((ROOT / "测试/test_branch01_recovery_limsup_phases.py").read_bytes()),
                         ROUND092_COMPATIBLE_TEST)
        self.assertEqual(sha((WORK / "round092-seal-summary.json").read_bytes()),
                         "daaec3302b849eb82d685da7163083b09f3aade98d52c477cdfb8e2928886596")
        self.assertEqual(sha((WORK / "round092-postseal-readback.json").read_bytes()),
                         "c88611eb936b50bb8cde6f5f83f8658d6487359b22d4814c0bd70ae46b31c21a")
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        claims = registry["claims"]
        snapshot = registry["snapshot"]
        self.assertIn(snapshot["through_round"], (92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120))
        if snapshot["through_round"] == 92:
            self.assertEqual(snapshot["claim_count"], len(claims), 225)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 226)])
            self.assertNotIn("round093_direct_predecessor_round", snapshot)
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 91)
        elif snapshot["through_round"] == 93:
            self.assertEqual(snapshot["claim_count"], len(claims), 227)
            self.assertEqual(snapshot["round093_direct_predecessor_round"], 92)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 228)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 92)
            for claim_id in ("B01-T226", "B01-T227"):
                row = claims[int(claim_id[-3:]) - 1]
                self.assertEqual(row["id"], claim_id)
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-exact-recovery-limsup-triples.json",
                    "sha256": EXPECTED_WITNESS,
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
                if path.is_file() and ("095" in path.name or "round095" in path.name):
                    future.append(path)
                if path.is_file() and ("066" in path.name or "round066" in path.name):
                    formal66.append(path)
        self.assertEqual(future, [])
        self.assertEqual(formal66, [])


if __name__ == "__main__":
    unittest.main()
