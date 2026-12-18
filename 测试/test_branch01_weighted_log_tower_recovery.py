"""Focused round-109 acceptance tests; never invoke a witness writer."""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

from typeb.transport import branch01_weighted_log_tower_recovery as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "93bc9c0e23c4f90a6b5fa7f7fd8665b304420c5826f69e38a1f72089aed71a71"
EXPECTED_AUDIT_BYTES = 446283
EXPECTED_ORDINARY = "d7eb1c3150adfce9181834b245788cce8899c147537904769a0caf544b028100"
EXPECTED_FULL_NEWLINE = "6e0a244266d4b1298eb54644b6e23964c25771da04ba15245f133cb4a12c4b57"
EXPECTED_STANDARD_OUTPUT = "248e4d43f11bf3326b478907db264aee2d1be3216c17a38c1df3d5bf70ac0ad2"
EXPECTED_SAMPLE = "91f203de8480fc9451adeef159b3b188722e31fc70244f0b607ee939e040dad2"
EXPECTED_MAIN = "7bf635a26edb4a42c28a99499fe12b5d14e5753b9ca6dd1d6da0d5bbbca7ee81"
EXPECTED_INDEPENDENT = "0d62655e6215f22e70bf22c7656fe766d306213ea6b6ac4fb0ae331565072b5b"
EXPECTED_THEOREM = "0b8afc0f63a862230f07316a06b053359cdad6f3a1b2da85aa888eb0f327f4bd"


def load_independent():
    path = ROOT / "测试/只读分支01第109轮正幅值对数塔恢复验证.py"
    spec = importlib.util.spec_from_file_location("round109_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def normalized(specification):
    query = subject.make_query(components=specification)
    components, _, _, _, _ = subject.normalize_query(query)
    return components


class Round109WeightedLogTowerRecoveryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.audit = subject.build_audit()
        cls.independent = load_independent()
        cls.independent_audit = cls.independent.build_audit()

    def test_01_dual_full_audit_and_source_identities(self):
        self.assertEqual(self.audit["status"], "PASS")
        self.assertEqual(self.audit["violation_count"], 0)
        self.assertEqual(subject.canonical_bytes(self.audit),
                         subject.canonical_bytes(self.independent_audit))
        raw = subject.canonical_bytes(self.audit)
        self.assertEqual(len(raw), EXPECTED_AUDIT_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_WITNESS)
        self.assertEqual(hashlib.sha256(raw + b"\n").hexdigest(), EXPECTED_FULL_NEWLINE)
        ordinary = subject.canonical_bytes(subject.audit_payload(self.audit)) + b"\n"
        self.assertEqual(hashlib.sha256(ordinary).hexdigest(), EXPECTED_ORDINARY)
        main_path = ROOT / "src/typeb/transport/branch01_weighted_log_tower_recovery.py"
        self.assertEqual(file_sha256(main_path), EXPECTED_MAIN)
        independent_path = ROOT / "测试/只读分支01第109轮正幅值对数塔恢复验证.py"
        self.assertEqual(file_sha256(independent_path), EXPECTED_INDEPENDENT)
        source = independent_path.read_text()
        for forbidden in ("from typeb", "import typeb", "def write_witness", "--write-witness"):
            self.assertNotIn(forbidden, source)
        self.assertNotIn('.open("xb")', source)
        self.assertNotIn(".open('xb')", source)
        self.assertIn("power += 1", source)
        self.assertNotIn("gcd(", source)
        self.assertEqual(self.audit["round"], 109)
        self.assertEqual(self.audit["claim_ids"], ["B01-T258", "B01-T259"])

    def test_02_strict_schema_sample_and_exact_scope(self):
        query = subject.sample_query()
        result = subject.analyze_target(query)
        self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
        self.assertEqual(result["claim_ids"], ["B01-T258", "B01-T259"])
        signature = result["dominance_signature"]
        self.assertEqual(signature["minimum_order"], "1")
        self.assertEqual(signature["minimum_log_powers"], ["1", "1", "1"])
        self.assertEqual(signature["dominant_components"], ["quadruple", "unit"])
        self.assertEqual([row["amplitude"] for row in result["components"]], ["7", "4", "1"])
        weighted = result["asymptotic_transfer"]["weighted_constant_certificate"]
        self.assertIsNone(weighted["same_amplitude_constant_power_certificate"])
        self.assertFalse(weighted["general_nonuniform_rational_power_nonexistence_claimed"])
        certificate = result["calibration_certificate"]
        self.assertEqual(certificate["classification"], "calibrated")
        self.assertTrue(certificate["is_universal_zero_limit_certificate"])
        self.assertFalse(certificate["amplitudes_change_calibration_exponents"])
        self.assertFalse(result["finite_query_infers_sequence_limit"])
        self.assertIn("every real c_alpha>0", result["mathematical_parameter_scope"])
        self.assertFalse(result["arbitrary_real_parameter_text_accepted"])
        self.assertFalse(result["floating_point_accepted"])
        self.assertFalse(result["numeric_root_finding_used"])
        self.assertFalse(result["solver_used"])
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample_raw = subject.canonical_bytes(query) + b"\n"
        self.assertEqual(hashlib.sha256(sample_raw).hexdigest(), EXPECTED_SAMPLE)
        mutations = (("amplitude", 0), ("amplitude", "-2"), ("amplitude", 0.5),
                     ("amplitude", Fraction(1, 2)), ("amplitude", "sqrt(2)"),
                     ("order", 0), ("order", "pi"),
                     ("log_powers", [1, -1, 1]), ("log_powers", [1, 0.5, 1]))
        for field, value in mutations:
            changed = copy.deepcopy(query)
            changed["components"][0][field] = value
            with self.assertRaises(ValueError):
                subject.analyze_target(changed)

    def test_03_weighted_constants_and_scoped_equal_amplitude_powers(self):
        audit = self.audit["weighted_tower_dominance_asymptotic_and_transfer_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "b34c33f98c7c5d3421c5f98d11b7f0441a74b891f7bc0d64abca57141959a594")
        self.assertEqual(audit["constant_rows_sha256"],
                         "af13ebd40907afdd26bb0f3fdb4c55f1204325366273e5847b1cbd83d635990e")
        self.assertEqual(audit["amplitude_invariance_rows_sha256"],
                         "5d16a2a1f086ce80730883e6106096d882be3ad88a93b40c735d380fb701fbe2")
        self.assertEqual(audit["counts"], {
            "mixed_family_count": 9, "equal_amplitude_power_certificate_count": 8,
            "nonuniform_radical_sum_count": 1, "endpoint_transfer_count": 36,
            "amplitude_invariance_count": 9, "general_dominance_class_count": 3,
            "round108_compatible_class_count": 5, "observed_difference_level_count": 4})
        cases = [
            ((("a", 1, 1, (1, 1, 1)),), 2, "8"),
            ((("a", 4, 1, (1, 1, 1)),), 2, "32"),
            ((("a", 3, 2, ()),), 3, "81/4"),
            ((("a", 2, "1/2", (3, "5/2", "7/3")),), 3, "19683/64"),
            ((("a", 2, 1, (1, 1, 2)), ("b", 2, 1, (1, 1, 2, 0))), 2, "64"),
            ((("a", 8, 8, ()),), 9, "92874992718890108928/77309411328"),
        ]
        # The last expectation is checked independently below rather than using a hand-simplified value.
        for specification, power, value in cases[:-1]:
            certificate = subject.weighted_constant_certificate(normalized(specification))
            same = certificate["same_amplitude_constant_power_certificate"]
            self.assertEqual((same["power"], same["value"]), (power, value))
            self.assertTrue(same["least_positive_power_with_separately_integral_exponents"])
            self.assertFalse(same["least_positive_rational_K_power_claimed"])
        scoped_eight = subject.weighted_constant_certificate(normalized(cases[-1][0]))
        same_eight = scoped_eight["same_amplitude_constant_power_certificate"]
        self.assertEqual(same_eight["power"], 9)
        self.assertEqual(Fraction(same_eight["value"]),
                         Fraction(9, 8) ** 9 * 64)
        nonuniform = subject.weighted_constant_certificate(normalized(
            (("a", 1, 1, (1,)), ("b", 4, 1, (1,)))))
        self.assertIsNone(nonuniform["same_amplitude_constant_power_certificate"])
        self.assertEqual(nonuniform["general_nonuniform_power_certificate_status"],
                         "not derived from the equal-amplitude formula")
        self.assertFalse(nonuniform["general_nonuniform_rational_power_nonexistence_claimed"])
        self.assertTrue(audit["dominant_amplitudes_combine_by_root_sum"])
        self.assertFalse(audit["general_nonuniform_radical_sum_forced_into_single_radical"])

    def test_04_extended_endpoints_and_amplitude_blind_transfer(self):
        components = normalized((("a", 7, 1, (1, 1, 1, 5)),))
        for rho, phase, limit in ((0, "zero", "0"), (1, "finite_positive", "K^(-1)"),
                                  (2, "finite_positive", "K^(-1)*rho^(1/(m+1))"),
                                  ("infinity", "infinity", "infinity")):
            row = subject.transfer_limit(components, rho)
            self.assertEqual(row["actual_limit_phase"], phase)
            self.assertEqual(row["actual_ratio_limit"], limit)
            self.assertEqual(row["time_hypothesis"], "t_n->infinity")
        audit = self.audit["weighted_tower_dominance_asymptotic_and_transfer_audit"]
        self.assertEqual(audit["endpoint_transfer_rows_sha256"],
                         "3a280664c3526bee4372f24a54e0263717c4722601386f7ae006b5789d46e92d")
        transfer = subject.asymptotic_transfer(components)
        self.assertEqual(transfer["phase_values"], ["zero", "finite_positive", "infinity"])
        self.assertFalse(transfer["calibrated_modulus_depends_on_amplitudes"])
        self.assertFalse(transfer["pointwise_ratio_equality_claimed"])
        self.assertFalse(transfer["bounded_time_constant_transfer_claimed"])
        unit = subject.transfer_limit(normalized((("a", 1, 1, (1, 1)),)), 1)
        self.assertEqual(unit["actual_ratio_limit"], "1/(2*sqrt(2))")

    def test_05_unique_amplitude_blind_calibration_and_two_families(self):
        audit = self.audit["amplitude_blind_uniqueness_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "14fc1ff4ebe6fac854abb540104b891d9a3b8daab225480c99b4b7499b1614ae")
        self.assertEqual(audit["counts"], {
            "parameter_certificate_count": 18, "calibrated_count": 5,
            "lower_counterexample_count": 7, "upper_counterexample_count": 6,
            "amplitude_blindness_check_count": 18, "vanishing_mechanism_count": 6,
            "wrong_parameter_grid_coverage_check_count": 63})
        components = normalized((("a", 1, 1, (1, 1, 2, 1)), ("b", 4, 1, (1, 1, 2, 1))))
        for parameters, classification in [
                ((2, (1, 1, 2, 1)), "calibrated"),
                ((2, (1, 1, 2, 1, 0)), "calibrated"),
                (("3/2", (9, 9, 9, 9, 9)), "lower_parameters_false_zero_certificate"),
                ((2, (1, 1, 1, 99)), "lower_parameters_false_zero_certificate"),
                ((2, (1, 1, 2, 0)), "lower_parameters_false_zero_certificate"),
                ((3, ()), "upper_parameters_false_nonzero_certificate"),
                ((2, (1, 1, 3)), "upper_parameters_false_nonzero_certificate"),
                ((2, (1, 1, 2, 1, 1)), "upper_parameters_false_nonzero_certificate")]:
            row = subject.calibration_certificate(components, *parameters)
            self.assertEqual(row["classification"], classification)
            self.assertEqual(row["calibrated_parameters"],
                             {"cost_exponent": "2", "log_powers": ["1", "1", "2", "1"]})
        lower = subject.separation_family(components, 2, (1, 1, 1, 99), "lower")
        self.assertEqual(lower["calibrated_modulus_exact"], "Rtower,n=1")
        self.assertEqual(lower["candidate_modulus_limit"], "0")
        self.assertFalse(lower["cost_sequence_depends_on_amplitudes"])
        upper = subject.separation_family(components, 2, (1, 1, 2, 1, 1), "upper")
        self.assertEqual(upper["candidate_modulus_exact"], "S_n=1")
        self.assertEqual(upper["calibrated_modulus_limit"], "0")
        self.assertFalse(upper["cost_sequence_depends_on_amplitudes"])
        self.assertTrue(audit["all_real_wrong_parameters_covered_by_two_symbolic_families"])
        self.assertFalse(audit["candidate_construction_uses_amplitudes"])
        self.assertFalse(audit["finite_grid_used_as_real_parameter_proof"])

    def test_06_explicit_amplitude_nonidentifiability(self):
        certificate = subject.nonidentifiability_certificate()
        self.assertEqual(certificate["shared_K_expression"], "6*sqrt(2)")
        self.assertEqual(certificate["shared_K_squared"], "72")
        self.assertEqual(certificate["shared_recovery_modulus"], "Rtower=C^2*L_1(t)/(1+t)")
        split, single = certificate["rows"]
        self.assertEqual(split["dominant_amplitudes"], ["1", "4"])
        self.assertEqual(single["dominant_amplitudes"], ["9"])
        self.assertEqual(split["K_squared"], single["K_squared"])
        self.assertEqual(split["recovery_modulus"], single["recovery_modulus"])
        self.assertIsNone(split["weighted_constant_certificate"]["same_amplitude_constant_power_certificate"])
        self.assertEqual(single["weighted_constant_certificate"]["same_amplitude_constant_power_certificate"]["value"], "72")
        self.assertTrue(certificate["root_sum_recoverable_from_K"])
        self.assertFalse(certificate["component_count_recoverable"])
        self.assertFalse(certificate["individual_amplitudes_recoverable"])
        self.assertFalse(certificate["full_component_functions_claimed_indistinguishable"])
        self.assertFalse(certificate["other_observables_claimed_nonidentifying"])
        audit = self.audit["round108_embedding_and_amplitude_nonidentifiability_audit"]
        self.assertEqual(audit["nonidentifiability_sha256"],
                         "82fa591b574bda269a156dda4f5211c72ee7970d93cafa1e5001898f880aa7e4")

    def test_07_round108_unit_amplitude_exact_embedding(self):
        audit = self.audit["round108_embedding_and_amplitude_nonidentifiability_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "8491c2d3ba52b0f3bd316cfc1e109b336cd09519ea30d0e53326da78a56ba14d")
        self.assertEqual(audit["exact_modulus_rows_sha256"],
                         "85233d511fbf548c30e6b7d830e8cb91db22f657c7dd873108d5d92f8af6c313")
        self.assertEqual(audit["counts"], {
            "exact_modulus_equality_count": 108, "exact_constant_power_equality_count": 108,
            "exact_signature_equality_count": 108, "exact_transfer_embedding_count": 4,
            "explicit_nonidentifiability_pair_count": 1, "amplitude_blind_modulus_check_count": 4})
        components = normalized((("a", 1, 1, (1, 1)),))
        old_query = subject.previous.make_query(components=(("a", 1, (1, 1)),), time=1, cost=1,
                                                 cost_exponent=2, candidate_log_powers=(1, 1))
        old = subject.previous.analyze_target(old_query)
        self.assertEqual(subject.candidate_modulus(1, 1, 2, (1, 1)), old["candidate_modulus_value"])
        self.assertEqual(subject.recovery_modulus(1, 1, 1, (1, 1)), old["calibrated_modulus_value"])
        new_constant = subject.weighted_constant_certificate(components)
        self.assertTrue(new_constant["unit_amplitude_reduces_to_round108"])
        self.assertEqual(new_constant["same_amplitude_constant_power_certificate"]["value"],
                         old["asymptotic_transfer"]["constant_power_certificate"]["value"])
        self.assertEqual(file_sha256(ROOT / "见证/运输/branch01-finite-log-tower-recovery.json"),
                         subject.PREVIOUS_WITNESS_SHA256)
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_finite_log_tower_recovery.py"),
                         "c361ca622b4ce29d5094330ceef192e7ab9e94da030b6d451ee7f1262a6ee256")
        self.assertEqual(file_sha256(ROOT / "测试/只读分支01第108轮有限对数塔恢复验证.py"),
                         "66e60b112fcb3905926bc51e550f9fdf98abd01812ecdbb18aa6dceacd6a7c95")
        self.assertFalse(audit["round108_witness_rewritten"])

    def test_08_external_examples_invalid_inputs_and_permutations(self):
        external = self.audit["external_examples"]
        self.assertEqual(external["rows_sha256"],
                         "dcd58415facc51fbdf55806e82d106af28224f90aa3e18d12852c416795ceb5f")
        self.assertEqual(external["counts"], {
            "external_example_count": 10, "permutation_check_count": 10,
            "semantic_field_check_count": 50})
        finite = self.audit["finite_query_semantics_audit"]
        self.assertEqual(finite["rows_sha256"],
                         "fc4e4834f6720f12235b244c5523d9aaa384cd1cd720ae7a9694ec10eab3e97d")
        self.assertEqual(finite["counts"], {
            "finite_query_count": 8, "permutation_check_count": 8, "semantic_field_check_count": 48})
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], 88)
        self.assertEqual(invalid["rows_sha256"],
                         "bbfbef5cafe4dff753a278a3e689f9c1ba14f904f18abedbffc1ab1bdc93c7e9")
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertTrue(invalid["amplitude_domain_strictly_checked"])
        query = subject.sample_query()
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(query)),
                         subject.canonical_bytes(subject.analyze_target(reversed_query)))

    def test_09_failure_classification_and_scope_boundaries(self):
        audit = self.audit["failure_classification_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "a5cc44da70984567d5e71bc29b341d035d5794175ef125f874fb22eb8f66687b")
        self.assertEqual(audit["counts"], {
            "preserved_category_count": 6, "refined_category_count": 8, "forbidden_step_count": 17})
        boundaries = self.audit["boundaries"]
        self.assertTrue(boundaries["arbitrary_positive_real_amplitudes_covered"])
        self.assertTrue(boundaries["weighted_dominant_root_sum_proved"])
        self.assertTrue(boundaries["amplitude_blind_recovery_exponents_proved"])
        self.assertTrue(boundaries["component_decomposition_nonidentifiable_from_constant_and_modulus_proved"])
        self.assertFalse(boundaries["general_nonuniform_single_radical_power_certificate_claimed"])
        self.assertFalse(boundaries["general_nonuniform_rational_power_nonexistence_claimed"])
        self.assertFalse(boundaries["nonidentifiability_claimed_for_every_observable"])
        self.assertFalse(boundaries["absolute_least_rational_K_power_claimed"])
        self.assertFalse(boundaries["round066_formal_objects_created"])
        self.assertFalse(boundaries["round110_formal_objects_created"])

    def test_10_formal_theorem_and_frozen_repository_boundaries(self):
        theorem_path = ROOT / "文档/分支01/定理/横超射线值的正幅值有限对数塔支配与幅值盲恢复.md"
        self.assertEqual(file_sha256(theorem_path), EXPECTED_THEOREM)
        text = theorem_path.read_text()
        for phrase in ("B01-T258", "B01-T259", "不自动开始第110轮",
                       "NO_GIT_METADATA: local commit not performed", "K^2=72",
                       "也不反向断言一般根式和没有任何有理幂", "规范表示的唯一性"):
            self.assertIn(phrase, text)
        self.assertEqual(text.count("\\("), text.count("\\)"))
        self.assertEqual(text.count("\\["), text.count("\\]"))
        self.assertEqual(file_sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        self.assertEqual(file_sha256(ROOT / "测试/test_第109轮.py"),
                         "3c8e9be5e7e184b21eaf45ba896c59e00b622f2d5db43bfb082fa3a111aa2569")
        self.assertEqual(file_sha256(ROOT / "思维过程/第109轮-2026-12-03.md"),
                         "1e86de14e8bc43f40f9da608d0946642b9af3216913fcf2b2ac4167e1d73d8b5")
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse(list(ROOT.glob("思维过程/分支01/第121轮*.md")))
        self.assertFalse(list((ROOT / "文档/分支01").rglob("*121*")))

    def test_11_file_and_stdin_cli_paths(self):
        main = ROOT / "src/typeb/transport/branch01_weighted_log_tower_recovery.py"
        independent = ROOT / "测试/只读分支01第109轮正幅值对数塔恢复验证.py"
        sample = subject.canonical_bytes(subject.sample_query())
        for program in (main, independent):
            sample_run = subprocess.run([sys.executable, "-B", str(program), "--sample"],
                                        cwd=ROOT, check=True, capture_output=True)
            self.assertEqual(sample_run.stderr, b"")
            self.assertEqual(hashlib.sha256(sample_run.stdout).hexdigest(), EXPECTED_SAMPLE)
            analysis = subprocess.run([sys.executable, "-B", str(program), "--analyze", "-"],
                                      cwd=ROOT, input=sample, check=True, capture_output=True)
            self.assertEqual(analysis.stderr, b"")
            self.assertEqual(hashlib.sha256(analysis.stdout).hexdigest(), EXPECTED_STANDARD_OUTPUT)
            full = subprocess.run([sys.executable, "-B", str(program), "--audit"],
                                  cwd=ROOT, check=True, capture_output=True)
            self.assertEqual(full.stderr, b"")
            self.assertEqual(hashlib.sha256(full.stdout).hexdigest(), EXPECTED_FULL_NEWLINE)

    def test_12_unique_witness_and_optional_registration_state(self):
        if not subject.WITNESS.exists():
            self.skipTest("unique witness deliberately awaits pre-witness acceptance")
        self.assertEqual(file_sha256(subject.WITNESS), EXPECTED_WITNESS)
        self.assertEqual(subject.WITNESS.stat().st_size, EXPECTED_AUDIT_BYTES)
        saved = subject.read_witness()
        self.assertEqual(subject.canonical_bytes(saved), subject.canonical_bytes(self.audit))
        registry = (ROOT / "分支01/主张登记.yaml").read_text()
        through = re.search(r"^[ \t]*through_round:[ \t]*(\d+)", registry, re.MULTILINE)
        self.assertIsNotNone(through)
        if int(through.group(1)) >= 120:
            self.assertIn("id: B01-T280", registry)
            self.assertIn("id: B01-T281", registry)
            self.assertNotIn("id: B01-T282", registry)
        else:
            self.assertEqual(int(through.group(1)), 119)
            self.assertNotIn("id: B01-T258", registry)
            self.assertNotIn("id: B01-T259", registry)


if __name__ == "__main__":
    unittest.main(verbosity=2)
