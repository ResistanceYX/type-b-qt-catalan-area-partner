"""Focused round-111 acceptance tests; never invoke a witness writer."""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import importlib.util
from pathlib import Path
import re
import subprocess
import sys
import unittest

from typeb.transport import branch01_signed_log_tower_recovery as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "942cc2b431adfe1afa20fd4dbcf406dc04daa8fd10ca0f8946b972166e5046df"
EXPECTED_AUDIT_BYTES = 643416
EXPECTED_ORDINARY = "2008b32844d59b0881a750ad97a6c0c97ecb8077855cc0ed1af67482bc6a3498"
EXPECTED_FULL_NEWLINE = "eb2e01f5ba9d6b7a036d73f27ce2c74bd16719d0ff77bf54840e423f6e792495"
EXPECTED_STANDARD_OUTPUT = "678ae0f10c7744b611769c98f9f869b44fe2e9d390f6fce9761dc5b38886e72e"
EXPECTED_SAMPLE = "72e14d8949cd0cc22ec684abf6c135d60e1cd1f9e66173c0f9bbb8bd4aa86330"
EXPECTED_MAIN = "dca4032206a174fbf9b15354b74dadd81a33300ff669e744f4556678d9c75470"
EXPECTED_INDEPENDENT = "58e767ecdeef3a4ec3e94b85d77e19689ebf36dc492228ca9d5fe2837e78762c"
EXPECTED_THEOREM = "bd16dbfc4227b9796a5f831c40f540c10166b23ca337e3496a0564eae052bbbf"


def load_independent():
    path = ROOT / "测试/只读分支01第111轮实对数幂对数塔恢复验证.py"
    spec = importlib.util.spec_from_file_location("round111_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def normalized(specification):
    query = subject.make_query(components=specification)
    components, _, _, _, _ = subject.normalize_query(query)
    return components


class Round111SignedLogTowerRecoveryTests(unittest.TestCase):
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
        main_path = ROOT / "src/typeb/transport/branch01_signed_log_tower_recovery.py"
        independent_path = ROOT / "测试/只读分支01第111轮实对数幂对数塔恢复验证.py"
        self.assertEqual(file_sha256(main_path), EXPECTED_MAIN)
        self.assertEqual(file_sha256(independent_path), EXPECTED_INDEPENDENT)
        source = independent_path.read_text()
        for forbidden in ("from typeb", "import typeb", "def write_witness", "--write-witness"):
            self.assertNotIn(forbidden, source)
        self.assertNotIn('.open("xb")', source)
        self.assertNotIn(".open('xb')", source)
        self.assertIn("signed_log_derivative_certificate", source)
        self.assertIn("round111_frozen_previous_independent", source)
        self.assertEqual(self.audit["round"], 111)
        self.assertEqual(self.audit["claim_ids"], ["B01-T262", "B01-T263"])
        self.assertFalse(self.audit["construction"]["reads_saved_round111_target"])

    def test_02_strict_schema_signed_acceptance_and_exact_scope(self):
        query = subject.sample_query()
        result = subject.analyze_target(query)
        self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
        self.assertEqual(result["claim_ids"], ["B01-T262", "B01-T263"])
        signature = result["dominance_signature"]
        self.assertEqual(signature["minimum_order"], "1")
        self.assertEqual(signature["minimum_log_powers"], ["-1", "2", "-1"])
        self.assertEqual(signature["dominant_components"],
                         ["negative_first", "negative_first_trailing"])
        self.assertTrue(signature["negative_log_powers_present"])
        self.assertFalse(signature["negative_powers_reverse_or_weakens_lexicographic_dominance"])
        self.assertEqual(result["candidate_modulus_value"]["lambda"], ["-1", "2", "-1"])
        self.assertEqual(result["calibrated_modulus_value"]["ell_*"], ["-1", "2", "-1"])
        self.assertEqual(result["calibration_certificate"]["classification"], "calibrated")
        self.assertTrue(result["negative_log_powers_admitted"])
        self.assertFalse(result["zero_or_negative_algebraic_order_admitted"])
        self.assertIn("arbitrary real log powers", result["mathematical_parameter_scope"])
        self.assertFalse(result["arbitrary_real_parameter_text_accepted"])
        self.assertFalse(result["floating_point_accepted"])
        self.assertFalse(result["numeric_root_finding_used"])
        self.assertFalse(result["solver_used"])
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample_raw = subject.canonical_bytes(query) + b"\n"
        self.assertEqual(hashlib.sha256(sample_raw).hexdigest(), EXPECTED_SAMPLE)
        for field, value in (("amplitude", 0), ("amplitude", "-2"),
                             ("order", 0), ("order", "-1"), ("order", "1.0"),
                             ("log_powers", [1, 0.5, 1])):
            changed = copy.deepcopy(query)
            changed["components"][0][field] = value
            with self.assertRaises(ValueError):
                subject.analyze_target(changed)
        for powers in ((-1,), ("-2/3",), (1, -2, 3), (0, "-4/5", "-6/7")):
            changed = subject.make_query(components=(("a", 1, 1, powers),),
                                         cost_exponent=2, candidate_log_powers=powers)
            accepted = subject.analyze_target(changed)
            self.assertEqual(accepted["calibration_certificate"]["classification"], "calibrated")

    def test_03_eventual_shape_and_large_time_unique_optimizer(self):
        audit = self.audit["signed_analytic_core_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "f124626207e8e2d2aba9381a210f76c2ce69f9ffbd3f256c7ef9b9263d388405")
        proof = audit["proof_certificate"]
        self.assertEqual(proof["first_limit"], "x*B(x)->0 for every finite real vector ell")
        self.assertIn("a*(a+1)/x^2+o(x^(-2))", proof["second_derivative_identity"])
        self.assertTrue(proof["eventual_q_decreasing"])
        self.assertTrue(proof["eventual_q_strictly_convex"])
        self.assertTrue(proof["large_time_continuous_global_minimizer_unique"])
        self.assertFalse(proof["integer_minimizer_uniqueness_claimed"])
        self.assertFalse(proof["B_globally_positive_claimed"])
        self.assertFalse(proof["B_globally_decreasing_claimed"])
        self.assertTrue(audit["first_log_level_has_reciprocal_d_factor"])
        self.assertFalse(audit["deeper_log_levels_have_extra_d_factor"])
        row = subject.component_envelope_asymptotic(2, "1/2", (-3, "5/2", "-7/3"))
        self.assertEqual(row["log_tower_exponents"], ["2", "-5/3", "14/9"])
        self.assertEqual(row["signed_log_derivative_certificate"], proof)
        self.assertIn("H_1(x_*)~log(t)/(a+1)", row["optimizer_log_asymptotics"])

    def test_04_signed_constants_and_reciprocal_power_certificates(self):
        audit = self.audit["signed_tower_dominance_asymptotic_and_transfer_audit"]
        self.assertEqual(audit["constant_rows_sha256"],
                         "8f063a9bb892ed64a35f51a2e197d2233f479bb66daa2fe2e8095659df2dcc6b")
        cases = [
            ((("a", 1, 1, (-1, 2, -3)),), 2, "2", "-1"),
            ((("a", 9, 1, (-1, 2, -3)),), 2, "18", "-1"),
            ((("a", 1, 1, (1, -2, 3)),), 2, "8", "1"),
            ((("a", 2, "1/2", ("-3/2", "-5/2", "-7/3")),), 3, "8", "-3"),
            ((("a", 1, 1, (-2, 4)),), 2, "1", "-2"),
            ((("a", 2, 1, (-1, 1, 2)), ("b", 2, 1, (-1, 1, 2, 0))), 2, "16", "-1"),
            ((("a", 2, 1, (1, 1, 2)), ("b", 2, 1, (1, 1, 2, 0))), 2, "64", "1"),
        ]
        for specification, power, value, second_exponent in cases:
            certificate = subject.weighted_constant_certificate(normalized(specification))
            same = certificate["same_amplitude_constant_power_certificate"]
            self.assertEqual((same["power"], same["value"]), (power, value))
            self.assertEqual(same["second_integral_exponent"], second_exponent)
            self.assertTrue(same["least_positive_power_with_separately_integral_exponents"])
            self.assertFalse(same["least_positive_rational_K_power_claimed"])
            self.assertFalse(same["deeper_log_denominators_enter_power"])
        nonuniform = subject.weighted_constant_certificate(normalized(
            (("a", 1, 1, (-1, 2)), ("b", 4, 1, (-1, 2)))))
        self.assertIsNone(nonuniform["same_amplitude_constant_power_certificate"])
        self.assertTrue(nonuniform["negative_first_power_uses_reciprocal_exact_factor"])
        self.assertFalse(nonuniform["general_nonuniform_rational_power_nonexistence_claimed"])

    def test_05_signed_lexicographic_dominance_and_endpoint_transfer(self):
        audit = self.audit["signed_tower_dominance_asymptotic_and_transfer_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "33c389b0ba8590918e75899d090d5ea9f1a4dc699a7ad51779eafbc44fcb9e06")
        self.assertEqual(audit["endpoint_transfer_rows_sha256"],
                         "25e6dd35fa7a587c8f33aa4069c798bef0386fcd13b258ee9ffab7102039a278")
        self.assertEqual(audit["counts"], {
            "mixed_family_count": 11, "equal_amplitude_power_certificate_count": 10,
            "negative_first_power_certificate_count": 7, "nonuniform_radical_sum_count": 1,
            "endpoint_transfer_count": 44, "amplitude_invariance_count": 11,
            "general_dominance_class_count": 3, "round108_compatible_class_count": 5,
            "observed_difference_level_count": 4})
        components = normalized((("a", 2, 1, (-1, 2, -3, 4)),))
        for rho, phase, limit in ((0, "zero", "0"), (1, "finite_positive", "K^(-1)"),
                                  (2, "finite_positive", "K^(-1)*rho^(1/(m+1))"),
                                  ("infinity", "infinity", "infinity")):
            row = subject.transfer_limit(components, rho)
            self.assertEqual(row["actual_limit_phase"], phase)
            self.assertEqual(row["actual_ratio_limit"], limit)
            self.assertEqual(row["time_hypothesis"], "t_n->infinity")
        transfer = subject.asymptotic_transfer(components)
        self.assertEqual(transfer["phase_values"], ["zero", "finite_positive", "infinity"])
        self.assertFalse(transfer["pointwise_ratio_equality_claimed"])
        self.assertFalse(transfer["bounded_time_constant_transfer_claimed"])

    def test_06_unique_signed_calibration_and_two_families(self):
        audit = self.audit["signed_uniqueness_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "83b561c9f51aead7bc1e6bffed20ba440ff79d60ac982ab97a490fffda7405d1")
        self.assertEqual(audit["counts"], {
            "parameter_certificate_count": 18, "calibrated_count": 4,
            "lower_counterexample_count": 8, "upper_counterexample_count": 6,
            "amplitude_blindness_check_count": 18, "vanishing_mechanism_count": 6,
            "wrong_parameter_grid_coverage_check_count": 69})
        components = normalized((("a", 1, 1, (-1, 2, -1, 1)),
                                 ("b", 4, 1, (-1, 2, -1, 1))))
        for parameters, classification in [
                ((2, (-1, 2, -1, 1)), "calibrated"),
                ((2, (-1, 2, -1, 1, 0)), "calibrated"),
                (("3/2", (-9, -9)), "lower_parameters_false_zero_certificate"),
                ((2, (-2, 99)), "lower_parameters_false_zero_certificate"),
                ((2, (-1, 2, -2, 99)), "lower_parameters_false_zero_certificate"),
                ((2, (-1, 2, -1, 1, -1)), "lower_parameters_false_zero_certificate"),
                ((3, ()), "upper_parameters_false_nonzero_certificate"),
                ((2, (-1, 2, 0)), "upper_parameters_false_nonzero_certificate"),
                ((2, (-1, 2, -1, 1, 1)), "upper_parameters_false_nonzero_certificate")]:
            row = subject.calibration_certificate(components, *parameters)
            self.assertEqual(row["classification"], classification)
            self.assertEqual(row["calibrated_parameters"],
                             {"cost_exponent": "2", "log_powers": ["-1", "2", "-1", "1"]})
            self.assertFalse(row["negative_candidate_powers_rejected"])
        lower = subject.separation_family(components, 2, (-2, 99), "lower")
        self.assertEqual(lower["calibrated_modulus_exact"], "Rtower,n=1")
        self.assertEqual(lower["candidate_modulus_limit"], "0")
        self.assertFalse(lower["cost_sequence_depends_on_amplitudes"])
        upper = subject.separation_family(components, 2, (-1, 2, -1, 1, 1), "upper")
        self.assertEqual(upper["candidate_modulus_exact"], "S_n=1")
        self.assertEqual(upper["calibrated_modulus_limit"], "0")
        self.assertFalse(upper["cost_sequence_depends_on_amplitudes"])
        self.assertTrue(audit["all_real_wrong_signed_parameters_covered_by_two_symbolic_families"])
        self.assertFalse(audit["finite_grid_used_as_real_parameter_proof"])

    def test_07_positive_and_signed_nonidentifiability(self):
        certificate = subject.nonidentifiability_certificate()
        self.assertEqual(certificate["shared_K_expression"], "6*sqrt(2)")
        self.assertEqual(certificate["shared_K_squared"], "72")
        self.assertEqual(certificate["shared_recovery_modulus"], "Rtower=C^2*L_1(t)/(1+t)")
        self.assertEqual(certificate["signed_shared_K_expression"], "3*sqrt(2)")
        self.assertEqual(certificate["signed_shared_K_squared"], "18")
        self.assertEqual(certificate["signed_shared_recovery_modulus"],
                         "Rtower=C^2*L_1(t)^(-1)*L_2(t)^2*L_3(t)^(-3)/(1+t)")
        for rows in (certificate["rows"], certificate["signed_rows"]):
            split, single = rows
            self.assertEqual(split["dominant_amplitudes"], ["1", "4"])
            self.assertEqual(single["dominant_amplitudes"], ["9"])
            self.assertEqual(split["K_squared"], single["K_squared"])
            self.assertEqual(split["recovery_modulus"], single["recovery_modulus"])
            self.assertIsNone(split["weighted_constant_certificate"]["same_amplitude_constant_power_certificate"])
        self.assertEqual(certificate["signed_rows"][1]["weighted_constant_certificate"]
                         ["same_amplitude_constant_power_certificate"]["value"], "18")
        self.assertFalse(certificate["component_count_recoverable"])
        self.assertFalse(certificate["individual_amplitudes_recoverable"])
        self.assertFalse(certificate["full_component_functions_claimed_indistinguishable"])
        self.assertFalse(certificate["other_observables_claimed_nonidentifying"])

    def test_08_round110_exact_embedding_and_old_schema_rejection(self):
        audit = self.audit["round110_embedding_and_signed_nonidentifiability_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "84e82cd436e1a31a47f865666fa686df6ff6e9a9fa0a3483d97d0b6f61ef0560")
        self.assertEqual(audit["exact_modulus_rows_sha256"],
                         "100359eb14a5c7ae419150f775cdb042af86ecf5b7fdc3866e0217ae336e6530")
        self.assertEqual(audit["nonidentifiability_sha256"],
                         "cf1e8b766f72ceef9b7d9b3a14dc97e92c32a578c0d7508cc64594fd7d3c9546")
        self.assertEqual(audit["counts"], {
            "exact_modulus_equality_count": 96, "exact_constant_power_equality_count": 96,
            "exact_signature_equality_count": 96, "exact_component_formula_equality_count": 96,
            "exact_transfer_embedding_count": 4, "old_schema_negative_power_rejection_count": 2,
            "new_schema_nonpositive_order_rejection_count": 2,
            "explicit_nonidentifiability_pair_count": 2, "signed_local_modulus_check_count": 2})
        components = normalized((("a", 4, 1, (1, 1)),))
        old_query = subject.previous.make_query(components=(("a", 4, 1, (1, 1)),),
                                                 time=1, cost=1, cost_exponent=2,
                                                 candidate_log_powers=(1, 1))
        old = subject.previous.analyze_target(old_query)
        self.assertEqual(subject.candidate_modulus(1, 1, 2, (1, 1)), old["candidate_modulus_value"])
        self.assertEqual(subject.recovery_modulus(1, 1, 1, (1, 1)), old["calibrated_modulus_value"])
        for old_module in (subject.previous, subject.previous.previous):
            with self.assertRaises(ValueError):
                old_module.normalize_query(old_module.make_query(
                    components=(("a", 1, 1, (-1,)),)))
        signed = subject.recovery_modulus(1, 1, 1, (-1,))
        self.assertEqual(signed["kind"], "exact_finite_log_tower_algebraic_expression")
        self.assertEqual(signed["ell_*"], ["-1"])
        signed_components = normalized((("a", 1, 1, (1,)),))
        certificate = subject.calibration_certificate(signed_components, 2, (-1,))
        self.assertFalse(certificate["round110_componentwise_embedding_exact"])
        self.assertTrue(certificate["round110_law_embedding_exact"])
        self.assertEqual(file_sha256(ROOT / "见证/运输/branch01-critical-log-tower-recovery.json"),
                         subject.PREVIOUS_WITNESS_SHA256)
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_critical_log_tower_recovery.py"),
                         "cee9ed1b551cce079aab69a483dce7684b0c8346a2e75bb4c77f87a539e7e134")
        self.assertEqual(file_sha256(ROOT / "测试/只读分支01第110轮零阶对数塔恢复验证.py"),
                         "9bd6b5d8e2dc4a72b0dbf977ab5560d6642b367f410063b40d061845324a7abd")
        self.assertFalse(audit["round110_witness_rewritten"])
        self.assertFalse(audit["signed_moduli_delegated_to_sign_restricted_old_functions"])

    def test_09_external_finite_targets_invalid_inputs_and_permutations(self):
        external = self.audit["external_examples"]
        self.assertEqual(external["rows_sha256"],
                         "f301e4013e2422eb67265becba92d955f85d875ee4124cd56d39dcb873dac0a1")
        self.assertEqual(external["counts"], {
            "external_example_count": 12, "permutation_check_count": 12,
            "semantic_field_check_count": 60})
        finite = self.audit["finite_target_semantics_audit"]
        self.assertEqual(finite["rows_sha256"],
                         "07b4888e0ca329730351511147575745b1ee3b57a8c2d44d736f3b3954eccf4f")
        self.assertEqual(finite["counts"], {
            "finite_query_count": 8, "permutation_check_count": 8,
            "semantic_field_check_count": 48})
        self.assertTrue(finite["finite_target_audit_separately_named"])
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], 85)
        self.assertEqual(invalid["rows_sha256"],
                         "e0f93bbdf0a8ad12a412e89dd44199f2c7a06b20b3c7c8b5d32e9f1b1f9b2b94")
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertTrue(invalid["signed_rational_powers_accepted"])
        self.assertTrue(invalid["strictly_positive_order_checked"])
        query = subject.sample_query()
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(query)),
                         subject.canonical_bytes(subject.analyze_target(reversed_query)))

    def test_10_formal_theorem_and_frozen_repository_boundaries(self):
        theorem_path = ROOT / "文档/分支01/定理/横超射线值的实对数幂对数塔支配与恢复.md"
        self.assertEqual(file_sha256(theorem_path), EXPECTED_THEOREM)
        text = theorem_path.read_text()
        for phrase in ("B01-T262", "B01-T263", "不自动开始第112轮",
                       "NO_GIT_METADATA: local commit not performed", "K^2=18",
                       "最终严格凸", "不声称从 \\(x=1\\) 起全局单调或全局凸",
                       "不自动开始第112轮", "不声称每个时间的整数最小点都绝无并列"):
            self.assertIn(phrase, text)
        self.assertEqual(text.count("\\("), text.count("\\)"))
        self.assertEqual(text.count("\\["), text.count("\\]"))
        self.assertEqual(file_sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        self.assertEqual(file_sha256(ROOT / "测试/test_第111轮.py"),
                         "ab92855e845688b2be911183477d8ddd31b446f1e99024bd660fc3c3f448e9b8")
        self.assertEqual(file_sha256(ROOT / "思维过程/第111轮-2026-12-03.md"),
                         "1f924237482fe3c063a94b092f7df0c6d57ee46a9c318271bcb9f300f098b01e")
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse(list(ROOT.glob("思维过程/分支01/第121轮*.md")))
        self.assertFalse(list((ROOT / "文档/分支01").rglob("*121*")))
        failures = self.audit["failure_classification_audit"]
        self.assertEqual(failures["counts"],
                         {"preserved_category_count": 6, "refined_category_count": 8,
                          "forbidden_step_count": 13})

    def test_11_file_and_stdin_cli_paths(self):
        main = ROOT / "src/typeb/transport/branch01_signed_log_tower_recovery.py"
        independent = ROOT / "测试/只读分支01第111轮实对数幂对数塔恢复验证.py"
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
            self.assertNotIn("id: B01-T262", registry)
            self.assertNotIn("id: B01-T263", registry)


if __name__ == "__main__":
    unittest.main(verbosity=2)
