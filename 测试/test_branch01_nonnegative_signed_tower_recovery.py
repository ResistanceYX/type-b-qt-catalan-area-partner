"""Focused round-112 acceptance tests; never invoke a witness writer."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
from pathlib import Path
import subprocess
import sys
import unittest

from typeb.transport import branch01_nonnegative_signed_tower_recovery as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "acd4d7832d8622cf46ee961bdeb0b9198f9ce33952be17bf2c10200bf88abb1e"
EXPECTED_AUDIT_BYTES = 270861
EXPECTED_ORDINARY = "c0b1a8eb254686a1a065b8afeaec871588247ea0d80701991200ebdab2941e71"
EXPECTED_FULL_NEWLINE = "e1bedad05b901f99f7bd367ecea5f2139630f15cd9a674541ce2381e71f9f591"
EXPECTED_STANDARD_OUTPUT = "9bc05e750090dc9a0f7a2df99b307db1a380514d6ed7bdef79644b274f5c975b"
EXPECTED_SAMPLE = "51098ef83a5841b3077750ec0e32923a7ae22abd72d3650f963927cd30e99519"
EXPECTED_MAIN = "daf47dd3db71e968c5a5a7e2eaaf1a8c9cf7c721e96422f74d75ba1220fae7ec"
EXPECTED_INDEPENDENT = "193f34516ae3b99deb732b31fec76ae94b01017f7de906117173cf1b52f5f251"
EXPECTED_THEOREM = "bf37aa996e382395be67253ca014a498941436c13a98ff5eb6ca61eab23effc4"


def load_independent():
    path = ROOT / "测试/只读分支01第112轮非负阶符号对数塔恢复验证.py"
    spec = importlib.util.spec_from_file_location("round112_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def normalized(specification):
    query = subject.make_query(components=specification)
    components, _, _, _, _ = subject.normalize_query(query)
    return components


class Round112NonnegativeSignedTowerRecoveryTests(unittest.TestCase):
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
        identities = {
            "src/typeb/transport/branch01_nonnegative_signed_tower_recovery.py": EXPECTED_MAIN,
            "测试/只读分支01第112轮非负阶符号对数塔恢复验证.py": EXPECTED_INDEPENDENT,
            "文档/分支01/定理/横超射线值的非负阶符号对数塔相变与恢复.md": EXPECTED_THEOREM,
        }
        for relative, expected in identities.items():
            self.assertEqual(file_sha256(ROOT / relative), expected)
        source = (ROOT / "测试/只读分支01第112轮非负阶符号对数塔恢复验证.py").read_text()
        self.assertNotIn("from typeb", source)
        self.assertNotIn("import typeb", source)
        self.assertNotIn("def write_witness", source)
        self.assertNotIn("--write-witness", source)

    def test_02_zero_order_nondecaying_phase_and_exact_envelopes(self):
        section = self.audit["zero_order_signed_phase_audit"]
        self.assertEqual(section["counts"]["phase_samples"], 6)
        for powers in ((), (-1,), (0, -2, -1)):
            row = subject.component_envelope_asymptotic(3, 0, powers)
            self.assertEqual(row["terminal_tail"]["terminal_tail_minimum_value"], "3")
            self.assertEqual(row["terminal_tail"]["eventual_integer_minimizer"], "0")
            self.assertEqual(row["exact_for_all_time"], "G=c*(1+t), attained at k=0")
        mixed = subject.component_envelope_asymptotic(5, 0, (-1, 2, -3))
        self.assertIsNone(mixed["terminal_tail"]["terminal_tail_minimum_value"])
        self.assertTrue(mixed["terminal_tail"]["q_k_tends_to_infinity"])
        self.assertTrue(mixed["eventual_integer_minimizer_unique"])
        self.assertFalse(mixed["terminal_tail"]["numeric_minimization_or_solver_used"])

    def test_03_zero_order_positive_first_shape_and_optimizer(self):
        for powers, level in (((1, -2, 3), 1), ((0, "3/2", "-7/2"), 2), ((0, 0, 2), 3)):
            row = subject.component_envelope_asymptotic(7, 0, powers)
            self.assertEqual(row["zero_order_phase"], "eventually_decaying_positive_first")
            self.assertEqual(row["first_nonzero_log_level"], level)
            self.assertTrue(row["large_time_continuous_global_minimizer_unique"])
            self.assertFalse(row["integer_minimizer_uniqueness_claimed"])
            self.assertIn("x_*~c*ell_r*t", row["optimizer_asymptotic"])
            self.assertIn("log^[r](t)^(-ell_r-1)", row["optimizer_asymptotic"])
            self.assertEqual(row["time_exponent"], "1")
            self.assertEqual(row["constant_expression"], "7")
        certificate = subject.zero_order_shape_certificate()
        self.assertIn("q''/q=B^2-B'", certificate["positive_first_second_derivative"])
        self.assertTrue(certificate["positive_first_eventual_q_strictly_convex"])

    def test_04_three_tier_complete_dominance(self):
        linear = normalized((("zero", 2, 0, ()), ("decay", 100, 0, (1,)),
                             ("positive", 7, 1, (-5,))))
        signature = subject.dominance_signature(linear)
        self.assertEqual(signature["regime"], "zero_order_nondecaying_linear")
        self.assertEqual(signature["minimum_log_powers"], [])
        self.assertEqual(signature["dominant_components"], ["zero"])
        decaying = normalized((("level_one", 50, 0, (1,)),
                               ("level_two", 3, 0, (0, 1, -100)), ("positive", 9, "1/10", (100,))))
        signature = subject.dominance_signature(decaying)
        self.assertEqual(signature["regime"], "zero_order_decaying_log_tower")
        self.assertEqual(signature["dominant_components"], ["level_two"])
        self.assertEqual(signature["minimum_log_powers"], ["0", "1", "-100"])
        positive = normalized((("a", 1, 1, (-1, 2)), ("b", 3, 2, (1,))))
        self.assertEqual(subject.dominance_signature(positive), subject.previous.dominance_signature(positive))

    def test_05_zero_order_constants_and_endpoint_transfer(self):
        components = normalized((("zero", 2, 0, ()), ("grow", 3, 0, (-1, -2))))
        constant = subject.weighted_constant_certificate(components)
        self.assertEqual(constant["constant_value"], "5")
        self.assertIsNone(constant["root_sum_expression"])
        self.assertEqual(constant["same_amplitude_constant_power_certificate"]["value"], "5")
        for rho, expected in ((0, "0"), (1, "1/5"), (2, "2/5")):
            self.assertEqual(subject.transfer_limit(components, rho)["actual_ratio_limit"], expected)
        self.assertEqual(subject.transfer_limit(components, "infinity")["actual_limit_phase"], "infinity")
        decaying = normalized((("a", 2, 0, (1, -2)), ("b", 4, 0, (1, -2, 0))))
        self.assertEqual(subject.weighted_constant_certificate(decaying)["constant_value"], "6")
        self.assertEqual(subject.transfer_limit(decaying, 2)["actual_ratio_limit"], "1/3")

    def test_06_effective_recovery_and_candidate_uniqueness(self):
        linear = normalized((("grow", 1, 0, (-1, -2)),))
        good = subject.calibration_certificate(linear, 1, ())
        self.assertTrue(good["is_universal_zero_limit_certificate"])
        self.assertEqual(good["calibrated_parameters"], {"cost_exponent": "1", "log_powers": []})
        raw = subject.calibration_certificate(linear, 1, (-1, -2))
        self.assertEqual(raw["classification"], "lower_parameters_false_zero_certificate")
        decaying = normalized((("a", 2, 0, (0, 1, -3)),))
        good = subject.calibration_certificate(decaying, 1, (0, 1, -3))
        self.assertTrue(good["is_universal_zero_limit_certificate"])
        for delta, lam in ((Fraction(1, 2), (0, 1, -3)), (2, (0, 1, -3)),
                           (1, (0, 0, -3)), (1, (0, 2, -3))):
            self.assertFalse(subject.calibration_certificate(decaying, delta, lam)["is_universal_zero_limit_certificate"])
        self.assertEqual(subject.recovery_modulus(0, 3, 0, (-1, 2)), {"kind": "rational", "value": "0"})

    def test_07_two_separation_families_are_amplitude_blind(self):
        section = self.audit["unified_candidate_uniqueness_audit"]
        self.assertEqual(section["counts"]["calibrated_count"], 4)
        self.assertEqual(section["counts"]["wrong_parameter_grid_coverage_check_count"], 17)
        self.assertTrue(section["two_families_cover_every_wrong_real_parameter_pair"])
        for row in section["lower_counterexamples"]:
            self.assertEqual(row["certificate"]["candidate_modulus_limit"], "0")
            self.assertFalse(row["certificate"]["actual_recovery"])
            self.assertFalse(row["certificate"]["cost_sequence_depends_on_amplitudes"])
        for row in section["upper_counterexamples"]:
            self.assertEqual(row["certificate"]["candidate_modulus_limit"], "1")
            self.assertTrue(row["certificate"]["actual_recovery"])
            self.assertFalse(row["certificate"]["cost_sequence_depends_on_amplitudes"])

    def test_08_round110_and_round111_frozen_embeddings(self):
        section = self.audit["round110_round111_embedding_and_nonidentifiability_audit"]
        self.assertEqual(section["counts"]["round110_full_query_exact_count"], 9)
        self.assertEqual(section["counts"]["round111_full_query_exact_count"], 9)
        self.assertEqual(section["counts"]["old_schema_zero_or_signed_rejection_count"], 2)
        positive = normalized((("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1))))
        query = subject.make_query(components=(("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1))),
                                   time=3, cost=2, cost_exponent=2, candidate_log_powers=(-1, 2, -1))
        result = subject.analyze_target(query)
        old = subject.previous.analyze_target(subject.previous_query(positive, 3, 2, 2, (-1, 2, -1)))
        for key in ("dominance_signature", "component_envelope_asymptotics", "asymptotic_transfer",
                    "candidate_modulus_value", "calibrated_modulus_value", "calibration_certificate"):
            self.assertEqual(result[key], old[key])

    def test_09_phase_and_decomposition_nonidentifiability(self):
        certificate = subject.nonidentifiability_certificate()
        self.assertEqual(certificate["shared_exact_envelope"], "1+t")
        self.assertEqual(certificate["shared_recovery_modulus"], "C/(1+t)")
        self.assertFalse(certificate["zero_order_phase_recoverable_from_envelope_and_modulus"])
        self.assertFalse(certificate["component_count_recoverable"])
        self.assertEqual(certificate["amplitude_split"]["shared_K"], "5")
        self.assertFalse(certificate["full_component_functions_claimed_indistinguishable"])
        self.assertFalse(certificate["other_observables_claimed_nonidentifying"])

    def test_10_standard_query_cli_and_finite_semantics(self):
        result = subject.analyze_target(subject.sample_query())
        self.assertEqual(result["unified_regime"], "zero_order_nondecaying_linear")
        self.assertEqual(result["asymptotic_transfer"]["weighted_constant_certificate"]["constant_value"], "5")
        self.assertEqual(result["calibration_certificate"]["calibrated_parameters"],
                         {"cost_exponent": "1", "log_powers": []})
        self.assertEqual(result["calibrated_modulus_value"], {"kind": "rational", "value": "1/2"})
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample = subject.canonical_bytes(subject.sample_query()) + b"\n"
        self.assertEqual(hashlib.sha256(sample).hexdigest(), EXPECTED_SAMPLE)
        command = [sys.executable, "-B", str(ROOT / "src/typeb/transport/branch01_nonnegative_signed_tower_recovery.py"),
                   "--analyze", "-"]
        completed = subprocess.run(command, cwd=ROOT, input=sample, capture_output=True)
        self.assertEqual(completed.returncode, 0)
        self.assertEqual(completed.stdout, raw)
        self.assertEqual(completed.stderr, b"")
        finite = self.audit["finite_target_semantics_audit"]
        self.assertEqual(finite["counts"]["semantic_field_check_count"], 48)
        self.assertFalse(finite["finite_query_infers_sequence_limit"])

    def test_11_invalid_inputs_and_failure_classification(self):
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], 92)
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertFalse(invalid["zero_order_itself_rejected"])
        self.assertTrue(invalid["negative_order_rejected"])
        self.assertFalse(invalid["signed_powers_rejected"])
        failures = self.audit["failure_classification_audit"]
        self.assertEqual(failures["counts"], {"preserved_category_count": 6,
                                               "refined_category_count": 8,
                                               "forbidden_step_count": 13})
        self.assertIn("numerical minimization of Q_min", failures["forbidden_or_failed_steps"])

    def test_12_saved_witness_exact_if_present(self):
        if not subject.WITNESS.exists():
            self.skipTest("unique witness has not yet been written")
        raw = subject.WITNESS.read_bytes()
        self.assertEqual(len(raw), EXPECTED_AUDIT_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_WITNESS)
        self.assertEqual(raw, subject.canonical_bytes(self.audit))
        self.assertEqual(subject.read_witness(), self.audit)
        self.assertEqual(self.independent.read_witness(), self.independent_audit)


if __name__ == "__main__":
    unittest.main()
