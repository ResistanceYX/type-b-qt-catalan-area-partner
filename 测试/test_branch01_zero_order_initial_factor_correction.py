"""Focused round-113 correction acceptance tests; never invoke a witness writer."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
from pathlib import Path
import subprocess
import sys
import unittest

from typeb.transport import branch01_zero_order_initial_factor_correction as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "c8142080800623db05e879a82285662dcf4f07fe1b9cb70128e1ef8268ef4426"
EXPECTED_AUDIT_BYTES = 326896
EXPECTED_ORDINARY = "f54ed42b08e666bb92e2ba48a435c737770aebe21db453bb16d8644f3fb64054"
EXPECTED_FULL_NEWLINE = "d84e09c45d392ca9f28bc05e2b14ecf0058ec666c21555f9efe97a4a2fcaa46a"
EXPECTED_STANDARD_OUTPUT = "70205552e550444ad388f45e5a258c5cb9a9ef6df0aa7288e032560ab390aa69"
EXPECTED_SAMPLE = "7152589a8c1b117c0b9b86c0fa0b1628e2339f07c25fae8491768fa2e4d18405"
EXPECTED_MAIN = "1d9fce537371eab11a1621ce9e7e06c6f11dbc1b0e342557741ab0e604edb27c"
EXPECTED_INDEPENDENT = "45b0b33fbcf788b878ab54bd11db4e682caae87379b6aca943a5cd696df15b0a"
EXPECTED_THEOREM = "9cd1f5ebc9be8f6a4c33fd0fabf8a3eb72c1c529e5619478051cdec7ea880ed9"
EXPECTED_ROUND112_WITNESS = "acd4d7832d8622cf46ee961bdeb0b9198f9ce33952be17bf2c10200bf88abb1e"


def load_independent():
    path = ROOT / "测试/只读分支01第113轮零阶初始因子勘误验证.py"
    spec = importlib.util.spec_from_file_location("round113_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def normalized(specification):
    query = subject.make_query(components=specification)
    components, _, _, _, _ = subject.normalize_query(query)
    return components


class Round113ZeroOrderInitialFactorCorrectionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.audit = subject.build_audit()
        cls.independent = load_independent()
        cls.independent_audit = cls.independent.build_audit()

    def test_01_dual_full_audit_and_frozen_source_identities(self):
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
            "src/typeb/transport/branch01_zero_order_initial_factor_correction.py": EXPECTED_MAIN,
            "测试/只读分支01第113轮零阶初始因子勘误验证.py": EXPECTED_INDEPENDENT,
            "文档/分支01/定理/横超射线值的零阶全非正尾初始因子勘误与精确恢复.md": EXPECTED_THEOREM,
            "src/typeb/transport/branch01_nonnegative_signed_tower_recovery.py": "daf47dd3db71e968c5a5a7e2eaaf1a8c9cf7c721e96422f74d75ba1220fae7ec",
            "测试/只读分支01第112轮非负阶符号对数塔恢复验证.py": "193f34516ae3b99deb732b31fec76ae94b01017f7de906117173cf1b52f5f251",
            "文档/分支01/定理/横超射线值的非负阶符号对数塔相变与恢复.md": "bf37aa996e382395be67253ca014a498941436c13a98ff5eb6ca61eab23effc4",
            "见证/运输/branch01-nonnegative-signed-tower-recovery.json": EXPECTED_ROUND112_WITNESS,
        }
        for relative, expected in identities.items():
            self.assertEqual(file_sha256(ROOT / relative), expected)
        source = (ROOT / "测试/只读分支01第113轮零阶初始因子勘误验证.py").read_text()
        self.assertNotIn("from typeb", source)
        self.assertNotIn("import typeb", source)
        self.assertNotIn("def write_witness", source)
        self.assertNotIn("--write-witness", source)

    def test_02_corrected_initial_factor_and_exact_envelopes(self):
        section = self.audit["zero_order_signed_phase_audit"]
        self.assertEqual(section["counts"]["phase_samples"], 6)
        self.assertEqual(section["counts"]["deep_initial_factor_counterexamples"], 1)
        for powers in ((), (-1,)):
            row = subject.component_envelope_asymptotic(3, 0, powers)
            self.assertEqual(row["terminal_tail"]["terminal_tail_minimum_value"], "3")
            self.assertEqual(row["terminal_tail"]["eventual_integer_minimizer"], "0")
            self.assertEqual(row["exact_for_all_time"], "G=c*(1+t), attained at k=0")
        deep = subject.component_envelope_asymptotic(3, 0, (-1, -2))
        terminal = deep["terminal_tail"]
        self.assertEqual(terminal["terminal_tail_minimum_value"], "3*log(e+1)^2")
        self.assertIsNone(terminal["terminal_tail_minimum_rational_value"])
        self.assertFalse(terminal["terminal_minimum_exact_rational"])
        self.assertTrue(terminal["terminal_minimum_exact_expression_certified"])
        self.assertTrue(terminal["initial_tail_value"]["q_0_strictly_greater_than_c"])
        self.assertEqual(deep["exact_for_all_time"],
                         "G=q_0*(1+t), attained at k=0; q_0=3*log(e+1)^2")
        mixed = subject.component_envelope_asymptotic(5, 0, (-1, 2, -3))
        self.assertIsNone(mixed["terminal_tail"]["terminal_tail_minimum_value"])
        self.assertTrue(mixed["terminal_tail"]["q_k_tends_to_infinity"])
        self.assertFalse(mixed["terminal_tail"]["numeric_minimization_or_solver_used"])

    def test_03_positive_first_shape_and_general_negative_first_rechecked(self):
        for powers, level in (((1, -2, 3), 1), ((0, "3/2", "-7/2"), 2), ((0, 0, 2), 3)):
            row = subject.component_envelope_asymptotic(7, 0, powers)
            self.assertEqual(row["zero_order_phase"], "eventually_decaying_positive_first")
            self.assertEqual(row["first_nonzero_log_level"], level)
            self.assertTrue(row["large_time_continuous_global_minimizer_unique"])
            self.assertIn("x_*~c*ell_r*t", row["optimizer_asymptotic"])
            self.assertEqual(row["constant_expression"], "7")
        certificate = subject.zero_order_shape_certificate()
        self.assertTrue(certificate["negative_first_eventual_integer_minimizer_unique"])
        self.assertFalse(certificate["all_nonpositive_vectors_q_0_equals_c_claimed"])
        self.assertTrue(certificate["deeper_negative_powers_require_initial_factors"])

    def test_04_three_tier_dominant_sets_unchanged(self):
        linear = normalized((("zero", 2, 0, ()), ("decay", 100, 0, (1,)),
                             ("positive", 7, 1, (-5,))))
        signature = subject.dominance_signature(linear)
        self.assertEqual(signature["regime"], "zero_order_nondecaying_linear")
        self.assertEqual(signature["minimum_log_powers"], [])
        self.assertEqual(signature["dominant_components"], ["zero"])
        decaying = normalized((("level_one", 50, 0, (1,)),
                               ("level_two", 3, 0, (0, 1, -100)), ("positive", 9, "1/10", (100,))))
        signature = subject.dominance_signature(decaying)
        self.assertEqual(signature["dominant_components"], ["level_two"])
        self.assertEqual(signature["minimum_log_powers"], ["0", "1", "-100"])
        positive = normalized((("a", 1, 1, (-1, 2)), ("b", 3, 2, (1,))))
        self.assertEqual(subject.dominance_signature(positive), subject.previous.dominance_signature(positive))

    def test_05_corrected_constants_and_endpoint_transfer(self):
        components = normalized((("zero", 2, 0, ()), ("grow", 3, 0, (-1, -2))))
        constant = subject.weighted_constant_certificate(components)
        self.assertIsNone(constant["constant_value"])
        self.assertEqual(constant["constant_exact_value"], "3*log(e+1)^2+2")
        self.assertIsNone(constant["same_amplitude_constant_power_certificate"])
        self.assertEqual(constant["exact_constant_power_certificate"]["value"], "3*log(e+1)^2+2")
        self.assertEqual(subject.transfer_limit(components, 0)["actual_ratio_limit"], "0")
        self.assertEqual(subject.transfer_limit(components, 1)["actual_ratio_limit"],
                         "1/(3*log(e+1)^2+2)")
        self.assertEqual(subject.transfer_limit(components, 2)["actual_ratio_limit"],
                         "2/(3*log(e+1)^2+2)")
        self.assertEqual(subject.transfer_limit(components, "infinity")["actual_limit_phase"], "infinity")
        decaying = normalized((("a", 2, 0, (1, -2)), ("b", 4, 0, (1, -2, 0))))
        self.assertEqual(subject.weighted_constant_certificate(decaying)["constant_value"], "6")
        self.assertEqual(subject.transfer_limit(decaying, 2)["actual_ratio_limit"], "1/3")

    def test_06_effective_recovery_and_candidate_uniqueness_unchanged(self):
        linear = normalized((("grow", 1, 0, (-1, -2)),))
        good = subject.calibration_certificate(linear, 1, ())
        self.assertTrue(good["is_universal_zero_limit_certificate"])
        self.assertEqual(good["calibrated_parameters"], {"cost_exponent": "1", "log_powers": []})
        raw = subject.calibration_certificate(linear, 1, (-1, -2))
        self.assertEqual(raw["classification"], "lower_parameters_false_zero_certificate")
        decaying = normalized((("a", 2, 0, (0, 1, -3)),))
        self.assertTrue(subject.calibration_certificate(decaying, 1, (0, 1, -3))[
            "is_universal_zero_limit_certificate"])
        for delta, lam in ((Fraction(1, 2), (0, 1, -3)), (2, (0, 1, -3)),
                           (1, (0, 0, -3)), (1, (0, 2, -3))):
            self.assertFalse(subject.calibration_certificate(decaying, delta, lam)[
                "is_universal_zero_limit_certificate"])
        self.assertEqual(subject.recovery_modulus(0, 3, 0, (-1, 2)), {"kind": "rational", "value": "0"})

    def test_07_two_separation_families_remain_amplitude_blind(self):
        section = self.audit["unified_candidate_uniqueness_audit"]
        self.assertEqual(section["counts"]["calibrated_count"], 4)
        self.assertEqual(section["counts"]["wrong_parameter_grid_coverage_check_count"], 17)
        self.assertEqual(section["rows_sha256"], "a06a4f07dd3f61f62cc50d4ed244ccd3ab9b1bb5601cae9c6a9605814eb302f5")
        self.assertTrue(section["two_families_cover_every_wrong_real_parameter_pair"])
        for row in section["lower_counterexamples"]:
            self.assertEqual(row["certificate"]["candidate_modulus_limit"], "0")
            self.assertFalse(row["certificate"]["actual_recovery"])
        for row in section["upper_counterexamples"]:
            self.assertEqual(row["certificate"]["candidate_modulus_limit"], "1")
            self.assertTrue(row["certificate"]["actual_recovery"])

    def test_08_round110_and_round111_frozen_embeddings(self):
        section = self.audit["round110_round111_embedding_and_nonidentifiability_audit"]
        self.assertEqual(section["counts"]["round110_full_query_exact_count"], 9)
        self.assertEqual(section["counts"]["round111_full_query_exact_count"], 9)
        self.assertEqual(section["round110_exact_rows_sha256"],
                         "9329449f16db64e8161440ab9dffcd3c76963774269314f4f56955ffa57fba86")
        self.assertEqual(section["round111_exact_rows_sha256"],
                         "8923f6be7980146e2b48f814612190bd80e0492fb32aa372d03bbd061c6aef5f")
        positive = normalized((("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1))))
        query = subject.make_query(components=(("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1))),
                                   time=3, cost=2, cost_exponent=2, candidate_log_powers=(-1, 2, -1))
        result = subject.analyze_target(query)
        old = subject.previous.analyze_target(subject.previous_query(positive, 3, 2, 2, (-1, 2, -1)))
        for key in ("dominance_signature", "component_envelope_asymptotics", "asymptotic_transfer",
                    "candidate_modulus_value", "calibrated_modulus_value", "calibration_certificate"):
            self.assertEqual(result[key], old[key])

    def test_09_rebuilt_nonidentifiability_and_explicit_erratum(self):
        certificate = subject.nonidentifiability_certificate()
        self.assertEqual(certificate["shared_exact_envelope"], "1+t")
        self.assertEqual(certificate["phase_pair"][1]["component_log_powers"], ["-1"])
        self.assertEqual(certificate["phase_pair"][1]["description"], "q_k=H_1(k+1)")
        self.assertFalse(certificate["retired_round112_pair"]["old_pair_valid"])
        self.assertEqual(certificate["retired_round112_pair"]["corrected_exact_envelope"],
                         "log(e+1)^2*(1+t)")
        erratum = self.audit["round112_erratum_audit"]
        self.assertEqual(erratum["counterexample"]["correct_q_0"], "log(e+1)^2")
        self.assertEqual(erratum["standard_query"]["correct_K"], "2+3*log(e+1)^2")
        self.assertFalse(erratum["historical_evidence_semantics"][
            "round112_final_closure_ok_proves_all_mathematics"])
        self.assertTrue(erratum["historical_evidence_semantics"]["old_witness_and_reports_preserved_as_history"])

    def test_10_standard_query_cli_and_finite_semantics(self):
        result = subject.analyze_target(subject.sample_query())
        self.assertEqual(result["unified_regime"], "zero_order_nondecaying_linear")
        certificate = result["asymptotic_transfer"]["weighted_constant_certificate"]
        self.assertIsNone(certificate["constant_value"])
        self.assertEqual(certificate["constant_exact_value"], "2+3*log(e+1)^2")
        self.assertEqual(result["calibration_certificate"]["calibrated_parameters"],
                         {"cost_exponent": "1", "log_powers": []})
        self.assertEqual(result["calibrated_modulus_value"], {"kind": "rational", "value": "1/2"})
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample = subject.canonical_bytes(subject.sample_query()) + b"\n"
        self.assertEqual(hashlib.sha256(sample).hexdigest(), EXPECTED_SAMPLE)
        command = [sys.executable, "-B", str(ROOT / "src/typeb/transport/branch01_zero_order_initial_factor_correction.py"),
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
        self.assertEqual(invalid["rows_sha256"], "af0a319dafc6048534a87d65cf6ecf2497e7f4ab39fd760ac223874d01d8172d")
        self.assertFalse(invalid["zero_order_itself_rejected"])
        self.assertTrue(invalid["negative_order_rejected"])
        self.assertFalse(invalid["signed_powers_rejected"])
        failures = self.audit["failure_classification_audit"]
        self.assertEqual(failures["counts"], {"preserved_category_count": 6,
                                               "refined_category_count": 8,
                                               "forbidden_step_count": 16})
        self.assertIn("setting q_0=c for every all-nonpositive vector", failures["forbidden_or_failed_steps"])
        self.assertIn("overwriting the round112 witness or silently rewriting its claims",
                      failures["forbidden_or_failed_steps"])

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
