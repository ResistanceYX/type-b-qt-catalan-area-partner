"""Focused round-114 all-real-order acceptance tests; never invoke a witness writer."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
from pathlib import Path
import subprocess
import sys
import unittest

from typeb.transport import branch01_all_real_order_terminal_growth as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "e19aa424ebda1a212a3326bb17880b6ed9c480ed1d5a7d534df83018b81a9f7a"
EXPECTED_AUDIT_BYTES = 370756
EXPECTED_ORDINARY = "d4ef8c50f5f66b15d68d7f1ad10938500a566b917137fb0a747cc6c16f3daf86"
EXPECTED_FULL_NEWLINE = "5e62875d802315634f5a5165f32e11fbbd025b77eb768eb9d97d5491549682c0"
EXPECTED_STANDARD_OUTPUT = "ba905a11b858ba086149afbe694ff3a8c118cb76aa351b9fc67ddc14a22a26a0"
EXPECTED_SAMPLE = "132a18eab5dbfa2d81fe6f4d6529c7f2c241cf3e76dd4cbe240e14b9f4e258f2"
EXPECTED_MAIN = "bb1d6387b3466ef7d8917a4b7fc7914658586edd0f0dc9a63e184820ac2c7862"
EXPECTED_INDEPENDENT = "f956ec60c353e9d6002de09c456129b490f4a91a58312f0d506d6294619ceeb4"
EXPECTED_THEOREM = "0f7a5962fd776537b251bce0ead1b83ece5f604a749d752adea6a5efea90c5cb"
EXPECTED_ROUND113_WITNESS = "c8142080800623db05e879a82285662dcf4f07fe1b9cb70128e1ef8268ef4426"


def load_independent():
    path = ROOT / "测试/只读分支01第114轮全实阶终端增长与支配验证.py"
    spec = importlib.util.spec_from_file_location("round114_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def normalized(specification):
    query = subject.make_query(components=specification)
    components, _, _, _, _ = subject.normalize_query(query)
    return components


class Round114AllRealOrderTerminalGrowthTests(unittest.TestCase):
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
            "src/typeb/transport/branch01_all_real_order_terminal_growth.py": EXPECTED_MAIN,
            "测试/只读分支01第114轮全实阶终端增长与支配验证.py": EXPECTED_INDEPENDENT,
            "文档/分支01/定理/横超射线值的全实阶终端增长统一直线支配与恢复.md": EXPECTED_THEOREM,
            "src/typeb/transport/branch01_zero_order_initial_factor_correction.py": "1d9fce537371eab11a1621ce9e7e06c6f11dbc1b0e342557741ab0e604edb27c",
            "测试/只读分支01第113轮零阶初始因子勘误验证.py": "45b0b33fbcf788b878ab54bd11db4e682caae87379b6aca943a5cd696df15b0a",
            "文档/分支01/定理/横超射线值的零阶全非正尾初始因子勘误与精确恢复.md": "9cd1f5ebc9be8f6a4c33fd0fabf8a3eb72c1c529e5619478051cdec7ea880ed9",
            "见证/运输/branch01-zero-order-initial-factor-correction.json": EXPECTED_ROUND113_WITNESS,
        }
        for relative, expected in identities.items():
            self.assertEqual(file_sha256(ROOT / relative), expected)
        source = (ROOT / "测试/只读分支01第114轮全实阶终端增长与支配验证.py").read_text()
        self.assertNotIn("from typeb", source)
        self.assertNotIn("import typeb", source)
        self.assertNotIn("def write_witness", source)
        self.assertNotIn("--write-witness", source)

    def test_02_negative_growth_and_all_nonpositive_exact_envelopes(self):
        section = self.audit["negative_order_terminal_growth_audit"]
        self.assertEqual(section["counts"]["negative_order_samples"], 6)
        self.assertEqual(section["counts"]["exact_monotone_terminal_samples"], 4)
        self.assertEqual(section["counts"]["symbolic_terminal_minimum_samples"], 2)
        for order, powers in ((-1, ()), ("-1/2", (-1,))):
            row = subject.component_envelope_asymptotic(3, order, powers)
            self.assertEqual(row["terminal_tail"]["terminal_tail_minimum_value"], "3")
            self.assertEqual(row["terminal_tail"]["eventual_integer_minimizer"], "0")
            self.assertIn("q_0=3", row["exact_for_all_time"])
            self.assertTrue(row["terminal_tail"]["global_q_strictly_increasing_from_k0"])
        deep = subject.component_envelope_asymptotic(3, -1, (-1, -2))
        terminal = deep["terminal_tail"]
        self.assertEqual(terminal["terminal_tail_minimum_value"], "3*log(e+1)^2")
        self.assertIsNone(terminal["terminal_tail_minimum_rational_value"])
        self.assertTrue(terminal["initial_tail_value"]["q_0_strictly_greater_than_c"])
        self.assertIn("q_0=3*log(e+1)^2", deep["exact_for_all_time"])
        fractional = subject.component_envelope_asymptotic("5/2", "-3/2", (0, -2, -1))
        self.assertEqual(fractional["terminal_tail"]["terminal_tail_minimum_value"],
                         "(5/2)*log(e+1)^2*log(e+log(e+1))")

    def test_03_general_negative_symbolic_minimum_and_proof_boundary(self):
        row = subject.component_envelope_asymptotic(5, -1, (-1, 2, -3))
        terminal = row["terminal_tail"]
        self.assertIsNone(terminal["terminal_tail_minimum_value"])
        self.assertFalse(terminal["terminal_minimum_exact_expression_certified"])
        self.assertTrue(terminal["q_k_tends_to_infinity"])
        self.assertIn("(b+o(1))", terminal["log_q_asymptotic"])
        self.assertEqual(terminal["eventual_integer_minimizer"], "least k attaining Q_min")
        self.assertFalse(terminal["general_Q_min_closed_form_claimed"])
        self.assertFalse(terminal["numeric_minimization_or_solver_used"])
        self.assertFalse(row["continuous_global_minimizer_uniqueness_claimed"])
        self.assertTrue(row["eventual_integer_minimizer_unique"])
        certificate = self.audit["negative_order_terminal_growth_audit"]["proof_certificate"]
        self.assertIn("finite initial set", certificate["Q_min_existence"])
        self.assertIn("k-k_q>0", certificate["same_minimum_competitors"])

    def test_04_terminal_linear_dominance_and_nonnegative_delegation(self):
        components = normalized((("negative", 1, -1, (-1,)), ("zero_constant", 2, 0, ()),
                                 ("zero_growing", 3, 0, (-1, -2)),
                                 ("zero_decaying", 100, 0, (0, 1, -3)),
                                 ("positive_order", 7, 1, (-5, 4))))
        signature = subject.dominance_signature(components)
        self.assertEqual(signature["regime"], "all_real_negative_order_terminal_linear")
        self.assertEqual(signature["dominant_components"], ["negative", "zero_constant", "zero_growing"])
        self.assertEqual(signature["negative_order_components"], ["negative"])
        self.assertEqual(signature["minimum_input_order"], "-1")
        self.assertEqual(signature["minimum_order"], "0")
        self.assertEqual(signature["effective_log_powers"], [])
        for specification in (
                (("zero", 2, 0, ()), ("grow", 3, 0, (-1, -2))),
                (("zero", 2, 0, (1, -2)), ("positive", 3, 1, (1,))),
                (("positive", 2, 1, (-1, 2, -1)),)):
            old_components = normalized(specification)
            self.assertEqual(subject.dominance_signature(old_components),
                             subject.previous.dominance_signature(old_components))

    def test_05_symbolic_constants_and_endpoint_transfer(self):
        components = normalized((("negative", 1, -1, (-1,)), ("zero", 2, 0, ()),
                                 ("grow", 3, 0, (-1, -2))))
        constant = subject.weighted_constant_certificate(components)
        self.assertIsNone(constant["constant_value"])
        self.assertEqual(constant["constant_exact_value"], "3*log(e+1)^2+1+2")
        self.assertEqual(subject.transfer_limit(components, 0)["actual_ratio_limit"], "0")
        self.assertEqual(subject.transfer_limit(components, 1)["actual_ratio_limit"],
                         "1/(3*log(e+1)^2+1+2)")
        self.assertEqual(subject.transfer_limit(components, "infinity")["actual_limit_phase"], "infinity")
        rational = normalized((("negative", 2, -2, ()), ("zero", 3, 0, ())))
        self.assertEqual(subject.weighted_constant_certificate(rational)["constant_value"], "5")
        self.assertEqual(subject.transfer_limit(rational, 2)["actual_ratio_limit"], "2/5")
        symbolic = normalized((("negative", 5, -1, (-1, 2, -3)),))
        self.assertEqual(subject.transfer_limit(symbolic, 1)["actual_ratio_limit"], "S^(-1)*rho")

    def test_06_effective_recovery_and_candidate_uniqueness(self):
        linear = normalized((("negative", 1, -1, (-1, -2)),))
        good = subject.calibration_certificate(linear, 1, ())
        self.assertTrue(good["is_universal_zero_limit_certificate"])
        self.assertEqual(good["calibrated_parameters"], {"cost_exponent": "1", "log_powers": []})
        raw = subject.calibration_certificate(linear, 1, (-1, -2))
        self.assertEqual(raw["classification"], "lower_parameters_false_zero_certificate")
        for delta, lam in ((Fraction(1, 2), ()), (2, ()), (1, (-1,)), (1, (1,)),
                           (1, (0, 0, -1))):
            self.assertFalse(subject.calibration_certificate(linear, delta, lam)[
                "is_universal_zero_limit_certificate"])
        decaying = normalized((("a", 2, 0, (0, 1, -3)),))
        self.assertTrue(subject.calibration_certificate(decaying, 1, (0, 1, -3))[
            "is_universal_zero_limit_certificate"])
        self.assertEqual(subject.recovery_modulus(0, 3, 0, (-1, 2)),
                         {"kind": "rational", "value": "0"})

    def test_07_two_separation_families_remain_amplitude_blind(self):
        section = self.audit["unified_candidate_uniqueness_audit"]
        self.assertEqual(section["counts"]["calibrated_count"], 4)
        self.assertEqual(section["counts"]["wrong_parameter_grid_coverage_check_count"], 18)
        self.assertEqual(section["rows_sha256"],
                         "ddf0bf9c03221d687abcdda92178e7c4b00e2f8239dd75ad2d6abbb8df234c66")
        self.assertTrue(section["two_families_cover_every_wrong_real_parameter_pair"])
        for row in section["lower_counterexamples"]:
            self.assertEqual(row["certificate"]["candidate_modulus_limit"], "0")
            self.assertFalse(row["certificate"]["actual_recovery"])
        for row in section["upper_counterexamples"]:
            self.assertEqual(row["certificate"]["candidate_modulus_limit"], "1")
            self.assertTrue(row["certificate"]["actual_recovery"])
        self.assertTrue(section["raw_negative_order_vector_is_false_zero"])

    def test_08_round113_full_nonnegative_embedding_and_old_rejections(self):
        section = self.audit["round113_embedding_and_nonidentifiability_audit"]
        self.assertEqual(section["counts"]["round113_full_query_exact_count"], 9)
        self.assertEqual(section["counts"]["old_schema_negative_order_rejection_count"], 3)
        self.assertEqual(section["round113_exact_rows_sha256"],
                         "ac08cce250c1ba3b952a9c42db2d78b9df3781b8447088090a83bf35f69f3759")
        specification = (("zero", 2, 0, ()), ("grow", 3, 0, (-1, -2)),
                         ("positive", 7, 1, (-5, 4)))
        components = normalized(specification)
        query = subject.make_query(components=specification, time=3, cost=2,
                                   cost_exponent=1, candidate_log_powers=())
        result = subject.analyze_target(query)
        old = subject.previous.analyze_target(subject.previous_query(components, 3, 2, 1, ()))
        for key in ("dominance_signature", "component_envelope_asymptotics", "asymptotic_transfer",
                    "candidate_modulus_value", "calibrated_modulus_value", "calibration_certificate"):
            self.assertEqual(result[key], old[key])
        self.assertTrue(result["round113_nonnegative_domain_delegated_exactly"])

    def test_09_cross_algebraic_order_exact_nonidentifiability(self):
        certificate = subject.nonidentifiability_certificate()
        self.assertEqual(certificate["shared_exact_envelope"], "1+t")
        self.assertEqual(certificate["shared_recovery_modulus"], "C/(1+t)")
        self.assertEqual(len(certificate["phase_triple"]), 3)
        self.assertEqual([row["component_order"] for row in certificate["phase_triple"]], ["0", "0", "-1"])
        self.assertEqual(certificate["phase_triple"][2]["description"], "q_k=(k+1)*H_1(k+1)")
        self.assertEqual(len({row["description"] for row in certificate["phase_triple"]}), 3)
        self.assertFalse(certificate["algebraic_order_sign_recoverable_from_envelope_and_modulus"])
        self.assertFalse(certificate["other_observables_claimed_nonidentifying"])
        self.assertEqual(certificate["amplitude_split"]["shared_K"], "5")

    def test_10_standard_query_cli_and_finite_semantics(self):
        result = subject.analyze_target(subject.sample_query())
        self.assertEqual(result["unified_regime"], "all_real_negative_order_terminal_linear")
        certificate = result["asymptotic_transfer"]["weighted_constant_certificate"]
        self.assertIsNone(certificate["constant_value"])
        self.assertEqual(certificate["constant_exact_value"], "1+2+3*log(e+1)^2")
        self.assertEqual(result["calibration_certificate"]["calibrated_parameters"],
                         {"cost_exponent": "1", "log_powers": []})
        self.assertEqual(result["calibrated_modulus_value"], {"kind": "rational", "value": "1/2"})
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample = subject.canonical_bytes(subject.sample_query()) + b"\n"
        self.assertEqual(hashlib.sha256(sample).hexdigest(), EXPECTED_SAMPLE)
        command = [sys.executable, "-B", str(ROOT / "src/typeb/transport/branch01_all_real_order_terminal_growth.py"),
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
        self.assertEqual(invalid["invalid_case_count"], 95)
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertEqual(invalid["rows_sha256"],
                         "72fb1eeffbf2c04cca9078be0f52b580bdc2ae514dd6ce6db107bb64ee6a4072")
        self.assertFalse(invalid["zero_order_itself_rejected"])
        self.assertFalse(invalid["negative_order_rejected"])
        self.assertTrue(invalid["legacy_round113_negative_order_rejected"])
        self.assertEqual(len(invalid["accepted_order_syntax"]), 6)
        self.assertFalse(invalid["signed_powers_rejected"])
        failures = self.audit["failure_classification_audit"]
        self.assertEqual(failures["counts"], {"preserved_category_count": 6,
                                               "refined_category_count": 8,
                                               "forbidden_step_count": 14})
        self.assertIn("numerical minimization of Q_min", failures["forbidden_or_failed_steps"])
        self.assertIn("overwriting round112 or round113 witnesses, reports or claims",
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
