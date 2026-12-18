"""Focused round-110 acceptance tests; never invoke a witness writer."""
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

from typeb.transport import branch01_critical_log_tower_recovery as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "d9101461a1ba34a7a47d723608dde6bf6d4bf66d281c059639f6933c4a087b0d"
EXPECTED_AUDIT_BYTES = 593488
EXPECTED_ORDINARY = "8c7877b372864b4ffa946c5a8c7171db8dbb07e1fcb7eafd954a5fb61ff91ce8"
EXPECTED_FULL_NEWLINE = "96a31a6a6ac78edbda712d09bc4311a8866b70c21f782ae84744b75187b3f959"
EXPECTED_STANDARD_OUTPUT = "851e253108ebd180881fee09efed99b544e30aca7b5c049b122dacd8418b1f30"
EXPECTED_SAMPLE = "f05607f7fdc14295e89e8b24d61b080b0a2531c5f65d379b85bf3913cb57dfab"
EXPECTED_MAIN = "cee9ed1b551cce079aab69a483dce7684b0c8346a2e75bb4c77f87a539e7e134"
EXPECTED_INDEPENDENT = "9bd6b5d8e2dc4a72b0dbf977ab5560d6642b367f410063b40d061845324a7abd"
EXPECTED_THEOREM = "0c02202578f9025ab97e213c5f8c22b043fb5f3c6c5357600746dac8c57d377f"


def load_independent():
    path = ROOT / "测试/只读分支01第110轮零阶对数塔恢复验证.py"
    spec = importlib.util.spec_from_file_location("round110_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def normalized(specification):
    query = subject.make_query(components=specification)
    components, _, _, _, _ = subject.normalize_query(query)
    return components


class Round110CriticalLogTowerRecoveryTests(unittest.TestCase):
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
        main_path = ROOT / "src/typeb/transport/branch01_critical_log_tower_recovery.py"
        self.assertEqual(file_sha256(main_path), EXPECTED_MAIN)
        independent_path = ROOT / "测试/只读分支01第110轮零阶对数塔恢复验证.py"
        self.assertEqual(file_sha256(independent_path), EXPECTED_INDEPENDENT)
        source = independent_path.read_text()
        for forbidden in ("from typeb", "import typeb", "def write_witness", "--write-witness"):
            self.assertNotIn(forbidden, source)
        self.assertNotIn('.open("xb")', source)
        self.assertNotIn(".open('xb')", source)
        self.assertIn("只读分支01第109轮正幅值对数塔恢复验证.py", source)
        self.assertIn("root sums are defined only in the strictly positive-order regime", source)
        self.assertEqual(self.audit["round"], 110)
        self.assertEqual(self.audit["claim_ids"], ["B01-T260", "B01-T261"])

    def test_02_strict_schema_sample_and_exact_scope(self):
        query = subject.sample_query()
        result = subject.analyze_target(query)
        self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
        self.assertEqual(result["claim_ids"], ["B01-T260", "B01-T261"])
        signature = result["dominance_signature"]
        self.assertEqual(signature["minimum_order"], "0")
        self.assertEqual(signature["minimum_log_powers"], ["1", "1", "1"])
        self.assertEqual(signature["dominant_components"], ["critical_double", "critical_triple"])
        self.assertEqual([row["amplitude"] for row in result["components"]], ["2", "3", "100", "50"])
        weighted = result["asymptotic_transfer"]["weighted_constant_certificate"]
        self.assertEqual(weighted["critical_amplitude_sum_power_certificate"]["value"], "5")
        self.assertEqual(weighted["critical_amplitude_sum_power_certificate"]["power"], 1)
        self.assertIsNone(weighted["root_sum"])
        self.assertIsNone(weighted["same_amplitude_constant_power_certificate"])
        certificate = result["calibration_certificate"]
        self.assertEqual(certificate["classification"], "calibrated")
        self.assertTrue(certificate["is_universal_zero_limit_certificate"])
        self.assertFalse(certificate["amplitudes_change_calibration_exponents"])
        self.assertFalse(result["finite_query_infers_sequence_limit"])
        self.assertIn("a_alpha>=0", result["mathematical_parameter_scope"])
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
                     ("order", -1), ("order", "pi"),
                     ("log_powers", [1, -1, 1]), ("log_powers", [1, 0.5, 1]))
        for field, value in mutations:
            changed = copy.deepcopy(query)
            changed["components"][0][field] = value
            with self.assertRaises(ValueError):
                subject.analyze_target(changed)
        accepted_zero = copy.deepcopy(query)
        accepted_zero["components"][0]["order"] = 0
        self.assertEqual(subject.analyze_target(accepted_zero)["dominance_signature"]["minimum_order"], "0")

    def test_03_critical_asymptotics_and_separate_constant_regimes(self):
        audit = self.audit["critical_tower_dominance_asymptotic_and_transfer_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "f0497f12faad61abf3ae91ac0820acabfe4057a1bbf3399ad710353976d61e07")
        self.assertEqual(audit["constant_rows_sha256"],
                         "73b26097e75d70b143d95f3436ec432a44e5410b1ded9c221b40b7b9ec764738")
        self.assertEqual(audit["amplitude_invariance_rows_sha256"],
                         "6fb2c44ffdd5388c63a8521e2845f636bdc202f5c7ec6eec9643a9386f4cb266")
        self.assertEqual(audit["counts"], {
            "mixed_family_count": 10, "zero_order_family_count": 6,
            "positive_order_family_count": 4, "critical_amplitude_sum_certificate_count": 6,
            "positive_radical_sum_family_count": 4, "constant_tail_exact_count": 1,
            "endpoint_transfer_count": 40, "amplitude_invariance_count": 10,
            "general_dominance_class_count": 3, "round109_compatible_class_count": 5,
            "observed_difference_level_count": 4})
        constant = subject.component_envelope_asymptotic(3, 0, ())
        self.assertTrue(constant["constant_tail"])
        self.assertFalse(constant["tail_tends_to_zero"])
        self.assertEqual(constant["constant_tail_exact_envelope"], "c*(1+t)")
        self.assertEqual(constant["optimizer_asymptotic"], "k=0 exactly")
        self.assertIn("not applicable", constant["optimizer_log_asymptotics"])
        self.assertEqual(constant["constant_expression"], "c")
        nonzero = subject.component_envelope_asymptotic("5/2", 0, (0, 2, "1/3"))
        self.assertTrue(nonzero["strict_convexity_for_nonzero_vector"])
        self.assertEqual(nonzero["first_positive_log_level"], 2)
        self.assertEqual(nonzero["constant_expression"], "c")
        self.assertFalse(nonzero["positive_order_stationary_formula_applied"])
        zero = subject.weighted_constant_certificate(normalized(
            (("a", 1, 0, (1,)), ("b", 4, 0, (1, 0)))))
        self.assertEqual(zero["critical_amplitude_sum_power_certificate"]["value"], "5")
        self.assertEqual(zero["critical_amplitude_sum_power_certificate"]["power"], 1)
        self.assertIsNone(zero["root_sum"])
        with self.assertRaises(ValueError):
            subject.dominant_root_terms(normalized((("a", 1, 0, (1,)),)))
        positive = subject.weighted_constant_certificate(normalized(
            (("a", 2, 1, (1, 1, 2)), ("b", 2, 1, (1, 1, 2, 0)))))
        self.assertEqual(positive["same_amplitude_constant_power_certificate"]["value"], "64")
        self.assertTrue(positive["round109_positive_order_law_exact"])
        self.assertIsNone(positive["critical_amplitude_sum_power_certificate"])

    def test_04_extended_endpoints_and_amplitude_blind_transfer(self):
        components = normalized((("a", 7, 0, (1, 1, 1, 5)), ("b", 3, 0, (1, 1, 1, 5, 0))))
        for rho, phase, limit in ((0, "zero", "0"), (1, "finite_positive", "1/10"),
                                  (2, "finite_positive", "1/5"),
                                  ("infinity", "infinity", "infinity")):
            row = subject.transfer_limit(components, rho)
            self.assertEqual(row["actual_limit_phase"], phase)
            self.assertEqual(row["actual_ratio_limit"], limit)
            self.assertEqual(row["time_hypothesis"], "t_n->infinity")
        audit = self.audit["critical_tower_dominance_asymptotic_and_transfer_audit"]
        self.assertEqual(audit["endpoint_transfer_rows_sha256"],
                         "b0266d68b3e1f403ac27343447c4732bd7d86470ae8f98d3c8c0616588293575")
        transfer = subject.asymptotic_transfer(components)
        self.assertEqual(transfer["phase_values"], ["zero", "finite_positive", "infinity"])
        self.assertEqual(transfer["d"], "1")
        self.assertFalse(transfer["calibrated_modulus_depends_on_amplitudes"])
        self.assertFalse(transfer["pointwise_ratio_equality_claimed"])
        self.assertFalse(transfer["bounded_time_constant_transfer_claimed"])

    def test_05_unique_amplitude_blind_calibration_and_two_families(self):
        audit = self.audit["critical_amplitude_blind_uniqueness_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "c56ba58fb558c8e989391cb97b14b3696c25fa3039958bcf8874ddb821bb38d8")
        self.assertEqual(audit["counts"], {
            "parameter_certificate_count": 20, "zero_order_parameter_certificate_count": 17,
            "positive_order_parameter_certificate_count": 3, "calibrated_count": 4,
            "lower_counterexample_count": 8, "upper_counterexample_count": 8,
            "amplitude_blindness_check_count": 20, "vanishing_mechanism_count": 6,
            "wrong_parameter_grid_coverage_check_count": 63})
        components = normalized((("a", 2, 0, (1, 1, 2, 1)), ("b", 4, 0, (1, 1, 2, 1))))
        for parameters, classification in [
                ((1, (1, 1, 2, 1)), "calibrated"),
                ((1, (1, 1, 2, 1, 0)), "calibrated"),
                (("1/2", (9, 9, 9, 9, 9)), "lower_parameters_false_zero_certificate"),
                ((1, (1, 1, 1, 99)), "lower_parameters_false_zero_certificate"),
                ((1, (1, 1, 2, 0)), "lower_parameters_false_zero_certificate"),
                ((2, ()), "upper_parameters_false_nonzero_certificate"),
                ((1, (1, 1, 3)), "upper_parameters_false_nonzero_certificate"),
                ((1, (1, 1, 2, 1, 1)), "upper_parameters_false_nonzero_certificate")]:
            row = subject.calibration_certificate(components, *parameters)
            self.assertEqual(row["classification"], classification)
            self.assertEqual(row["calibrated_parameters"],
                             {"cost_exponent": "1", "log_powers": ["1", "1", "2", "1"]})
        lower = subject.separation_family(components, 1, (1, 1, 1, 99), "lower")
        self.assertEqual(lower["calibrated_modulus_exact"], "Rtower,n=1")
        self.assertEqual(lower["candidate_modulus_limit"], "0")
        self.assertFalse(lower["cost_sequence_depends_on_amplitudes"])
        upper = subject.separation_family(components, 1, (1, 1, 2, 1, 1), "upper")
        self.assertEqual(upper["candidate_modulus_exact"], "S_n=1")
        self.assertEqual(upper["calibrated_modulus_limit"], "0")
        self.assertFalse(upper["cost_sequence_depends_on_amplitudes"])
        self.assertTrue(audit["all_real_wrong_parameters_covered_by_two_symbolic_families"])
        self.assertFalse(audit["candidate_construction_uses_amplitudes"])
        self.assertFalse(audit["finite_grid_used_as_real_parameter_proof"])

    def test_06_explicit_zero_and_positive_order_nonidentifiability(self):
        certificate = subject.nonidentifiability_certificate()
        self.assertEqual(certificate["shared_K_expression"], "5")
        self.assertEqual(certificate["shared_K_first_power"], "5")
        self.assertEqual(certificate["shared_recovery_modulus"], "Rtower=C*L_1(t)/(1+t)")
        split, single = certificate["rows"]
        self.assertEqual(split["dominant_amplitudes"], ["1", "4"])
        self.assertEqual(single["dominant_amplitudes"], ["5"])
        self.assertEqual(split["K_first_power"], single["K_first_power"])
        self.assertEqual(split["recovery_modulus"], single["recovery_modulus"])
        self.assertIsNone(split["weighted_constant_certificate"]["same_amplitude_constant_power_certificate"])
        self.assertEqual(single["weighted_constant_certificate"]["same_amplitude_constant_power_certificate"]["value"], "5")
        self.assertTrue(certificate["amplitude_sum_recoverable_from_K"])
        self.assertFalse(certificate["root_sum_recoverable_in_zero_order_regime"])
        self.assertFalse(certificate["component_count_recoverable"])
        self.assertFalse(certificate["individual_amplitudes_recoverable"])
        positive = certificate["round109_positive_order_nonidentifiability"]
        self.assertEqual(positive["shared_K_expression"], "6*sqrt(2)")
        self.assertEqual(positive["shared_K_squared"], "72")
        self.assertEqual(positive["shared_recovery_modulus"], "Rtower=C^2*L_1(t)/(1+t)")
        self.assertTrue(positive["root_sum_recoverable_from_K"])
        self.assertFalse(certificate["full_component_functions_claimed_indistinguishable"])
        self.assertFalse(certificate["other_observables_claimed_nonidentifying"])
        audit = self.audit["round109_embedding_and_critical_nonidentifiability_audit"]
        self.assertEqual(audit["nonidentifiability_sha256"],
                         "d798e4be89e189f2c5de901f01b339c0e61f323a1cb1c5bfa3734a743ac6dcb4")

    def test_07_round109_strictly_positive_order_exact_embedding(self):
        audit = self.audit["round109_embedding_and_critical_nonidentifiability_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "7032354587b205e2a52525a232b4643932a5fd7495a2021d0ec9fc840525fadf")
        self.assertEqual(audit["exact_modulus_rows_sha256"],
                         "e7244251e6eeac7dcc629fdc47b97f5a86fabc3ac5ff2ace0195cf7d3872b2f8")
        self.assertEqual(audit["counts"], {
            "exact_modulus_equality_count": 64, "exact_constant_power_equality_count": 64,
            "exact_signature_equality_count": 64, "exact_transfer_embedding_count": 4,
            "round109_zero_order_rejection_check_count": 1,
            "explicit_critical_nonidentifiability_pair_count": 1,
            "preserved_positive_nonidentifiability_pair_count": 1,
            "amplitude_blind_modulus_check_count": 8})
        components = normalized((("a", 4, 1, (1, 1)),))
        old_query = subject.previous.make_query(components=(("a", 4, 1, (1, 1)),),
                                                 time=1, cost=1, cost_exponent=2,
                                                 candidate_log_powers=(1, 1))
        old = subject.previous.analyze_target(old_query)
        self.assertEqual(subject.candidate_modulus(1, 1, 2, (1, 1)), old["candidate_modulus_value"])
        self.assertEqual(subject.recovery_modulus(1, 1, 1, (1, 1)), old["calibrated_modulus_value"])
        new_constant = subject.weighted_constant_certificate(components)
        old_constant = old["asymptotic_transfer"]["weighted_constant_certificate"]
        self.assertEqual(new_constant["same_amplitude_constant_power_certificate"],
                         old_constant["same_amplitude_constant_power_certificate"])
        self.assertTrue(new_constant["round109_positive_order_law_exact"])
        with self.assertRaises(ValueError):
            subject.previous.normalize_query(subject.previous.make_query(
                components=(("a", 1, 0, (1,)),)))
        self.assertEqual(file_sha256(ROOT / "见证/运输/branch01-weighted-log-tower-recovery.json"),
                         subject.PREVIOUS_WITNESS_SHA256)
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_weighted_log_tower_recovery.py"),
                         "7bf635a26edb4a42c28a99499fe12b5d14e5753b9ca6dd1d6da0d5bbbca7ee81")
        self.assertEqual(file_sha256(ROOT / "测试/只读分支01第109轮正幅值对数塔恢复验证.py"),
                         "0d62655e6215f22e70bf22c7656fe766d306213ea6b6ac4fb0ae331565072b5b")
        self.assertFalse(audit["round109_witness_rewritten"])

    def test_08_external_examples_invalid_inputs_and_permutations(self):
        external = self.audit["external_examples"]
        self.assertEqual(external["rows_sha256"],
                         "d3c74e9e980c9e0593a0e54bb815985f027ccbf8e1dc4b635cccda03f4bb9dd8")
        self.assertEqual(external["counts"], {
            "external_example_count": 10, "zero_order_external_example_count": 5,
            "positive_order_external_example_count": 5, "permutation_check_count": 10,
            "semantic_field_check_count": 50})
        finite = self.audit["finite_query_semantics_audit"]
        self.assertEqual(finite["rows_sha256"],
                         "7d86277f28d553db37590f7377627e2133b463ab7ec186df12ba9066db528e81")
        self.assertEqual(finite["counts"], {
            "finite_query_count": 10, "permutation_check_count": 10,
            "semantic_field_check_count": 70})
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], 87)
        self.assertEqual(invalid["rows_sha256"],
                         "06931340be1436d309e4e863a5ce05b792f3d370d6483b4d081467448b203d13")
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertTrue(invalid["zero_order_accepted_while_negative_order_rejected"])
        self.assertTrue(invalid["amplitude_domain_strictly_checked"])
        query = subject.sample_query()
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(query)),
                         subject.canonical_bytes(subject.analyze_target(reversed_query)))

    def test_09_failure_classification_and_scope_boundaries(self):
        audit = self.audit["failure_classification_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "c0c444bd00a84e4e995a807d9ee100a3763f8fb1bae6da26c898312fe8b8d0dc")
        self.assertEqual(audit["counts"], {
            "preserved_category_count": 7, "refined_category_count": 8,
            "forbidden_step_count": 18})
        boundaries = self.audit["boundaries"]
        self.assertTrue(boundaries["arbitrary_nonnegative_real_orders_covered"])
        self.assertTrue(boundaries["arbitrary_positive_real_amplitudes_covered"])
        self.assertTrue(boundaries["zero_order_pure_log_tower_asymptotic_proved"])
        self.assertTrue(boundaries["zero_order_dominant_amplitude_sum_proved"])
        self.assertTrue(boundaries["positive_order_weighted_dominant_root_sum_proved"])
        self.assertTrue(boundaries["component_decomposition_nonidentifiable_from_constant_and_modulus_proved"])
        self.assertFalse(boundaries["zero_order_substituted_into_positive_order_formula"])
        self.assertFalse(boundaries["zero_order_root_sum_used"])
        self.assertFalse(boundaries["negative_algebraic_orders_covered"])
        self.assertFalse(boundaries["negative_log_powers_covered"])
        self.assertFalse(boundaries["nonidentifiability_claimed_for_every_observable"])
        self.assertFalse(boundaries["absolute_least_rational_K_power_claimed"])
        self.assertFalse(boundaries["round066_formal_objects_created"])
        self.assertTrue(boundaries["round110_formal_objects_created"])
        self.assertFalse(boundaries["round111_formal_objects_created"])

    def test_10_formal_theorem_and_frozen_repository_boundaries(self):
        theorem_path = ROOT / "文档/分支01/定理/横超射线值的零阶临界对数塔支配与恢复.md"
        self.assertEqual(file_sha256(theorem_path), EXPECTED_THEOREM)
        text = theorem_path.read_text()
        for phrase in ("B01-T260", "B01-T261", "不自动开始第111轮",
                       "NO_GIT_METADATA: local commit not performed", "K^1=5", "K^2=72",
                       "规范表示的唯一性", "不读取保存目标反推公式"):
            self.assertIn(phrase, text)
        self.assertEqual(text.count("\\("), text.count("\\)"))
        self.assertEqual(text.count("\\["), text.count("\\]"))
        self.assertEqual(file_sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        self.assertEqual(file_sha256(ROOT / "测试/test_第110轮.py"),
                         "ede9c3c52546b5424b4db41fc6d35521bfe99b72af3a64e72870a714c1c0b8eb")
        self.assertEqual(file_sha256(ROOT / "思维过程/第110轮-2026-12-03.md"),
                         "49dca05592348d41ee4c2be1f957223f110b36c3a08949941dabc3ca0616186d")
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse(list(ROOT.glob("思维过程/分支01/第121轮*.md")))
        self.assertFalse(list((ROOT / "文档/分支01").rglob("*121*")))

    def test_11_file_and_stdin_cli_paths(self):
        main = ROOT / "src/typeb/transport/branch01_critical_log_tower_recovery.py"
        independent = ROOT / "测试/只读分支01第110轮零阶对数塔恢复验证.py"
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
            self.assertNotIn("id: B01-T260", registry)
            self.assertNotIn("id: B01-T261", registry)


if __name__ == "__main__":
    unittest.main(verbosity=2)
