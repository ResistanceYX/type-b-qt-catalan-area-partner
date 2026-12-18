"""Focused round-106 acceptance tests; never invoke a witness writer."""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import importlib.util
from pathlib import Path
import re
import unittest

from typeb.transport import branch01_log_tail_recovery_uniqueness as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "c643226c63da0fe5fc27fc5c27994b2a058a6a870167a57ce4adcd84fde86e90"
EXPECTED_AUDIT_BYTES = 72132
EXPECTED_ORDINARY = "f68ff47af0836252c37eba5d8c77259262b61d7c1cef737e4c532da687b2a7bf"
EXPECTED_FULL_NEWLINE = "7d85fabe7c616fdfc632ee33d31fdd88a5058fc764e7bd0207eef0f93cda41b9"
EXPECTED_STANDARD_OUTPUT = "9727345fd136edd76586c233d168f44e932fab3f24a953d3cd34b98ac1822011"
EXPECTED_SAMPLE = "4c738e41609eb77bb164dd86927270c6145f621925681de82f9bd3d5bf1d1cb6"
EXPECTED_MAIN = "5671aab9c601566a7f68802924eccf63d960737b1836e4fa151ff42358bf6a6a"
EXPECTED_INDEPENDENT = "c1f7ffe4aadc5feea832eee128ad63efb5bf8c9114d197f1bdcf38224605926a"
EXPECTED_THEOREM = "bbc4ed126b773d0c0a1d8c268c40e3ad83a3ad783ca6c1fb123c3fcd6de81296"


def load_independent():
    path = ROOT / "测试/只读分支01第106轮对数尾恢复唯一性验证.py"
    spec = importlib.util.spec_from_file_location("round106_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def normalized(specification):
    query = subject.make_query(components=specification)
    components, _, _, _, _ = subject.normalize_query(query)
    return components


class Round106LogTailRecoveryUniquenessTests(unittest.TestCase):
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
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_log_tail_recovery_uniqueness.py"),
                         EXPECTED_MAIN)
        independent_path = ROOT / "测试/只读分支01第106轮对数尾恢复唯一性验证.py"
        self.assertEqual(file_sha256(independent_path), EXPECTED_INDEPENDENT)
        source = independent_path.read_text()
        for forbidden in ("from typeb", "import typeb", "def write_witness", "--write-witness"):
            self.assertNotIn(forbidden, source)
        self.assertNotIn('.open("xb")', source)
        self.assertNotIn(".open('xb')", source)
        self.assertIn("power += 1", source)

    def test_02_strict_schema_sample_and_exact_scope(self):
        query = subject.sample_query()
        result = subject.analyze_target(query)
        self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
        self.assertEqual(result["claim_ids"], ["B01-T252", "B01-T253"])
        self.assertEqual(result["dominance_signature"]["minimum_order"], "1")
        self.assertEqual(result["dominance_signature"]["minimum_log_power"], "1")
        self.assertEqual(result["dominance_signature"]["dominant_components"], ["log"])
        self.assertEqual(result["calibration_certificate"]["classification"], "calibrated")
        self.assertTrue(result["calibration_certificate"]["is_universal_zero_limit_certificate"])
        self.assertFalse(result["finite_query_infers_sequence_limit"])
        self.assertIn("every real a>0", result["mathematical_parameter_scope"])
        self.assertFalse(result["arbitrary_real_parameter_text_accepted"])
        self.assertFalse(result["floating_point_accepted"])
        self.assertFalse(result["numeric_root_finding_used"])
        self.assertFalse(result["solver_used"])
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample_raw = subject.canonical_bytes(query) + b"\n"
        self.assertEqual(hashlib.sha256(sample_raw).hexdigest(), EXPECTED_SAMPLE)
        mutations = (("order", "sqrt(2)"), ("order", 0.5), ("log_power", -1), ("log_power", 0.5))
        for field, value in mutations:
            changed = copy.deepcopy(query)
            changed["components"][0][field] = value
            with self.assertRaises(ValueError):
                subject.analyze_target(changed)
        for field, value in (("cost_exponent", 0), ("cost_exponent", "sqrt(2)"),
                             ("log_exponent", -1), ("log_exponent", 0.5)):
            changed = copy.deepcopy(query)
            changed["candidate_modulus"][field] = value
            with self.assertRaises(ValueError):
                subject.analyze_target(changed)

    def test_03_exact_constant_powers_and_limsup_transfer(self):
        audit = self.audit["asymptotic_transfer_and_constant_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "b98bf178db78d6a030fe79ac8f06514057ec126925ea962df3018a2aed4224d1")
        self.assertEqual(audit["constant_rows_sha256"],
                         "3c9b7be6b901ab97d76161e1afd5b85f38d3b58a52513549c876861cffcfa4ec")
        self.assertEqual(audit["counts"], {
            "mixed_family_count": 5, "exact_constant_power_count": 5,
            "endpoint_transfer_count": 20, "critical_round105_regression_count": 1})
        cases = [
            ((("a", 1, 0),), 2, "4"),
            ((("a", 1, 1),), 2, "8"),
            ((("a", 2, "1/2"),), 6, "2187/16"),
            ((("a", 1, 1), ("b", 1, 1), ("c", 2, 0)), 2, "32"),
            ((("a", "1/2", 3), ("b", 1, 0)), 3, "19683/256"),
        ]
        for specification, power, value in cases:
            certificate = subject.mixed_constant_power_certificate(normalized(specification))
            self.assertEqual((certificate["power"], certificate["value"]), (power, value))
            self.assertTrue(certificate["least_positive_power"])
        transfer = subject.asymptotic_transfer(normalized((("a", 1, 1),)))
        self.assertIn("limsup(C_n/F(t_n))", transfer["time_to_infinity_limsup_identity"])
        self.assertTrue(transfer["constant_formula_requires_time_to_infinity"])
        self.assertFalse(transfer["pointwise_ratio_equality_claimed"])
        self.assertFalse(audit["numeric_limits_or_roots_used"])

    def test_04_extended_endpoints_and_arbitrary_sequence_phases(self):
        components = normalized((("a", 1, 1),))
        expected = ((0, "zero", "0"), (1, "finite_positive", "1/(2*sqrt(2))"),
                    (2, "finite_positive", "K^(-1)*rho^(1/(m+1))"),
                    ("infinity", "infinity", "infinity"))
        for rho, phase, limit in expected:
            row = subject.transfer_limit(components, rho)
            self.assertEqual(row["actual_limit_phase"], phase)
            self.assertEqual(row["actual_ratio_limit"], limit)
            self.assertEqual(row["time_hypothesis"], "t_n->infinity")
        audit = self.audit["asymptotic_transfer_and_constant_audit"]
        self.assertEqual(audit["endpoint_transfer_rows_sha256"],
                         "0b0ca9be26d2847c1b1d7a2e021276e4a3b48a87bca0e10d0a1b0dcf7b002e2a")
        self.assertTrue(audit["limsup_transfer_covers_zero_finite_positive_and_infinity"])
        self.assertTrue(audit["arbitrary_sequence_phase_proof_uses_bounded_and_unbounded_time_subsequences"])
        self.assertEqual(subject.asymptotic_transfer(components)["phase_values"],
                         ["zero", "finite_positive", "infinity"])
        self.assertFalse(subject.asymptotic_transfer(components)["bounded_time_constant_transfer_claimed"])

    def test_05_unique_calibration_and_exhaustive_classification(self):
        audit = self.audit["uniqueness_and_separation_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "d3605359f8a6b0e32a04776127e1012744537bba0aab04dd7f10fa2d7d9d4342")
        self.assertEqual(audit["counts"], {
            "parameter_certificate_count": 10, "calibrated_count": 2,
            "lower_counterexample_count": 4, "upper_counterexample_count": 4,
            "wrong_parameter_grid_coverage_check_count": 24})
        components = normalized((("a", 1, 1),))
        cases = [((2, 1), "calibrated"), ((1, 0), "lower_parameters_false_zero_certificate"),
                 ((2, "1/2"), "lower_parameters_false_zero_certificate"),
                 ((3, 0), "upper_parameters_false_nonzero_certificate"),
                 ((2, 2), "upper_parameters_false_nonzero_certificate")]
        for (delta, lam), classification in cases:
            row = subject.calibration_certificate(components, delta, lam)
            self.assertEqual(row["classification"], classification)
            self.assertEqual(row["is_universal_zero_limit_certificate"], classification == "calibrated")
            self.assertEqual(row["calibrated_parameters"],
                             {"cost_exponent": "2", "log_exponent": "1"})
        self.assertTrue(audit["all_real_wrong_parameters_covered_by_two_symbolic_families"])
        self.assertFalse(audit["finite_grid_used_as_real_parameter_proof"])
        self.assertTrue(audit["uniqueness_limited_to_declared_two_exponent_family"])

    def test_06_two_explicit_separation_families(self):
        components = normalized((("a", 1, 1),))
        lower = subject.separation_family(components, 1, 0, "lower")
        self.assertEqual(lower["calibrated_modulus_exact"], "Rlog,n=1")
        self.assertEqual(lower["actual_ratio_limit"], "K^(-1)")
        self.assertEqual(lower["candidate_modulus_limit"], "0")
        self.assertEqual(lower["candidate_polynomial_exponent"], "-1/2")
        self.assertEqual(lower["candidate_log_exponent"], "-1/2")
        self.assertFalse(lower["actual_recovery"])
        upper = subject.separation_family(components, 3, 0, "upper")
        self.assertEqual(upper["candidate_modulus_exact"], "S_n=1")
        self.assertEqual(upper["calibrated_polynomial_exponent"], "-1/3")
        self.assertEqual(upper["calibrated_log_exponent"], "1")
        self.assertEqual(upper["calibrated_modulus_limit"], "0")
        self.assertTrue(upper["actual_recovery"])
        upper_log = subject.separation_family(components, 2, 2, "upper")
        self.assertEqual(upper_log["calibrated_polynomial_exponent"], "0")
        self.assertEqual(upper_log["calibrated_log_exponent"], "-1")
        self.assertEqual(upper_log["calibrated_vanishing_mechanism"], "negative_log_power")
        with self.assertRaises(ValueError):
            subject.separation_family(components, 3, 0, "lower")
        with self.assertRaises(ValueError):
            subject.separation_family(components, 1, 0, "upper")

    def test_07_old_coordinate_impossibility_and_critical_regression(self):
        audit = self.audit["old_coordinate_impossibility_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "8b29e67ba302fe47b3a38b18a99a4d4ee5b5c911051079630c161566af24d375")
        self.assertEqual(audit["counts"], {
            "round105_old_coordinate_family_count": 5, "positive_log_old_modulus_failure_count": 4,
            "new_direct_old_candidate_separation_count": 4, "critical_transfer_regression_count": 1})
        old = subject.calibration_certificate(normalized((("a", 1, 1),)), 2, 0)
        self.assertFalse(old["is_universal_zero_limit_certificate"])
        self.assertTrue(old["old_coordinate_impossibility_when_ell_positive"])
        self.assertEqual(old["explicit_separation_family"]["side"], "lower")
        self.assertTrue(audit["old_coordinate_separation_is_predecessor_result_not_new_claim"])
        self.assertTrue(audit["new_result_is_global_uniqueness_and_exact_transfer"])
        self.assertFalse(audit["all_conceivable_observables_proved_impossible"])
        critical = subject.transfer_limit(normalized((("a", 1, 1),)), 1)
        self.assertEqual(critical["actual_ratio_limit"], "1/(2*sqrt(2))")

    def test_08_algebraic_embedding_and_frozen_predecessor(self):
        audit = self.audit["algebraic_embedding_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "0f23a2c3b3d7c5df577fbe44bcba159b29a482bce2305e76a91d2149218f19a1")
        self.assertEqual(audit["counts"], {
            "exact_modulus_equality_count": 27, "integer_order_count": 3,
            "fractional_order_symbolic_certificate_count": 1})
        components = normalized((("a", 1, 0), ("b", 2, 0)))
        candidate = subject.candidate_modulus(1, 1, 2, 0)
        baseline = subject.previous.recovery_moduli(1, Fraction(1), Fraction(0), 1)
        self.assertEqual(candidate, baseline["old_modulus"])
        self.assertEqual(candidate, baseline["log_modulus"])
        self.assertEqual(candidate, {"kind": "rational", "value": "1/2"})
        self.assertTrue(audit["old_algebraic_tail_law_exactly_embedded"])
        self.assertFalse(audit["round105_witness_rewritten"])
        self.assertEqual(file_sha256(ROOT / "见证/运输/branch01-log-algebraic-tail-foundation.json"),
                         subject.PREVIOUS_WITNESS_SHA256)
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_log_algebraic_tail_foundation.py"),
                         "4ec68e0c40b0f84af1c85318d2d7004c4f31dd042ff69f69f2899bb8be2ef9fa")
        self.assertEqual(file_sha256(ROOT / "测试/只读分支01第105轮对数代数尾验证.py"),
                         "a07f6e96b14ae995a241d5e9f3c0788f80f320f492fd67ec4f88589a3aa0cd9f")

    def test_09_failure_classification_and_scope_boundaries(self):
        audit = self.audit["failure_classification_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "1364ff5fb37cb41568844ac9e61ca68ab76be9508ecc154e61f1c8bbb60070fa")
        self.assertEqual(audit["counts"], {
            "preserved_category_count": 4, "refined_category_count": 4, "forbidden_step_count": 8})
        boundaries = self.audit["boundaries"]
        self.assertTrue(boundaries["time_to_infinity_limsup_constant_transfer_proved"])
        self.assertTrue(boundaries["arbitrary_sequence_three_phase_equivalence_proved"])
        self.assertTrue(boundaries["two_exponent_candidate_unique_calibration_proved"])
        self.assertTrue(boundaries["two_explicit_counterexample_families_cover_every_wrong_parameter_pair"])
        self.assertFalse(boundaries["constant_transfer_claimed_for_bounded_time"])
        self.assertFalse(boundaries["uniqueness_against_every_conceivable_observable_claimed"])
        self.assertFalse(boundaries["arbitrary_nonalgebraic_tails_covered"])
        self.assertFalse(boundaries["independent_component_times_covered"])
        self.assertFalse(boundaries["round107_formal_objects_created"])

    def test_10_external_examples_invalid_inputs_and_permutations(self):
        external = self.audit["external_examples"]
        self.assertEqual(external["rows_sha256"],
                         "1f850046dee9064b432f3c0e17e093e4f472c53bfcfd8409dc7d464772115192")
        self.assertEqual(external["counts"], {
            "external_example_count": 6, "permutation_check_count": 6,
            "semantic_field_check_count": 31})
        finite = self.audit["finite_query_semantics_audit"]
        self.assertEqual(finite["rows_sha256"],
                         "ebcf8d6fe08173543a4687c34c0efe6ab377370579cebab7f759b46bafe4f0d6")
        self.assertEqual(finite["counts"], {
            "finite_query_count": 5, "permutation_check_count": 5, "semantic_field_check_count": 20})
        self.assertTrue(finite["finite_query_is_a_symbolic_certificate_not_a_sequence"])
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], len(invalid["rows"]))
        self.assertEqual(invalid["invalid_case_count"], 60)
        self.assertEqual(invalid["violation_count"], 0)
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertTrue(invalid["candidate_exponent_domain_strictly_checked"])
        query = subject.sample_query()
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(query)),
                         subject.canonical_bytes(subject.analyze_target(reversed_query)))

    def test_11_formal_theorem_and_frozen_repository_boundaries(self):
        theorem_path = ROOT / "文档/分支01/定理/横超射线值的对数尾恢复唯一标定与坐标不可能性.md"
        self.assertEqual(file_sha256(theorem_path), EXPECTED_THEOREM)
        text = theorem_path.read_text()
        for phrase in ("B01-T252", "B01-T253", "1/(2\\sqrt2)", "不自动开始第107轮",
                       "NO_GIT_METADATA: local commit not performed"):
            self.assertIn(phrase, text)
        self.assertNotIn("equivalently", text)
        self.assertEqual(text.count("\\("), text.count("\\)"))
        self.assertEqual(text.count("\\["), text.count("\\]"))
        self.assertEqual(file_sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        self.assertEqual(file_sha256(ROOT / "测试/test_第106轮.py"),
                         "d19907b13315dcf9c79783e838cff45aba6e2b07cdc002b020eb9a024d0d93cd")
        self.assertEqual(file_sha256(ROOT / "思维过程/第106轮-2026-12-03.md"),
                         "9877ee7bbd4855664d4220ae50b5670bd107d2624bf178520b95cb7ea7f05f9a")
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse(list(ROOT.glob("src/typeb/transport/*round121*")))
        self.assertFalse(list(ROOT.glob("思维过程/分支01/第121轮*.md")))
        self.assertFalse(list((ROOT / "文档/分支01").rglob("*121*")))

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
            self.assertIn("id: B01-T252", registry)
            self.assertIn("id: B01-T253", registry)
            self.assertIn("id: B01-T254", registry)
            self.assertIn("id: B01-T255", registry)
            self.assertIn("id: B01-T256", registry)
            self.assertIn("id: B01-T257", registry)
            self.assertIn("id: B01-T280", registry)
            self.assertIn("id: B01-T281", registry)
            self.assertNotIn("id: B01-T282", registry)
        else:
            self.assertEqual(int(through.group(1)), 119)


if __name__ == "__main__":
    unittest.main(verbosity=2)
