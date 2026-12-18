"""Focused round-107 acceptance tests; never invoke a witness writer."""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import importlib.util
from pathlib import Path
import re
import unittest

from typeb.transport import branch01_iterated_log_tail_recovery as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "44a04e193ce3e8ecb1d2ea0b135484bd5009edc53a37a274b631e6393c6d0aa1"
EXPECTED_AUDIT_BYTES = 110656
EXPECTED_ORDINARY = "ea8956e5a32a216bf66bf73ed6e40e44e463664f8229db978c1e9fa978be4ce3"
EXPECTED_FULL_NEWLINE = "00aa71364aa75c45d326bec4e7cf6568709805e7d1b749c06ac0cc4b37358e55"
EXPECTED_STANDARD_OUTPUT = "2d8ab96bfd7c7f73511e8ccc38d52d97a586040f6718e3e5a44b4ad4206329e3"
EXPECTED_SAMPLE = "3b5f41b927e42ee7d95bcc5d099b4ac424f13d8062ab816b5ca2cf43dce2b459"
EXPECTED_MAIN = "addad1359d3e5b176e10022112a967b649811cf3aec3995ea37de1e16508748f"
EXPECTED_INDEPENDENT = "92c1eaf392021803ba584907dd045aa83b22c513ee98c2c378b7d19be9119d2b"
EXPECTED_THEOREM = "f74f592c1ae95e3bb7505d8e20cfbdefb292319e879273cd40df8c1a38ddda4d"


def load_independent():
    path = ROOT / "测试/只读分支01第107轮迭代对数尾恢复验证.py"
    spec = importlib.util.spec_from_file_location("round107_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def normalized(specification):
    query = subject.make_query(components=specification)
    components, _, _, _, _, _ = subject.normalize_query(query)
    return components


class Round107IteratedLogTailRecoveryTests(unittest.TestCase):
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
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_iterated_log_tail_recovery.py"),
                         EXPECTED_MAIN)
        independent_path = ROOT / "测试/只读分支01第107轮迭代对数尾恢复验证.py"
        self.assertEqual(file_sha256(independent_path), EXPECTED_INDEPENDENT)
        source = independent_path.read_text()
        for forbidden in ("from typeb", "import typeb", "def write_witness", "--write-witness"):
            self.assertNotIn(forbidden, source)
        self.assertNotIn('.open("xb")', source)
        self.assertNotIn(".open('xb')", source)
        self.assertIn("power += 1", source)
        self.assertNotIn("gcd(", source)

    def test_02_strict_schema_sample_and_exact_scope(self):
        query = subject.sample_query()
        result = subject.analyze_target(query)
        self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
        self.assertEqual(result["claim_ids"], ["B01-T254", "B01-T255"])
        self.assertEqual(result["dominance_signature"]["minimum_order"], "1")
        self.assertEqual(result["dominance_signature"]["minimum_log_power"], "1")
        self.assertEqual(result["dominance_signature"]["minimum_iter_log_power"], "1")
        self.assertEqual(result["dominance_signature"]["dominant_components"], ["iterated"])
        self.assertEqual(result["calibration_certificate"]["classification"], "calibrated")
        self.assertTrue(result["calibration_certificate"]["is_universal_zero_limit_certificate"])
        self.assertFalse(result["finite_query_infers_sequence_limit"])
        self.assertIn("every real a>0", result["mathematical_parameter_scope"])
        self.assertIn("r>=0", result["mathematical_parameter_scope"])
        self.assertFalse(result["arbitrary_real_parameter_text_accepted"])
        self.assertFalse(result["floating_point_accepted"])
        self.assertFalse(result["numeric_root_finding_used"])
        self.assertFalse(result["solver_used"])
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample_raw = subject.canonical_bytes(query) + b"\n"
        self.assertEqual(hashlib.sha256(sample_raw).hexdigest(), EXPECTED_SAMPLE)
        mutations = (("order", "sqrt(2)"), ("order", 0.5), ("log_power", -1),
                     ("log_power", 0.5), ("iter_log_power", -1), ("iter_log_power", 0.5))
        for field, value in mutations:
            changed = copy.deepcopy(query)
            changed["components"][0][field] = value
            with self.assertRaises(ValueError):
                subject.analyze_target(changed)
        for field, value in (("cost_exponent", 0), ("cost_exponent", "sqrt(2)"),
                             ("log_exponent", -1), ("log_exponent", 0.5),
                             ("iter_log_exponent", -1), ("iter_log_exponent", 0.5)):
            changed = copy.deepcopy(query)
            changed["candidate_modulus"][field] = value
            with self.assertRaises(ValueError):
                subject.analyze_target(changed)

    def test_03_three_layer_dominance_and_exact_constant_powers(self):
        audit = self.audit["dominance_asymptotic_and_transfer_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "bea6d1ec063e3170963adff7dd8e178315a11a7a8c1112ac2243de3e40ba5d1e")
        self.assertEqual(audit["constant_rows_sha256"],
                         "65639a01c3e964d07279cc978981dbdefcf71072b30b4cb4c286837a384006c8")
        self.assertEqual(audit["counts"], {
            "mixed_family_count": 7, "exact_constant_power_count": 7,
            "endpoint_transfer_count": 28, "dominance_class_count": 4,
            "critical_round106_regression_count": 1})
        cases = [
            ((("a", 1, 1, 1),), 2, "8", ["a"]),
            ((("a", 2, "1/2", 3),), 6, "2187/16", ["a"]),
            ((("a", 1, 1, 2), ("b", 1, 1, 2), ("c", 1, 1, 3)), 2, "32", ["a", "b"]),
            ((("a", "1/2", 3, "5/2"), ("b", 1, 0, 9)), 3, "19683/256", ["a"]),
            ((("a", 1, 0, 2), ("b", 1, 0, 1), ("c", 1, 1, 0)), 2, "4", ["b"]),
        ]
        for specification, power, value, dominant in cases:
            components = normalized(specification)
            certificate = subject.mixed_constant_power_certificate(components)
            self.assertEqual((certificate["power"], certificate["value"]), (power, value))
            self.assertTrue(certificate["least_positive_power"])
            self.assertFalse(certificate["iter_log_denominator_enters_power"])
            self.assertEqual(subject.dominance_signature(components)["dominant_components"], dominant)
        transfer = subject.asymptotic_transfer(normalized((("a", 1, 1, 1),)))
        self.assertIn("limsup(C_n/F(t_n))", transfer["time_to_infinity_limsup_identity"])
        self.assertIn("log log t", transfer["mixed_envelope_asymptotic"]["expanded_expression"])
        self.assertTrue(transfer["constant_formula_requires_time_to_infinity"])
        self.assertFalse(transfer["pointwise_ratio_equality_claimed"])
        self.assertTrue(audit["second_log_changes_scale_but_not_K"])

    def test_04_extended_endpoints_and_arbitrary_sequence_phases(self):
        components = normalized((("a", 1, 1, 1),))
        expected = ((0, "zero", "0"), (1, "finite_positive", "1/(2*sqrt(2))"),
                    (2, "finite_positive", "K^(-1)*rho^(1/(m+1))"),
                    ("infinity", "infinity", "infinity"))
        for rho, phase, limit in expected:
            row = subject.transfer_limit(components, rho)
            self.assertEqual(row["actual_limit_phase"], phase)
            self.assertEqual(row["actual_ratio_limit"], limit)
            self.assertEqual(row["time_hypothesis"], "t_n->infinity")
        audit = self.audit["dominance_asymptotic_and_transfer_audit"]
        self.assertEqual(audit["endpoint_transfer_rows_sha256"],
                         "c87536074451a8c9499bbb5bac76ca4961b7ce1d13473c8ac13a4f2a92f8232d")
        self.assertTrue(audit["limsup_transfer_covers_zero_finite_positive_and_infinity"])
        self.assertTrue(audit["arbitrary_sequence_phase_proof_uses_bounded_and_unbounded_time_subsequences"])
        self.assertEqual(subject.asymptotic_transfer(components)["phase_values"],
                         ["zero", "finite_positive", "infinity"])
        self.assertFalse(subject.asymptotic_transfer(components)["bounded_time_constant_transfer_claimed"])

    def test_05_unique_three_exponent_calibration_and_exhaustion(self):
        audit = self.audit["three_exponent_uniqueness_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "c218e14754242c17363f7025180dbfca71bf770d99bff6b4bf59bac318bc4e57")
        self.assertEqual(audit["counts"], {
            "parameter_certificate_count": 13, "calibrated_count": 3,
            "lower_counterexample_count": 5, "upper_counterexample_count": 5,
            "vanishing_mechanism_count": 3, "wrong_parameter_grid_coverage_check_count": 59})
        components = normalized((("a", 1, 1, 2),))
        cases = [((2, 1, 2), "calibrated"),
                 ((1, 0, 0), "lower_parameters_false_zero_certificate"),
                 ((2, "1/2", 9), "lower_parameters_false_zero_certificate"),
                 ((2, 1, 1), "lower_parameters_false_zero_certificate"),
                 ((3, 0, 0), "upper_parameters_false_nonzero_certificate"),
                 ((2, 2, 0), "upper_parameters_false_nonzero_certificate"),
                 ((2, 1, 3), "upper_parameters_false_nonzero_certificate")]
        for parameters, classification in cases:
            row = subject.calibration_certificate(components, *parameters)
            self.assertEqual(row["classification"], classification)
            self.assertEqual(row["is_universal_zero_limit_certificate"], classification == "calibrated")
            self.assertEqual(row["calibrated_parameters"],
                             {"cost_exponent": "2", "log_exponent": "1", "iter_log_exponent": "2"})
        self.assertTrue(audit["all_real_wrong_parameters_covered_by_two_symbolic_families"])
        self.assertFalse(audit["finite_grid_used_as_real_parameter_proof"])
        self.assertTrue(audit["uniqueness_limited_to_declared_three_exponent_family"])

    def test_06_two_families_and_three_successive_mechanisms(self):
        components = normalized((("a", 1, 1, 2),))
        lower = subject.separation_family(components, "3/2", 4, 4, "lower")
        self.assertEqual(lower["calibrated_modulus_exact"], "Riter,n=1")
        self.assertEqual(lower["actual_ratio_limit"], "K^(-1)")
        self.assertEqual(lower["candidate_modulus_limit"], "0")
        self.assertEqual(lower["candidate_polynomial_exponent"], "-1/4")
        self.assertEqual(lower["candidate_log_exponent"], "13/4")
        self.assertEqual(lower["candidate_iter_log_exponent"], "5/2")
        self.assertFalse(lower["actual_recovery"])
        lower_log = subject.separation_family(components, 2, "1/2", 4, "lower")
        self.assertEqual(lower_log["candidate_vanishing_mechanism"],
                         "negative_log_power_dominates_fixed_iterated_log_power")
        lower_iter = subject.separation_family(components, 2, 1, 1, "lower")
        self.assertEqual(lower_iter["candidate_vanishing_mechanism"], "negative_iterated_log_power")
        upper = subject.separation_family(components, 3, 0, 0, "upper")
        self.assertEqual(upper["candidate_modulus_exact"], "S_n=1")
        self.assertEqual(upper["calibrated_polynomial_exponent"], "-1/3")
        self.assertEqual(upper["calibrated_log_exponent"], "1")
        self.assertEqual(upper["calibrated_iter_log_exponent"], "2")
        self.assertTrue(upper["actual_recovery"])
        upper_log = subject.separation_family(components, 2, 2, 0, "upper")
        self.assertEqual(upper_log["calibrated_vanishing_mechanism"],
                         "negative_log_power_dominates_fixed_iterated_log_power")
        upper_iter = subject.separation_family(components, 2, 1, 3, "upper")
        self.assertEqual(upper_iter["calibrated_vanishing_mechanism"], "negative_iterated_log_power")
        with self.assertRaises(ValueError):
            subject.separation_family(components, 3, 0, 0, "lower")
        with self.assertRaises(ValueError):
            subject.separation_family(components, 1, 0, 0, "upper")

    def test_07_round106_exact_componentwise_embedding(self):
        audit = self.audit["round106_embedding_and_old_modulus_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "2f9fc183904ac51362606066ecc12aaa69279b4d2e166dc58109d3967b071ae8")
        self.assertEqual(audit["counts"], {
            "exact_modulus_equality_count": 54, "exact_constant_power_equality_count": 54,
            "old_double_exponent_failure_count": 3, "exact_transfer_embedding_count": 4})
        components = normalized((("a", 1, 0, 0), ("b", 2, 0, 0)))
        candidate = subject.candidate_modulus(1, 1, 2, 0, 0)
        recovery = subject.recovery_modulus(1, 1, 1, 0, 0)
        baseline = subject.previous.previous.recovery_moduli(1, Fraction(1), Fraction(0), 1)
        self.assertEqual(candidate, recovery)
        self.assertEqual(candidate, baseline["old_modulus"])
        self.assertEqual(candidate, {"kind": "rational", "value": "1/2"})
        certificate = subject.calibration_certificate(components, 2, 0, 0)
        self.assertTrue(certificate["round106_componentwise_embedding_exact"])
        self.assertTrue(audit["round106_componentwise_law_exactly_embedded"])
        self.assertFalse(audit["round106_witness_rewritten"])
        self.assertEqual(file_sha256(ROOT / "见证/运输/branch01-log-tail-recovery-uniqueness.json"),
                         subject.PREVIOUS_WITNESS_SHA256)
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_log_tail_recovery_uniqueness.py"),
                         "5671aab9c601566a7f68802924eccf63d960737b1836e4fa151ff42358bf6a6a")
        self.assertEqual(file_sha256(ROOT / "测试/只读分支01第106轮对数尾恢复唯一性验证.py"),
                         "c1f7ffe4aadc5feea832eee128ad63efb5bf8c9114d197f1bdcf38224605926a")

    def test_08_old_double_exponent_failure_and_law_embedding_distinction(self):
        for r in ("1/2", 1, 2):
            certificate = subject.calibration_certificate(normalized((("a", 1, 1, r),)), 2, 1, 0)
            self.assertFalse(certificate["is_universal_zero_limit_certificate"])
            self.assertTrue(certificate["round106_modulus_fails_when_r_star_positive"])
            self.assertEqual(certificate["classification"], "lower_parameters_false_zero_certificate")
            self.assertEqual(certificate["explicit_separation_family"]["side"], "lower")
            self.assertEqual(certificate["explicit_separation_family"]["calibrated_modulus_exact"],
                             "Riter,n=1")
        mixed = normalized((("a", 1, 1, 0), ("b", 1, 1, 2)))
        certificate = subject.calibration_certificate(mixed, 2, 1, 0)
        self.assertEqual(certificate["classification"], "calibrated")
        self.assertTrue(certificate["round106_law_embedding_exact"])
        self.assertFalse(certificate["round106_componentwise_embedding_exact"])
        self.assertTrue(certificate["round106_modulus_is_universal"])
        audit = self.audit["round106_embedding_and_old_modulus_audit"]
        self.assertTrue(audit["old_double_exponent_modulus_cannot_absorb_positive_second_layer"])
        self.assertTrue(audit["r_star_zero_law_embedding_distinguished_from_componentwise_embedding"])

    def test_09_failure_classification_and_scope_boundaries(self):
        audit = self.audit["failure_classification_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "6358e5eb1b08134afbd75a2f05f9755fa06c25801d1e80d88f8fdee56cf68702")
        self.assertEqual(audit["counts"], {
            "preserved_category_count": 4, "refined_category_count": 5, "forbidden_step_count": 11})
        boundaries = self.audit["boundaries"]
        self.assertTrue(boundaries["three_layer_finite_mixture_dominance_proved"])
        self.assertTrue(boundaries["second_log_scale_without_extra_constant_proved"])
        self.assertTrue(boundaries["time_to_infinity_limsup_constant_transfer_proved"])
        self.assertTrue(boundaries["arbitrary_sequence_three_phase_equivalence_proved"])
        self.assertTrue(boundaries["three_exponent_candidate_unique_calibration_proved"])
        self.assertTrue(boundaries["two_explicit_counterexample_families_cover_every_wrong_parameter_triple"])
        self.assertFalse(boundaries["iter_log_denominator_changes_constant_power"])
        self.assertFalse(boundaries["constant_transfer_claimed_for_bounded_time"])
        self.assertFalse(boundaries["uniqueness_against_every_conceivable_observable_claimed"])
        self.assertFalse(boundaries["arbitrary_nonalgebraic_tails_covered"])
        self.assertFalse(boundaries["independent_component_times_covered"])
        self.assertFalse(boundaries["round108_formal_objects_created"])

    def test_10_external_examples_invalid_inputs_and_permutations(self):
        external = self.audit["external_examples"]
        self.assertEqual(external["rows_sha256"],
                         "f332fb7e1498306199ec38b75d83bbc37869e31fb15ac23ca691c4a56882703c")
        self.assertEqual(external["counts"], {
            "external_example_count": 7, "permutation_check_count": 7,
            "semantic_field_check_count": 35})
        finite = self.audit["finite_query_semantics_audit"]
        self.assertEqual(finite["rows_sha256"],
                         "f71e1c233ac0300ae784d317d3f13bad52d7d1e59630e75338fe4e15ad2bc880")
        self.assertEqual(finite["counts"], {
            "finite_query_count": 6, "permutation_check_count": 6, "semantic_field_check_count": 24})
        self.assertTrue(finite["finite_query_is_a_symbolic_certificate_not_a_sequence"])
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], len(invalid["rows"]))
        self.assertEqual(invalid["invalid_case_count"], 74)
        self.assertEqual(invalid["violation_count"], 0)
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertTrue(invalid["candidate_exponent_domain_strictly_checked"])
        self.assertTrue(invalid["both_iterated_log_fields_strictly_checked"])
        query = subject.sample_query()
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(query)),
                         subject.canonical_bytes(subject.analyze_target(reversed_query)))

    def test_11_formal_theorem_and_frozen_repository_boundaries(self):
        theorem_path = ROOT / "文档/分支01/定理/横超射线值的迭代对数尾完整支配与三指数恢复唯一标定.md"
        self.assertEqual(file_sha256(theorem_path), EXPECTED_THEOREM)
        text = theorem_path.read_text()
        for phrase in ("B01-T254", "B01-T255", "不自动开始第108轮",
                       "NO_GIT_METADATA: local commit not performed", "r_*>0"):
            self.assertIn(phrase, text)
        self.assertNotIn("equivalently", text)
        self.assertEqual(text.count("\\("), text.count("\\)"))
        self.assertEqual(text.count("\\["), text.count("\\]"))
        self.assertEqual(file_sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        self.assertEqual(file_sha256(ROOT / "测试/test_第107轮.py"),
                         "2fa01b4be7f8f1a930cb35a8509815e0c67505c2c16f34e24f2ef1cf2ae648c2")
        self.assertEqual(file_sha256(ROOT / "思维过程/第107轮-2026-12-03.md"),
                         "8d68485f03263d9741a8f19e90c0bced4673672673d17424b8416fc358d8dcc0")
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
