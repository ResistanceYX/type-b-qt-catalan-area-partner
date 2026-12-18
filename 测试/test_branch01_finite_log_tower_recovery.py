"""Focused round-108 acceptance tests; never invoke a witness writer."""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import importlib.util
from pathlib import Path
import re
import unittest

from typeb.transport import branch01_finite_log_tower_recovery as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "cfebdc140fe0d2863bf46fdaede1994e2e2daac38c65e6aaaf419ca27a5ecca9"
EXPECTED_AUDIT_BYTES = 319972
EXPECTED_ORDINARY = "f40b3704895022083ca67e58afa34efac66a63209725a5f669ed38cc9a6ecf84"
EXPECTED_FULL_NEWLINE = "2da0466654f9456d676d5ed1179f7389a9f48407ec0115cec0e83e6f3150f23f"
EXPECTED_STANDARD_OUTPUT = "87b9b4f93b4ab4cf13fb153fe7670395907b163ad867256a53ac0f81f4229a4b"
EXPECTED_SAMPLE = "895eabfde9134d16c94648ee0e8c261ec6f72ec42c9a745507aaa5a362bb175b"
EXPECTED_MAIN = "c361ca622b4ce29d5094330ceef192e7ab9e94da030b6d451ee7f1262a6ee256"
EXPECTED_INDEPENDENT = "66e60b112fcb3905926bc51e550f9fdf98abd01812ecdbb18aa6dceacd6a7c95"
EXPECTED_THEOREM = "2c740ffefdd9527f878001a723182b2c4033ef083cf9934cbc0551baeafa8af4"


def load_independent():
    path = ROOT / "测试/只读分支01第108轮有限对数塔恢复验证.py"
    spec = importlib.util.spec_from_file_location("round108_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def normalized(specification):
    query = subject.make_query(components=specification)
    components, _, _, _, _ = subject.normalize_query(query)
    return components


class Round108FiniteLogTowerRecoveryTests(unittest.TestCase):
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
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_finite_log_tower_recovery.py"),
                         EXPECTED_MAIN)
        independent_path = ROOT / "测试/只读分支01第108轮有限对数塔恢复验证.py"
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
        self.assertEqual(result["claim_ids"], ["B01-T256", "B01-T257"])
        signature = result["dominance_signature"]
        self.assertEqual(signature["minimum_order"], "1")
        self.assertEqual(signature["minimum_log_powers"], ["1", "1", "1"])
        self.assertEqual(signature["dominant_tower_depth"], 3)
        self.assertEqual(signature["dominant_components"], ["tower"])
        certificate = result["calibration_certificate"]
        self.assertEqual(certificate["classification"], "calibrated")
        self.assertTrue(certificate["is_universal_zero_limit_certificate"])
        self.assertFalse(result["finite_query_infers_sequence_limit"])
        self.assertIn("every real a>0", result["mathematical_parameter_scope"])
        self.assertIn("every finite vector", result["mathematical_parameter_scope"])
        self.assertFalse(result["arbitrary_real_parameter_text_accepted"])
        self.assertFalse(result["floating_point_accepted"])
        self.assertFalse(result["numeric_root_finding_used"])
        self.assertFalse(result["solver_used"])
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample_raw = subject.canonical_bytes(query) + b"\n"
        self.assertEqual(hashlib.sha256(sample_raw).hexdigest(), EXPECTED_SAMPLE)
        mutations = (("order", "sqrt(2)"), ("order", 0.5), ("order", Fraction(1, 2)),
                     ("log_powers", [1, -1, 1]), ("log_powers", [1, 0.5, 1]),
                     ("log_powers", [1, 1, "pi"]), ("log_powers", [1, 1, None]))
        for field, value in mutations:
            changed = copy.deepcopy(query)
            changed["components"][0][field] = value
            with self.assertRaises(ValueError):
                subject.analyze_target(changed)
        for field, value in (("cost_exponent", 0), ("cost_exponent", "sqrt(2)"),
                             ("cost_exponent", Fraction(2)), ("log_powers", [1, -1, 1]),
                             ("log_powers", [1, 0.5, 1]), ("log_powers", [1, 1, False])):
            changed = copy.deepcopy(query)
            changed["candidate_modulus"][field] = value
            with self.assertRaises(ValueError):
                subject.analyze_target(changed)

    def test_03_finite_tower_dominance_and_scoped_constant_powers(self):
        audit = self.audit["tower_dominance_asymptotic_and_transfer_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "12b9896bbb0377ffaa9e2b507788c5ca9da33b62462d49091034ee70b085394d")
        self.assertEqual(audit["constant_rows_sha256"],
                         "0e6f406267d50525ced2d989b26f6e03e25555c514267349d4e5baa8b5d923c1")
        self.assertEqual(audit["canonical_power_scope_counterexamples_sha256"],
                         "75e77973f48804640485b20eda419bafba1739182be52438edd281d866e4bd5c")
        self.assertEqual(audit["counts"], {
            "mixed_family_count": 10, "exact_constant_power_count": 10,
            "endpoint_transfer_count": 40, "general_dominance_class_count": 3,
            "round107_compatible_class_count": 5, "observed_difference_level_count": 4,
            "critical_round107_regression_count": 1, "canonical_power_scope_counterexample_count": 2})
        cases = [
            ((("a", 1, (1, 1, 1)),), 2, "8", ["a"]),
            ((("a", 1, (1, 0, 2, 3)),), 2, "8", ["a"]),
            ((("a", 2, (1, "1/2", 3)),), 3, "81/4", ["a"]),
            ((("a", 1, (1, 1, 2)), ("b", 1, (1, 1, 2, 0, 0)),
              ("c", 1, (1, 1, 3))), 2, "32", ["a", "b"]),
            ((("a", "1/2", (3, "5/2", "7/3")), ("b", 1, (0, 9))),
             3, "19683/256", ["a"]),
            ((("a", 1, (2, 0, 9)), ("b", 1, (1, 99, 99)), ("c", 1, (1, 2))),
             2, "8", ["c"]),
        ]
        for specification, power, value, dominant in cases:
            components = normalized(specification)
            certificate = subject.mixed_constant_power_certificate(components)
            self.assertEqual((certificate["power"], certificate["value"]), (power, value))
            self.assertTrue(certificate["least_positive_power_with_separately_integral_exponents"])
            self.assertFalse(certificate["least_positive_rational_K_power_claimed"])
            self.assertFalse(certificate["deeper_log_denominators_enter_power"])
            self.assertEqual(subject.dominance_signature(components)["dominant_components"], dominant)
        scoped_one = subject.mixed_constant_power_certificate(normalized((("a", 1, ()),)))
        scoped_eight = subject.mixed_constant_power_certificate(normalized((("a", 8, ()),)))
        self.assertEqual((scoped_one["power"], scoped_one["value"]), (2, "4"))
        self.assertEqual((scoped_eight["power"], scoped_eight["value"]), (9, "387420489/16777216"))
        self.assertEqual(Fraction(9, 8) ** 3 * 2, Fraction(729, 256))
        self.assertTrue(audit["canonical_power_is_scoped_to_separately_integral_exponents"])
        self.assertFalse(audit["absolute_least_rational_K_power_claimed"])
        self.assertTrue(audit["deeper_levels_change_scale_but_not_K"])

    def test_04_extended_endpoints_and_arbitrary_sequence_phases(self):
        components = normalized((("a", 1, (1, 1, 1, 5)),))
        expected = ((0, "zero", "0"), (1, "finite_positive", "1/(2*sqrt(2))"),
                    (2, "finite_positive", "K^(-1)*rho^(1/(m+1))"),
                    ("infinity", "infinity", "infinity"))
        for rho, phase, limit in expected:
            row = subject.transfer_limit(components, rho)
            self.assertEqual(row["actual_limit_phase"], phase)
            self.assertEqual(row["actual_ratio_limit"], limit)
            self.assertEqual(row["time_hypothesis"], "t_n->infinity")
        audit = self.audit["tower_dominance_asymptotic_and_transfer_audit"]
        self.assertEqual(audit["endpoint_transfer_rows_sha256"],
                         "5cfa57a88c706ad30f2b2aff7323602a83067f54b8f1efa20c9e6fc0bb09e32e")
        self.assertTrue(audit["limsup_transfer_covers_zero_finite_positive_and_infinity"])
        self.assertTrue(audit["arbitrary_sequence_phase_proof_uses_bounded_and_unbounded_time_subsequences"])
        transfer = subject.asymptotic_transfer(components)
        self.assertEqual(transfer["phase_values"], ["zero", "finite_positive", "infinity"])
        self.assertIn("log^[j](t)", transfer["mixed_envelope_asymptotic"]["expanded_expression"])
        self.assertTrue(transfer["constant_formula_requires_time_to_infinity"])
        self.assertFalse(transfer["pointwise_ratio_equality_claimed"])
        self.assertFalse(transfer["bounded_time_constant_transfer_claimed"])

    def test_05_unique_finite_tower_calibration_and_exhaustion(self):
        audit = self.audit["finite_tower_uniqueness_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "33c4dfb5b6d9fef79ab52ef0ba5968187d0e144dfe87ea729db3f9af2be10df7")
        self.assertEqual(audit["counts"], {
            "parameter_certificate_count": 18, "calibrated_count": 5,
            "lower_counterexample_count": 7, "upper_counterexample_count": 6,
            "vanishing_mechanism_count": 6, "wrong_parameter_grid_coverage_check_count": 63})
        components = normalized((("a", 1, (1, 1, 2, 1)), ("b", 2, (0, 9))))
        cases = [((2, (1, 1, 2, 1)), "calibrated"),
                 ((2, (1, 1, 2, 1, 0, 0)), "calibrated"),
                 (("3/2", (9, 9, 9, 9, 9)), "lower_parameters_false_zero_certificate"),
                 ((2, (0, 99, 99)), "lower_parameters_false_zero_certificate"),
                 ((2, (1, 0, 99)), "lower_parameters_false_zero_certificate"),
                 ((2, (1, 1, 1, 99)), "lower_parameters_false_zero_certificate"),
                 ((2, (1, 1, 2, 0)), "lower_parameters_false_zero_certificate"),
                 ((3, ()), "upper_parameters_false_nonzero_certificate"),
                 ((2, (2,)), "upper_parameters_false_nonzero_certificate"),
                 ((2, (1, 2)), "upper_parameters_false_nonzero_certificate"),
                 ((2, (1, 1, 3)), "upper_parameters_false_nonzero_certificate"),
                 ((2, (1, 1, 2, 2)), "upper_parameters_false_nonzero_certificate"),
                 ((2, (1, 1, 2, 1, 1)), "upper_parameters_false_nonzero_certificate")]
        for parameters, classification in cases:
            row = subject.calibration_certificate(components, *parameters)
            self.assertEqual(row["classification"], classification)
            self.assertEqual(row["is_universal_zero_limit_certificate"], classification == "calibrated")
            self.assertEqual(row["calibrated_parameters"],
                             {"cost_exponent": "2", "log_powers": ["1", "1", "2", "1"]})
        self.assertTrue(audit["all_real_wrong_parameters_covered_by_two_symbolic_families"])
        self.assertTrue(audit["trailing_zero_candidates_are_same_certificate_not_distinct_parameters"])
        self.assertFalse(audit["finite_grid_used_as_real_parameter_proof"])
        self.assertTrue(audit["uniqueness_limited_to_declared_finite_tower_family"])

    def test_06_two_families_and_arbitrary_difference_levels(self):
        components = normalized((("a", 1, (1, 1, 2, 1)),))
        lower = subject.separation_family(components, "3/2", (9, 9, 9, 9, 9), "lower")
        self.assertEqual(lower["calibrated_modulus_exact"], "Rtower,n=1")
        self.assertEqual(lower["actual_ratio_limit"], "K^(-1)")
        self.assertEqual(lower["candidate_modulus_limit"], "0")
        self.assertEqual(lower["candidate_polynomial_exponent"], "-1/4")
        self.assertEqual(lower["candidate_tower_exponents"], ["33/4", "33/4", "15/2", "33/4", "9"])
        self.assertFalse(lower["actual_recovery"])
        lower_level3 = subject.separation_family(components, 2, (1, 1, 1, 99), "lower")
        self.assertEqual(lower_level3["first_negative_log_level"], 3)
        self.assertEqual(lower_level3["candidate_vanishing_mechanism"],
                         "negative_level_3_log_power_dominates_every_deeper_fixed_finite_log_tower")
        lower_level4 = subject.separation_family(components, 2, (1, 1, 2, 0), "lower")
        self.assertEqual(lower_level4["first_negative_log_level"], 4)
        self.assertEqual(lower_level4["candidate_tower_exponents"], ["0", "0", "0", "-1"])
        upper = subject.separation_family(components, 3, (), "upper")
        self.assertEqual(upper["candidate_modulus_exact"], "S_n=1")
        self.assertEqual(upper["calibrated_polynomial_exponent"], "-1/3")
        self.assertEqual(upper["calibrated_tower_exponents"], ["1", "1", "2", "1"])
        self.assertTrue(upper["actual_recovery"])
        upper_level3 = subject.separation_family(components, 2, (1, 1, 3), "upper")
        self.assertEqual(upper_level3["first_negative_log_level"], 3)
        self.assertEqual(upper_level3["calibrated_tower_exponents"], ["0", "0", "-1", "1"])
        upper_extra = subject.separation_family(components, 2, (1, 1, 2, 1, 1), "upper")
        self.assertEqual(upper_extra["first_negative_log_level"], 5)
        self.assertEqual(upper_extra["calibrated_vanishing_mechanism"],
                         "negative_level_5_log_power_dominates_every_deeper_fixed_finite_log_tower")
        with self.assertRaises(ValueError):
            subject.separation_family(components, 3, (), "lower")
        with self.assertRaises(ValueError):
            subject.separation_family(components, 1, (), "upper")

    def test_07_round107_exact_componentwise_embedding(self):
        audit = self.audit["round107_embedding_and_truncation_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "d155edf649d984e5b30f8254e55210d7ba0b831f061df0e3cd82c995896870e0")
        self.assertEqual(audit["exact_modulus_rows_sha256"],
                         "79274f6ce7864bd8033871fd8cd94137ca51e741895e009346e5df27715eb8b1")
        self.assertEqual(audit["counts"], {
            "exact_modulus_equality_count": 108, "exact_constant_power_equality_count": 108,
            "old_round107_failure_count": 4, "fixed_depth_noncoverage_count": 5,
            "exact_transfer_embedding_count": 4, "law_only_embedding_count": 1})
        components = normalized((("a", 1, (1, 1)),))
        candidate = subject.candidate_modulus(1, 1, 2, (1, 1))
        recovery = subject.recovery_modulus(1, 1, 1, (1, 1))
        old_query = subject.previous.make_query(components=(("a", 1, 1, 1),), time=1, cost=1,
                                                 cost_exponent=2, log_exponent=1, iter_log_exponent=1)
        old = subject.previous.analyze_target(old_query)
        self.assertEqual(candidate, old["candidate_modulus_value"])
        self.assertEqual(recovery, old["calibrated_modulus_value"])
        self.assertEqual(subject.mixed_constant_power_certificate(components)["value"],
                         old["asymptotic_transfer"]["constant_power_certificate"]["value"])
        certificate = subject.calibration_certificate(components, 2, (1, 1))
        self.assertTrue(certificate["round107_componentwise_embedding_exact"])
        self.assertTrue(certificate["round107_law_embedding_exact"])
        self.assertTrue(audit["round107_componentwise_law_exactly_embedded"])
        self.assertFalse(audit["round107_witness_rewritten"])
        self.assertEqual(file_sha256(ROOT / "见证/运输/branch01-iterated-log-tail-recovery.json"),
                         subject.PREVIOUS_WITNESS_SHA256)
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_iterated_log_tail_recovery.py"),
                         "addad1359d3e5b176e10022112a967b649811cf3aec3995ea37de1e16508748f")
        self.assertEqual(file_sha256(ROOT / "测试/只读分支01第107轮迭代对数尾恢复验证.py"),
                         "92c1eaf392021803ba584907dd045aa83b22c513ee98c2c378b7d19be9119d2b")

    def test_08_old_modulus_failure_fixed_depth_and_law_distinction(self):
        for depth in (3, 4, 5, 6):
            powers = tuple([1, 1] + list(range(2, depth)))
            certificate = subject.calibration_certificate(normalized((("a", 1, powers),)), 2, (1, 1))
            self.assertEqual(certificate["classification"], "lower_parameters_false_zero_certificate")
            self.assertTrue(certificate["round107_best_candidate_fails_when_deeper_tail_positive"])
            self.assertTrue(certificate["truncated_prefix_candidate_fails"])
            self.assertEqual(certificate["explicit_separation_family"]["calibrated_modulus_exact"],
                             "Rtower,n=1")
        for p in range(5):
            powers = tuple([0] * p + [1])
            certificate = subject.calibration_certificate(normalized((("a", 1, powers),)), 2, powers[:p])
            self.assertEqual(certificate["classification"], "lower_parameters_false_zero_certificate")
            self.assertEqual(certificate["first_different_log_level"], p + 1)
            self.assertTrue(certificate["truncated_prefix_candidate_fails"])
        law_only = normalized((("a", 1, (1, 1)), ("b", 1, (1, 2, 5))))
        certificate = subject.calibration_certificate(law_only, 2, (1, 1))
        self.assertEqual(certificate["classification"], "calibrated")
        self.assertTrue(certificate["round107_law_embedding_exact"])
        self.assertFalse(certificate["round107_componentwise_embedding_exact"])
        extra = subject.calibration_certificate(normalized((("a", 1, (1, 2)),)), 2, (1, 2, 1))
        self.assertEqual(extra["classification"], "upper_parameters_false_nonzero_certificate")
        audit = self.audit["round107_embedding_and_truncation_audit"]
        self.assertEqual(audit["old_modulus_failure_rows_sha256"],
                         "b928687042fdf976ca61ed1a47f11db35e85467b1586d153b7b69cfc9cd7377a")
        self.assertEqual(audit["fixed_depth_rows_sha256"],
                         "5436002a1ce6ff5686b9aa749275bc0cabeeae88a5fd3f2595b83c9164fee770")
        self.assertTrue(audit["no_fixed_candidate_depth_covers_all_finite_towers"])
        self.assertTrue(audit["dominant_law_embedding_distinguished_from_componentwise_embedding"])

    def test_09_failure_classification_and_scope_boundaries(self):
        audit = self.audit["failure_classification_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "59e0bdc55a2c09c1b2a0fb35c758e499f5284e6b1936fc92cb7fd66d03d6f4cf")
        self.assertEqual(audit["counts"], {
            "preserved_category_count": 5, "refined_category_count": 6, "forbidden_step_count": 13})
        boundaries = self.audit["boundaries"]
        self.assertTrue(boundaries["arbitrary_finite_depth_components_covered"])
        self.assertTrue(boundaries["finite_mixture_lexicographic_tower_dominance_proved"])
        self.assertTrue(boundaries["trailing_zero_canonicalization_proved"])
        self.assertTrue(boundaries["deeper_log_scales_without_extra_constant_proved"])
        self.assertTrue(boundaries["time_to_infinity_limsup_constant_transfer_proved"])
        self.assertTrue(boundaries["arbitrary_sequence_three_phase_equivalence_proved"])
        self.assertTrue(boundaries["finite_tower_candidate_unique_calibration_proved"])
        self.assertTrue(boundaries["fixed_candidate_depth_cannot_cover_every_finite_tower"])
        self.assertFalse(boundaries["deeper_log_denominator_changes_constant_power"])
        self.assertFalse(boundaries["absolute_least_rational_K_power_claimed"])
        self.assertFalse(boundaries["constant_transfer_claimed_for_bounded_time"])
        self.assertFalse(boundaries["pointwise_actual_ratio_and_modulus_equality_claimed"])
        self.assertFalse(boundaries["uniqueness_against_every_conceivable_observable_claimed"])
        self.assertFalse(boundaries["arbitrary_nonalgebraic_tails_covered"])
        self.assertFalse(boundaries["infinite_depth_components_covered"])
        self.assertFalse(boundaries["independent_component_times_covered"])
        self.assertFalse(boundaries["round066_formal_objects_created"])
        self.assertFalse(boundaries["round109_formal_objects_created"])

    def test_10_external_examples_invalid_inputs_and_permutations(self):
        external = self.audit["external_examples"]
        self.assertEqual(external["rows_sha256"],
                         "6b908fc166257184f2f830099b925ca04f33354f0751ed3b6d5f6fac89c92c56")
        self.assertEqual(external["counts"], {
            "external_example_count": 9, "permutation_check_count": 9,
            "semantic_field_check_count": 45})
        finite = self.audit["finite_query_semantics_audit"]
        self.assertEqual(finite["rows_sha256"],
                         "c8f2030480a13804086c0830605058ad93b558294be08650c6fcf4fa72516995")
        self.assertEqual(finite["counts"], {
            "finite_query_count": 8, "permutation_check_count": 8, "semantic_field_check_count": 48})
        self.assertTrue(finite["finite_query_is_a_symbolic_certificate_not_a_sequence"])
        self.assertTrue(finite["trailing_zero_normalization_is_semantic_not_a_new_certificate"])
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], len(invalid["rows"]))
        self.assertEqual(invalid["invalid_case_count"], 79)
        self.assertEqual(invalid["rows_sha256"],
                         "ab5b2bc2057f90f8ca0fb9eb634c88f5c5b11b5eda380d7a3c1292e45f7be51e")
        self.assertEqual(invalid["violation_count"], 0)
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertTrue(invalid["candidate_exponent_domain_strictly_checked"])
        self.assertTrue(invalid["arbitrary_depth_vector_entries_strictly_checked"])
        self.assertTrue(invalid["external_fraction_objects_rejected"])
        query = subject.sample_query()
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(query)),
                         subject.canonical_bytes(subject.analyze_target(reversed_query)))

    def test_11_formal_theorem_and_frozen_repository_boundaries(self):
        theorem_path = ROOT / "文档/分支01/定理/横超射线值的有限对数塔完整支配与恢复唯一标定.md"
        self.assertEqual(file_sha256(theorem_path), EXPECTED_THEOREM)
        text = theorem_path.read_text()
        for phrase in ("B01-T256", "B01-T257", "不自动开始第109轮",
                       "NO_GIT_METADATA: local commit not performed", "K^3=729/256",
                       "不声称它是使", "规范表示的唯一性"):
            self.assertIn(phrase, text)
        self.assertEqual(text.count("\\("), text.count("\\)"))
        self.assertEqual(text.count("\\["), text.count("\\]"))
        self.assertEqual(file_sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        self.assertEqual(file_sha256(ROOT / "测试/test_第108轮.py"),
                         "1838ffd638d23c5014bb4c54a08897b8806653b912da9abe317b708d125e518c")
        self.assertEqual(file_sha256(ROOT / "思维过程/第108轮-2026-12-03.md"),
                         "111e2dd66dd89cff18b2fea4dd193b091c119aadb50381b4f1f8af809de19f8d")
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
            self.assertIn("id: B01-T256", registry)
            self.assertIn("id: B01-T257", registry)
            self.assertIn("id: B01-T280", registry)
            self.assertIn("id: B01-T281", registry)
            self.assertNotIn("id: B01-T282", registry)
        else:
            self.assertEqual(int(through.group(1)), 119)
            self.assertNotIn("id: B01-T256", registry)
            self.assertNotIn("id: B01-T257", registry)


if __name__ == "__main__":
    unittest.main(verbosity=2)
