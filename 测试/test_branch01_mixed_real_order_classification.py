"""Focused round-104 acceptance tests; never invoke a witness writer."""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import importlib.util
from pathlib import Path
import re
import unittest

from typeb.transport import branch01_mixed_real_order_classification as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "a1d89be6a60e36afd0fa06c0e1c28afa3cd584863782af1e378c019c3453d871"
EXPECTED_AUDIT_BYTES = 99847
EXPECTED_ORDINARY = "136f48ac33d304604d8d3507c395c373366692e97ad66a750a1305e860002c66"
EXPECTED_FULL_NEWLINE = "c97764e064fb22f769959795d64b2f9424f31751f41d99b2ea7a82a7d3a0165c"
EXPECTED_STANDARD_OUTPUT = "e2b6c7ba245aade865513525ad2ca3e47cc3532492088620c71c65333d8de870"
EXPECTED_SAMPLE = "eb4e41fe23749fba2a9216a4825efd8b2c914a9c3ba25334c8dc706e63cd8edb"
EXPECTED_MAIN = "030e30d2a33bf596e848e37bd82ac6d05896ca983b8c4001e538c7d9d9f6eb83"
EXPECTED_INDEPENDENT = "faf4c35ae2e975da3248d98a96da365eedc6706eca0bb91372ade2271f7ee76d"
EXPECTED_THEOREM = "d090ade4500bb307a860e4ad9d9ef1ce0a01fd4ae1cab506ea2d471e5493ba97"
ROUND103_TEST = "45258da4de6337eb1baa8a7a1e893aa7ac77a512fbc31d2fc7789495a2bce248"


def load_independent():
    path = ROOT / "测试/只读分支01第104轮跨阶混合验证.py"
    spec = importlib.util.spec_from_file_location("round104_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class Round104MixedRealOrderClassificationTests(unittest.TestCase):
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
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_mixed_real_order_classification.py"),
                         EXPECTED_MAIN)
        independent_path = ROOT / "测试/只读分支01第104轮跨阶混合验证.py"
        self.assertEqual(file_sha256(independent_path), EXPECTED_INDEPENDENT)
        source = independent_path.read_text()
        for forbidden in ("from typeb", "import typeb", "def write_witness", "--write-witness"):
            self.assertNotIn(forbidden, source)
        self.assertNotIn('.open("xb")', source)
        self.assertNotIn(".open('xb')", source)

    def test_02_strict_schema_sample_and_exact_scope(self):
        query = subject.sample_query()
        result = subject.analyze_target(query)
        self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
        self.assertEqual(result["claim_ids"], ["B01-T248", "B01-T249"])
        self.assertEqual(result["minimum_order"], "1/2")
        self.assertEqual(result["maximum_order"], "2")
        self.assertEqual(result["recovery_modulus"], {"kind": "rational", "value": "1/2"})
        self.assertTrue(result["coarse_observation"]["feasible"])
        self.assertEqual(result["fine_internal_observation"]["status"], "exact_cutoff_certified")
        self.assertEqual(result["mathematical_order_scope"], "every positive real order")
        self.assertIn("integer and half-integer", result["machine_exact_order_scope"])
        self.assertFalse(result["arbitrary_real_order_text_accepted"])
        self.assertFalse(result["floating_point_accepted"])
        self.assertFalse(result["numeric_root_finding_used"])
        self.assertFalse(result["solver_used"])
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample_raw = subject.canonical_bytes(query) + b"\n"
        self.assertEqual(hashlib.sha256(sample_raw).hexdigest(), EXPECTED_SAMPLE)
        for field, value in (("order", "sqrt(2)"), ("order", 0.5), ("cost", 0.5)):
            changed = copy.deepcopy(query)
            changed["components"][0][field] = value
            with self.assertRaises(ValueError):
                subject.analyze_target(changed)
        general = subject.make_query(components=(("a", "1/3", "1"), ("b", 2, "0")))
        general_result = subject.analyze_target(general)
        self.assertEqual(general_result["fine_internal_observation"]["status"],
                         "coarse_only_symbolic_envelope")
        self.assertFalse(general_result["fine_internal_observation"]["floating_point_fallback_used"])

    def test_03_integer_half_integer_folds_and_corrigendum(self):
        self.assertEqual(subject.integer_fold_value(2, 1), Fraction(31, 5))
        self.assertEqual(subject.integer_fold_value(3, 0), Fraction(1, 7))
        self.assertEqual(subject.fold_comparison(Fraction(1, 3), 2, 0), 0)
        n, b, c, u, v = subject.half_fold_coefficients(Fraction(1, 2), 0)
        self.assertEqual((n, b, c, u, v), (0, 1, 2, Fraction(2), Fraction(1)))
        self.assertLess(subject.fold_comparison(Fraction(6, 5), Fraction(1, 2), 0), 0)
        self.assertLess(subject.fold_comparison(2, Fraction(1, 2), 0), 0)
        self.assertGreater(subject.fold_comparison(3, Fraction(1, 2), 0), 0)
        self.assertEqual(subject.half_fold_coefficients(Fraction(1, 2), 3)[1:],
                         (4, 5, Fraction(5), Fraction(4)))
        self.assertLess(subject.fold_comparison(17, Fraction(1, 2), 3), 0)
        self.assertGreater(subject.fold_comparison(18, Fraction(1, 2), 3), 0)
        self.assertEqual(subject.exact_order_class(Fraction(5, 2)), "positive_half_integer")
        self.assertEqual(subject.exact_order_class(Fraction(1, 3)),
                         "general_positive_rational_coarse_only")
        with self.assertRaises(ValueError):
            subject.fold_comparison(1, Fraction(1, 3), 0)
        corrigendum = self.audit["cross_order_envelope_separation_audit"]["round103_fold_label_corrigendum"]
        self.assertEqual(corrigendum["correct_value_expression"], "T_(1/2,0)=1+sqrt(2)")
        self.assertTrue(corrigendum["old_probe_conclusion_remains_true"])
        self.assertFalse(corrigendum["historical_objects_rewritten"])

    def test_04_global_sandwich_and_exact_envelope_separation(self):
        audit = self.audit["cross_order_envelope_separation_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "bf95d1d6dda25e3548b25e4abb4b4fc7bf89953f45b2ca4ae3ea953d80f20373")
        self.assertEqual(audit["counts"], {
            "envelope_pair_count": 2, "same_coarse_observation_pair_count": 1,
            "distinct_exact_envelope_count": 2, "distinct_actual_value_ratio_count": 2,
            "cutoff_vector_row_count": 2, "inverse_separation_count": 1,
            "historical_corrigendum_count": 1})
        self.assertEqual([row["F"]["value"] for row in audit["rows"]], ["7/2", "13/4"])
        self.assertEqual([row["C_over_F"]["value"] for row in audit["rows"]], ["2/7", "4/13"])
        self.assertTrue(all(row["R"] == {"kind": "rational", "value": "1/2"} for row in audit["rows"]))
        self.assertTrue(all(row["sandwich"] == {"kind": "rational", "lower": "3", "upper": "4"}
                            for row in audit["rows"]))
        self.assertEqual(audit["global_sandwich"], "s*G_m(t)+p-s <= F_a(t) <= p*G_m(t)")
        self.assertFalse(audit["finite_examples_replace_general_proof"])

    def test_05_seventeen_phases_projections_fibers_and_coarse_invariance(self):
        audit = self.audit["coarse_external_invariance_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "2362f68d417528797ee94e37d9f0fe8eb3fb56858c7f5ce192ea68a0a666d5c1")
        self.assertEqual(audit["counts"], {
            "same_minimum_vector_count": 3, "candidate_query_count": 192,
            "phase_combination_count": 81, "feasible_candidate_count": 96,
            "explicit_realization_check_count": 96, "fiber_gluing_check_count": 576,
            "projection_check_count": 1152, "feasible_phase_row_count": 51,
            "infeasible_phase_row_count": 30})
        self.assertTrue(audit["seventeen_phases_per_vector"])
        self.assertTrue(audit["joint_law_pair_projections_single_projections_and_fibers_depend_only_on_m"])
        self.assertTrue(audit["coarse_equivalence_is_not_complete_observational_equivalence"])
        self.assertFalse(audit["finite_grid_replaces_general_real_order_proof"])
        candidate = {"A": "2", "V": "1", "T": "2"}
        coarse = subject.coarse_observation(candidate, Fraction(1, 2))
        self.assertTrue(all(row["member"] for row in coarse["pair_projections"].values()))
        self.assertTrue(all(coarse["single_coordinate_projections"].values()))
        self.assertIsNotNone(coarse["explicit_realization"])
        self.assertFalse(coarse["full_internal_order_vector_recoverable"])

    def test_06_common_time_cutoff_vectors_and_inverse_separation(self):
        audit = self.audit["cross_order_envelope_separation_audit"]
        self.assertEqual([row["cutoff_vector"] for row in audit["cutoff_rows"]], [[2, 2], [2, 1]])
        self.assertEqual(audit["cutoff_rows"][1]["common_optimal_cutoffs"], [])
        inverse = audit["inverse_separation"]
        self.assertEqual(inverse["first_vector_inverse_time"], "1")
        self.assertEqual(inverse["second_vector_inverse_time_strictly_greater_than"], "1")
        self.assertFalse(inverse["numeric_inverse_evaluated"])
        second = subject.analyze_target(subject.make_query(
            components=(("a", "1/2", "1"), ("b", 3, "0")), time=8))
        fine = second["fine_internal_observation"]
        self.assertEqual(fine["cutoff_vector"], [2, 1])
        self.assertFalse(fine["common_time_forces_common_cutoff"])

    def test_07_adaptive_dual_rate_spectrum_and_exact_cubes(self):
        audit = self.audit["adaptive_rate_spectrum_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "6734bc48b91d7c8272954de588754b8f2ed8ff371922678d78841df161464f99")
        self.assertEqual(audit["counts"], {
            "mixed_rate_family_count": 2, "exact_constant_cube_certificate_count": 2,
            "homogeneous_regression_count": 1, "distinct_time_exponent_count": 2,
            "distinct_value_exponent_count": 2})
        self.assertEqual([row["spectrum"]["time_relative_exponent"] for row in audit["rows"]], ["-3", "-4"])
        self.assertEqual([row["spectrum"]["value_relative_exponent"] for row in audit["rows"]], ["-2", "-8/3"])
        self.assertEqual([row["simplified_constant_cube"] for row in audit["rows"]], ["16/27", "4/3"])
        self.assertEqual(audit["homogeneous_half_order_regression"]["value_relative_exponent"], "-1")
        self.assertFalse(audit["nonextreme_orders_affect_leading_rate_constants"])
        self.assertTrue(audit["nonextreme_orders_affect_exact_envelope_and_cutoff_vector"])
        self.assertFalse(audit["finite_rate_rows_replace_general_limit_proof"])

    def test_08_finite_certified_census_and_integer_baseline(self):
        census = self.audit["finite_certified_envelope_census"]
        self.assertEqual(census["rows_sha256"],
                         "511b0b17495ea7e2902b9267be1814ce3909750e68dd9774df42550a3fd3cd81")
        self.assertEqual(census["sandwich_rows_sha256"],
                         "38b93c6d018cf5119526420ef3503c38656b389a9617e09f29afc2bab31e9732")
        self.assertEqual(census["counts"], {
            "certificate_count": 36, "integer_baseline_envelope_check_count": 18,
            "integer_baseline_fold_check_count": 90, "half_integer_certificate_count": 18,
            "rational_envelope_count": 26, "symbolic_algebraic_envelope_count": 10,
            "double_optimal_cutoff_count": 3, "exact_sandwich_check_count": 14})
        self.assertTrue(census["exact_exponential_bracketing_and_integer_bisection"])
        self.assertFalse(census["generic_general_rational_order_cutoff_claimed"])
        self.assertFalse(census["floating_point_or_numeric_root_used"])
        compatibility = self.audit["integer_baseline_compatibility_audit"]
        self.assertEqual(compatibility["rows_sha256"],
                         "664ab3c330cd77b83313603d9051d07912792497ef55850acd5cd2c4df4c5fb5")
        self.assertEqual(compatibility["joint_rows_sha256"],
                         "0190845c1c2846d465a422cb774a9a46512b2aa648227539a6402dba245be927")
        self.assertEqual(compatibility["counts"], {
            "integer_envelope_row_count": 24, "integer_fold_check_count": 120,
            "integer_joint_law_check_count": 250, "integer_AV_projection_check_count": 250})
        self.assertTrue(compatibility["old_integer_envelope_semantics_preserved"])
        self.assertTrue(compatibility["old_integer_joint_law_preserved"])
        self.assertFalse(compatibility["old_round103_witness_rewritten"])
        self.assertEqual(file_sha256(ROOT / "见证/运输/branch01-real-order-recovery.json"),
                         subject.PREVIOUS_WITNESS_SHA256)
        self.assertEqual(file_sha256(ROOT / "测试/test_branch01_real_order_recovery.py"), ROUND103_TEST)

    def test_09_failure_classification_is_layered_not_absolute(self):
        audit = self.audit["failure_classification_audit"]
        self.assertEqual(audit["counts"], {
            "unchanged_category_count": 5, "refined_category_count": 4, "forbidden_step_count": 6})
        self.assertEqual(self.audit["migration_tiers"]["unchanged_after_cross_order_analysis"],
                         audit["unchanged_using_only_m"])
        self.assertTrue(audit["round103_D_counterexample_remains_valid"])
        self.assertTrue(audit["round103_fold_symbolic_label_corrected_without_history_rewrite"])
        self.assertFalse(audit["complete_observational_equivalence_theory_claimed"])
        refined = {row["object"]: row["certificate"] for row in audit["requires_refined_certificate"]}
        self.assertIn("intermediate orders need not enter leading constants",
                      refined["adaptive dual rate spectrum"])

    def test_10_external_examples_invalid_inputs_and_permutations(self):
        external = self.audit["external_examples"]
        self.assertEqual(external["rows_sha256"],
                         "208b8d4592626d4a91f3cb76da4b40c7cb4a73b3485ed2646b6bc1a0b5d685d0")
        self.assertEqual(external["counts"], {
            "external_example_count": 5, "permutation_check_count": 5,
            "semantic_field_check_count": 13})
        self.assertFalse(external["unsupported_general_rational_order_uses_float_fallback"])
        self.assertTrue(external["zero_cost_rate_spectrum_not_overclaimed"])
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], len(invalid["rows"]))
        self.assertEqual(invalid["invalid_case_count"], 38)
        self.assertEqual(invalid["violation_count"], 0)
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        query = subject.sample_query()
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(query)),
                         subject.canonical_bytes(subject.analyze_target(reversed_query)))

    def test_11_formal_theorem_and_frozen_repository_boundaries(self):
        theorem_path = ROOT / "文档/分支01/定理/横超射线值的跨阶混合粗粒不变量与双速率谱.md"
        self.assertEqual(file_sha256(theorem_path), EXPECTED_THEOREM)
        text = theorem_path.read_text()
        for phrase in ("B01-T248", "B01-T249", "1+\\sqrt2", "正半整数阶",
                       "不自动开始第105轮", "NO_GIT_METADATA: local commit not performed"):
            self.assertIn(phrase, text)
        self.assertNotIn("\\frac13?", text)
        self.assertNotIn("三个最优截止集", text)
        self.assertEqual(text.count("\\("), text.count("\\)"))
        self.assertEqual(text.count("\\["), text.count("\\]"))
        self.assertEqual(file_sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        self.assertEqual(file_sha256(ROOT / "测试/test_第104轮.py"),
                         "3279b68c63fb440fafb467bac480fe3e0abdbb4335931f358ef5a013ccd18407")
        self.assertEqual(file_sha256(ROOT / "思维过程/第104轮-2026-12-03.md"),
                         "36c64d83eaeeb2426eca3985b6657c36c8b32937991516a3b416a84ed3a14c1a")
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
            self.assertIn("id: B01-T248", registry)
            self.assertIn("id: B01-T249", registry)
            self.assertIn("id: B01-T250", registry)
            self.assertIn("id: B01-T251", registry)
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
