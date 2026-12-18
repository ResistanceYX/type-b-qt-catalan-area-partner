"""Focused round-105 acceptance tests; never invoke a witness writer."""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import importlib.util
from pathlib import Path
import re
import unittest

from typeb.transport import branch01_log_algebraic_tail_foundation as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "c5508ef278d175a369b3e0a065083803d2f57760515d39b770d96e595124e4f3"
EXPECTED_AUDIT_BYTES = 51110
EXPECTED_ORDINARY = "824db88ebd5ac9999c57db72b67f2dff8346c39c06bcf377c8d0768e4851224a"
EXPECTED_FULL_NEWLINE = "90e47a146decdbde838b2dcf6de98c90b96a1c366ab546e3c50a9e78349e9e70"
EXPECTED_STANDARD_OUTPUT = "7020cc86d8d07551d18511c82321c9b4e83a93f2f5208b7b111dd1eee6e2cc0a"
EXPECTED_SAMPLE = "26e4c2fb60a7e712052174bd47eb238a3456478dbdc7ed7ebfe1857c65a4334c"
EXPECTED_MAIN = "4ec68e0c40b0f84af1c85318d2d7004c4f31dd042ff69f69f2899bb8be2ef9fa"
EXPECTED_INDEPENDENT = "a07f6e96b14ae995a241d5e9f3c0788f80f320f492fd67ec4f88589a3aa0cd9f"
EXPECTED_THEOREM = "982ab748aa7be73c4ba96c808cae38c47fa340211e8a424881dc27fa4f7e1652"
ROUND104_TEST = "8483bcd62dcc7377b14d4d170e75b728a548815ce2708c7f0aebe48c7ac70297"


def load_independent():
    path = ROOT / "测试/只读分支01第105轮对数代数尾验证.py"
    spec = importlib.util.spec_from_file_location("round105_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class Round105LogAlgebraicTailFoundationTests(unittest.TestCase):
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
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_log_algebraic_tail_foundation.py"),
                         EXPECTED_MAIN)
        independent_path = ROOT / "测试/只读分支01第105轮对数代数尾验证.py"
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
        self.assertEqual(result["claim_ids"], ["B01-T250", "B01-T251"])
        self.assertEqual(result["dominance_signature"]["minimum_order"], "1")
        self.assertEqual(result["dominance_signature"]["minimum_log_power"], "1")
        self.assertEqual(result["dominance_signature"]["dominant_components"], ["log"])
        self.assertEqual(result["recovery_certificate"]["old_modulus"], {"kind": "rational", "value": "1"})
        self.assertEqual(result["recovery_certificate"]["log_modulus"]["kind"],
                         "exact_log_algebraic_expression")
        self.assertFalse(result["recovery_certificate"]["finite_query_infers_sequence_limit"])
        self.assertEqual(result["mathematical_parameter_scope"], "every real a>0 and every real ell>=0")
        self.assertFalse(result["generic_exact_log_fold_or_cutoff_evaluator_claimed"])
        self.assertFalse(result["arbitrary_real_parameter_text_accepted"])
        self.assertFalse(result["floating_point_accepted"])
        self.assertFalse(result["numeric_root_finding_used"])
        self.assertFalse(result["solver_used"])
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample_raw = subject.canonical_bytes(query) + b"\n"
        self.assertEqual(hashlib.sha256(sample_raw).hexdigest(), EXPECTED_SAMPLE)
        for field, value in (("order", "sqrt(2)"), ("order", 0.5),
                             ("log_power", -1), ("log_power", 0.5)):
            changed = copy.deepcopy(query)
            changed["components"][0][field] = value
            with self.assertRaises(ValueError):
                subject.analyze_target(changed)

    def test_03_product_closure_comparison_and_algebraic_embedding(self):
        audit = self.audit["tail_closure_comparison_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "956ed78519d7c34d0af1e5850824ac4d95fb3958596f1a2b0e9248ccb4f9862a")
        self.assertEqual(audit["counts"], {
            "parameter_count": 5, "product_check_count": 25, "comparison_check_count": 25,
            "initial_value_check_count": 5, "strict_decrease_certificate_count": 5,
            "algebraic_embedding_identity_count": 2})
        self.assertEqual(subject.product_parameters((Fraction(1, 2), Fraction(1, 3)),
                                                    (Fraction(2), Fraction(3))),
                         (Fraction(5, 2), Fraction(10, 3)))
        self.assertEqual(subject.compare_tails((1, 1), (2, 0)), 1)
        self.assertEqual(subject.compare_tails((1, 2), (1, 1)), -1)
        self.assertEqual(subject.compare_tails(("1/2", 3), ("1/2", 3)), 0)
        self.assertTrue(audit["closed_under_products"])
        self.assertFalse(audit["closed_under_arbitrary_sums"])
        self.assertFalse(audit["finite_rows_replace_general_real_parameter_proof"])

    def test_04_single_envelope_asymptotic_and_full_constant(self):
        audit = self.audit["single_envelope_asymptotic_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "c541251c4c71f9f1b53f5de1260db6ec89feebc35a83b0c18fa1b68b64fd8924")
        self.assertEqual(audit["counts"], {
            "single_component_asymptotic_count": 5, "stationary_identity_check_count": 5,
            "integer_rounding_check_count": 5, "exact_constant_power_certificate_count": 5,
            "algebraic_reduction_count": 2})
        row = subject.envelope_asymptotic(1, 1)
        self.assertEqual(row["envelope_asymptotic"]["time_exponent"], "1/2")
        self.assertEqual(row["envelope_asymptotic"]["log_exponent"], "-1/2")
        self.assertEqual(row["full_constant_power_certificate"]["power"], 2)
        self.assertEqual(row["full_constant_power_certificate"]["value"], "8")
        other = subject.envelope_asymptotic(2, "1/2")
        self.assertEqual(other["full_constant_power_certificate"]["power"], 6)
        self.assertEqual(other["full_constant_power_certificate"]["value"], "2187/16")
        self.assertTrue(audit["missing_(a+1)_factor_would_break_sim"])
        self.assertFalse(audit["numeric_roots_or_floating_logs_used"])

    def test_05_mixed_dominance_signature(self):
        audit = self.audit["mixed_dominance_signature_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "b9316b33464557de8fd0de04b6394ecc9892735fbca8199a7618d3ae0bad0726")
        self.assertEqual(audit["counts"], {
            "mixed_vector_count": 5, "component_row_count": 13, "dominant_component_count": 7,
            "nondominant_component_count": 6, "same_m_distinct_log_signature_pair_count": 1})
        query = subject.make_query(components=(("a", 1, 2), ("b", 1, 1), ("c", 2, 0)))
        result = subject.analyze_target(query)
        signature = result["dominance_signature"]
        self.assertEqual((signature["minimum_order"], signature["minimum_log_power"],
                          signature["dominant_multiplicity"]), ("1", "1", 1))
        self.assertEqual(signature["dominant_components"], ["b"])
        self.assertEqual(result["mixed_envelope_asymptotic"]["F_over_G_star_limit"], 1)
        self.assertFalse(audit["old_17_phase_projection_or_fiber_theory_reproduced"])

    def test_06_bounded_cost_repair(self):
        audit = self.audit["repair_and_counterexample_audit"]
        self.assertEqual(audit["counts"]["bounded_cost_repair_count"], 4)
        self.assertEqual(audit["bounded_rows_sha256"],
                         hashlib.sha256(subject.canonical_bytes(audit["rows"][:4])).hexdigest())
        repair = subject.bounded_cost_repair(1, 2, "1/2")
        self.assertEqual(repair["B"], "1/2")
        self.assertIn("iff", repair["equivalence"])
        self.assertEqual(repair["unbounded_time_upper_bound"],
                         "B^(m+1)*log(e+t_n)^ell_*/(1+t_n)->0")
        self.assertTrue(repair["repair_uses_a_finite_uniform_bound"])
        self.assertFalse(repair["finite_stage_limit_inference"])
        self.assertTrue(audit["bounded_cost_repair_is_not_a_global_failure_claim"])

    def test_07_unbounded_counterexample_and_critical_classification(self):
        audit = self.audit["repair_and_counterexample_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "30799392a6ac26b4c7930b44a7b143d10da8e975d6bd11e2190fe8b1079dbfbe")
        self.assertEqual(audit["counts"], {
            "bounded_cost_repair_count": 4, "unbounded_counterexample_count": 5,
            "subcritical_log_power_count": 2, "critical_log_power_count": 1,
            "supercritical_log_power_count": 2,
            "same_old_coordinate_recovery_separation_count": 1})
        algebraic = subject.unbounded_counterexample(0)
        critical = subject.unbounded_counterexample(1)
        supercritical = subject.unbounded_counterexample(2)
        self.assertEqual(algebraic["old_modulus_exact"], "1/n")
        self.assertEqual(algebraic["actual_ratio_class"], "zero")
        self.assertEqual(critical["log_modulus_class"], "one")
        self.assertEqual(critical["actual_ratio_class"], "one_over_two_sqrt_two")
        self.assertEqual(critical["critical_actual_limit"], "1/(2*sqrt(2))")
        self.assertEqual(supercritical["actual_ratio_class"], "infinity")
        self.assertEqual(algebraic["old_coarse_coordinates"], critical["old_coarse_coordinates"])
        self.assertEqual(algebraic["old_coarse_coordinates"],
                         {"limsup_cost": "infinity", "limsup_old_modulus": "0",
                          "limsup_time_ratio": "0"})
        self.assertFalse(critical["numeric_exponential_or_logarithm_evaluated"])

    def test_08_algebraic_baseline_and_frozen_predecessor(self):
        audit = self.audit["algebraic_baseline_embedding_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "578dcdc4acdf7cae74e6de5b36674996f4fb709e2260f6ca2af909a37e969984")
        self.assertEqual(audit["counts"], {
            "algebraic_envelope_certificate_count": 18, "integer_order_certificate_count": 9,
            "half_integer_certificate_count": 9, "ell_zero_modulus_equality_count": 4})
        self.assertEqual(audit["baseline_rows_sha256"],
                         hashlib.sha256(subject.canonical_bytes(audit["rows"][:18])).hexdigest())
        self.assertTrue(audit["old_algebraic_tail_is_exact_subfamily"])
        self.assertFalse(audit["old_round104_witness_rewritten"])
        self.assertEqual(file_sha256(ROOT / "见证/运输/branch01-mixed-real-order-classification.json"),
                         subject.PREVIOUS_WITNESS_SHA256)
        self.assertEqual(file_sha256(ROOT / "测试/test_branch01_mixed_real_order_classification.py"),
                         ROUND104_TEST)

    def test_09_failure_classification_and_scope_boundaries(self):
        audit = self.audit["failure_classification_audit"]
        self.assertEqual(audit["rows_sha256"],
                         "44dfb5adcd2dc40f20bd232c16db60c06eb83e00a410b0c8b64ed353d875122a")
        self.assertEqual(audit["counts"], {
            "preserved_category_count": 4, "refined_category_count": 4, "forbidden_step_count": 6})
        boundaries = self.audit["boundaries"]
        self.assertTrue(boundaries["log_modulus_zero_limit_equivalent_within_fixed_finite_family"])
        self.assertTrue(boundaries["unbounded_cost_old_modulus_counterexample_certified"])
        self.assertFalse(boundaries["generic_positive_ell_exact_fold_or_cutoff_evaluator_claimed"])
        self.assertFalse(boundaries["arbitrary_nonalgebraic_tails_covered"])
        self.assertFalse(boundaries["infinite_component_families_covered"])
        self.assertFalse(boundaries["independent_component_times_covered"])
        self.assertFalse(boundaries["complete_observational_equivalence_theory_covered"])
        self.assertFalse(boundaries["round106_formal_objects_created"])

    def test_10_external_examples_invalid_inputs_and_permutations(self):
        external = self.audit["external_examples"]
        self.assertEqual(external["rows_sha256"],
                         "500863393a4da4dda46caba8affa03814f3fb768c47dc449a15fd87e6337945a")
        self.assertEqual(external["counts"], {
            "external_example_count": 5, "permutation_check_count": 5,
            "semantic_field_check_count": 28})
        self.assertTrue(external["component_permutations_are_canonical"])
        self.assertFalse(external["unsupported_real_parameters_use_float_fallback"])
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], len(invalid["rows"]))
        self.assertEqual(invalid["invalid_case_count"], 42)
        self.assertEqual(invalid["violation_count"], 0)
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        query = subject.sample_query()
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(query)),
                         subject.canonical_bytes(subject.analyze_target(reversed_query)))

    def test_11_formal_theorem_and_frozen_repository_boundaries(self):
        theorem_path = ROOT / "文档/分支01/定理/横超射线值的对数代数尾封闭族与对数证书.md"
        self.assertEqual(file_sha256(theorem_path), EXPECTED_THEOREM)
        text = theorem_path.read_text()
        for phrase in ("B01-T250", "B01-T251", "1/(2\\sqrt2)", "不自动开始第106轮",
                       "NO_GIT_METADATA: local commit not performed"):
            self.assertIn(phrase, text)
        self.assertNotIn("非负有有理", text)
        self.assertEqual(text.count("\\("), text.count("\\)"))
        self.assertEqual(text.count("\\["), text.count("\\]"))
        self.assertEqual(file_sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        self.assertEqual(file_sha256(ROOT / "测试/test_第105轮.py"),
                         "714391c91ee975e997557bd2366dc368200b889fa9df0efd860b23a91942b419")
        self.assertEqual(file_sha256(ROOT / "思维过程/第105轮-2026-12-03.md"),
                         "ed89e679960521ef0e7863073dca32f3cf3c1695e53acf8fecdd9b3e9d52b203")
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
