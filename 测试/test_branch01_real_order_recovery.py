"""Focused round-103 acceptance tests; never invoke a witness writer."""
from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import unittest

from typeb.transport import branch01_real_order_recovery as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "97c464d04aea85389ace26369d3cf7fc103334d3950135059c83b5682520b022"
EXPECTED_AUDIT_BYTES = 284925
EXPECTED_ORDINARY = "3f4a2e5d3c1bed42341a7efb8e681e8be95b5fc899de1878dcf843e7982a33d8"
EXPECTED_FULL_NEWLINE = "ac5bf69905f4972b5255ceb645aaa1f786bb4cb0ae1d17e256ecdaabc29b78cd"
EXPECTED_STANDARD_OUTPUT = "b18d02521041e9284faa57223cf348adb43737eb2578f952f9ff07fc73c84ace"
EXPECTED_MAIN = "667951ba4636d81d834d641e38180aab386f9ea16427d0829ffe019eb11070f2"
EXPECTED_INDEPENDENT = "2236387ae8ca6a3dbd57af6a29a3b3bd13d3ce1a2c3a6f41310da57585be0e8b"
EXPECTED_THEOREM = "a04178471056367c92a43f1ce44ccd0856ced53f537853133e8267a1d92d61db"
ROUND102_TEST = "005d495ea4b41a2a37d7638b8d74ba25191feac5dd6f6a8ecf0e7ee68f0936c5"
EXPECTED_ENVELOPE_ROWS = "80ecc235d43fb005b575074373b8eba10396134825fe745b5f334a4d1f8c548c"
EXPECTED_PHASE_ROWS = "fd955c57a275da1710c16d2dc1e263c01429684d56e943468e171d4157add21e"
EXPECTED_NAMED_ROWS = "1f8b5bb2e8423c0fba1f1d4fbf2a6d4b4b226d3988f007f7829bf2b8a3dadfa9"
EXPECTED_FIBER_ROWS = "d989c09a3af51edd5754cbf61b0f99400a461a079ccdb3602425e2babef77434"
EXPECTED_CENSUS_ROWS = "afca897a2536a0d0dbbb57f95666d374a5a504893433716b16a41aa0ebf5f63b"
EXPECTED_COMPATIBILITY_ROWS = "dcbade167314fa6f3f6fa159e49ef81c4136a6469ad9c063bc250688738dbfe7"
EXPECTED_EXTERNAL_ROWS = "2e7b8595e5ff0ae57aece6ab3ec402ef0eb7b8c5f0d57ff50369f47aaf0adc1f"


def load_independent():
    path = ROOT / "测试/只读分支01第103轮实阶恢复验证.py"
    spec = importlib.util.spec_from_file_location("round103_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class Round103RealOrderRecoveryTests(unittest.TestCase):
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
        self.assertEqual(hashlib.sha256(subject.canonical_bytes(subject.audit_payload(self.audit)) + b"\n").hexdigest(),
                         EXPECTED_ORDINARY)
        self.assertEqual(file_sha256(ROOT / "src/typeb/transport/branch01_real_order_recovery.py"), EXPECTED_MAIN)
        self.assertEqual(file_sha256(ROOT / "测试/只读分支01第103轮实阶恢复验证.py"), EXPECTED_INDEPENDENT)
        source = (ROOT / "测试/只读分支01第103轮实阶恢复验证.py").read_text()
        self.assertNotIn("from typeb", source)
        self.assertNotIn("import typeb", source)
        self.assertNotIn("def write_witness", source)
        self.assertNotIn("--write-witness", source)

    def test_02_strict_schema_sample_and_exact_scope(self):
        result = subject.analyze_target(subject.sample_query())
        self.assertEqual(result["minimum_order"], "1/2")
        self.assertEqual(result["exponent"], "3/2")
        self.assertTrue(result["feasible"])
        self.assertEqual(result["candidate"], {"A": "2", "V": "1", "T": "2"})
        self.assertEqual(result["mathematical_order_scope"], "every positive real order")
        self.assertEqual(result["machine_exact_order_scope"], "positive rational orders only")
        self.assertFalse(result["arbitrary_real_order_text_accepted"])
        self.assertFalse(result["floating_point_accepted"])
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        query = subject.sample_query()
        query["components"][0]["order"] = "sqrt(2)"
        with self.assertRaises(ValueError):
            subject.analyze_target(query)
        query = subject.sample_query()
        query["candidate"]["A"] = 0.5
        with self.assertRaises(ValueError):
            subject.analyze_target(query)

    def test_03_integer_power_comparisons_include_irrational_powers(self):
        half = subject.Fraction(1, 2)
        exponent = half + 1
        self.assertEqual(subject.power_comparison(subject.Fraction(2), exponent, subject.Fraction(1)), 1)
        self.assertEqual(subject.power_comparison(subject.Fraction(4), exponent, subject.Fraction(8)), 0)
        self.assertEqual(subject.boundary_comparison(subject.Fraction(1), subject.Fraction(2),
                                                     subject.Fraction(1), exponent), -1)
        self.assertEqual(subject.boundary_comparison(subject.Fraction(2), subject.Fraction(2),
                                                     subject.Fraction(1), exponent), 1)
        self.assertEqual(subject.boundary_comparison(subject.Fraction(4), subject.Fraction(4),
                                                     subject.Fraction(16), subject.Fraction(5, 2)), 0)
        self.assertEqual(subject.cap_comparison(subject.Fraction(16), subject.Fraction(4),
                                                subject.Fraction(4), subject.Fraction(5, 2)), 0)

    def test_04_real_order_envelope_proof_repair(self):
        audit = self.audit["real_order_envelope_audit"]
        self.assertEqual(audit["rows_sha256"], EXPECTED_ENVELOPE_ROWS)
        self.assertEqual(audit["counts"], {"order_count": 8, "subunit_order_count": 3,
            "integer_crossing_and_D_check_count": 36, "exact_symbolic_counterexample_count": 2})
        special = audit["special_subunit_order_counterexample"]
        self.assertTrue(special["D_strictly_below_old_lower_bound"])
        self.assertEqual(special["integer_inequality_certificate"], "2^1<(3/2)^2, equivalently 8<9")
        self.assertEqual(special["optimal_cutoff_at_probe"], 0)
        self.assertTrue(audit["old_integer_proof_requires_genuine_repair"])
        self.assertFalse(audit["finite_rows_replace_continuity_inverse_or_growth_proof"])

    def test_05_seventeen_phases_and_explicit_realizations(self):
        audit = self.audit["phase_and_joint_law_audit"]
        self.assertEqual(audit["rows_sha256"], EXPECTED_PHASE_ROWS)
        self.assertEqual(audit["counts"], {"order_count": 8, "phase_combination_count": 216,
            "feasible_pattern_row_count": 136, "infeasible_pattern_row_count": 80,
            "explicit_realization_count": 136, "integer_baseline_pattern_check_count": 51})
        self.assertTrue(audit["seventeen_phase_set_is_order_independent"])
        self.assertEqual(sum(row["feasible"] for row in audit["rows"] if row["order"] == "1/2"), 17)
        self.assertFalse(audit["finite_phase_rows_replace_general_limsup_proof"])

    def test_06_named_exact_boundaries(self):
        audit = self.audit["named_exact_boundary_audit"]
        self.assertEqual(audit["rows_sha256"], EXPECTED_NAMED_ROWS)
        self.assertEqual(audit["counts"], {"named_case_count": 16, "feasible_case_count": 10,
            "infeasible_case_count": 6, "exact_integer_power_comparison_count": 32})
        by_name = {row["name"]: row for row in audit["rows"]}
        self.assertFalse(by_name["subunit_irrational_power_below"]["feasible"])
        self.assertTrue(by_name["subunit_irrational_power_above"]["feasible"])
        self.assertTrue(by_name["two_thirds_boundary"]["feasible"])
        self.assertTrue(audit["symbolic_boundary_is_not_a_float"])
        self.assertFalse(audit["irrational_power_approximately_evaluated"])

    def test_07_real_order_fibers_and_single_fiber_gluing(self):
        audit = self.audit["realization_fiber_audit"]
        self.assertEqual(audit["rows_sha256"], EXPECTED_FIBER_ROWS)
        self.assertEqual(audit["counts"], {"fiber_row_count": 40,
            "single_fiber_membership_check_count": 120, "nonempty_rational_or_infinite_witness_count": 120,
            "symbolic_endpoint_count": 64, "monotonicity_comparison_count": 48})
        candidate = {"A": "2", "V": "1", "T": "1"}
        fibers = subject.all_fibers(candidate, subject.Fraction(1, 2))
        self.assertFalse(fibers["T_given_AV"]["specified_third_value_member"])
        self.assertEqual(fibers["T_given_AV"]["lower"]["kind"], "sharp_real_order_time_boundary")
        self.assertFalse(fibers["V_given_AT"]["specified_third_value_member"])
        self.assertFalse(fibers["A_given_VT"]["specified_third_value_member"])
        self.assertIsNone(subject.make_realization(candidate, subject.Fraction(1, 2)))
        self.assertTrue(audit["every_nonempty_fiber_has_rational_or_infinity_witness"])
        self.assertFalse(audit["root_or_power_evaluated_numerically"])

    def test_08_finite_census_is_not_general_proof(self):
        audit = self.audit["finite_rational_order_census"]
        self.assertEqual(audit["rows_sha256"], EXPECTED_CENSUS_ROWS)
        self.assertEqual(audit["counts"], {"query_count": 1080, "order_count": 5,
            "feasible_query_count": 505, "infeasible_query_count": 575,
            "single_fiber_membership_check_count": 3240, "explicit_realization_check_count": 505,
            "nonempty_fiber_witness_count": 2778, "integer_old_joint_law_check_count": 432})
        self.assertFalse(audit["finite_grid_replaces_positive_real_order_proof"])
        self.assertFalse(audit["finite_grid_used_to_accept_arbitrary_real_text"])

    def test_09_integer_baseline_and_direct_predecessor_identities(self):
        audit = self.audit["integer_baseline_compatibility_audit"]
        self.assertEqual(audit["rows_sha256"], EXPECTED_COMPATIBILITY_ROWS)
        self.assertEqual(audit["counts"], {"integer_order_count": 4, "joint_law_check_count": 500,
            "fiber_empty_and_member_check_count": 1500, "nonempty_old_fiber_count": 1320,
            "old_schema_rejection_count": 1})
        self.assertTrue(audit["integer_baseline_mathematical_semantics_preserved"])
        self.assertFalse(audit["old_independent_time_schema_reused"])
        self.assertEqual(file_sha256(ROOT / "见证/运输/branch01-independent-time-synchronization.json"),
                         subject.PREVIOUS_WITNESS_SHA256)
        self.assertEqual(file_sha256(ROOT / "测试/test_branch01_independent_time_synchronization.py"), ROUND102_TEST)

    def test_10_external_examples_invalid_inputs_and_permutations(self):
        external = self.audit["external_examples"]
        self.assertEqual(external["rows_sha256"], EXPECTED_EXTERNAL_ROWS)
        self.assertEqual(external["counts"], {"external_example_count": 4,
            "permutation_check_count": 3, "semantic_field_check_count": 28})
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], 42)
        self.assertEqual(invalid["violation_count"], 0)
        self.assertTrue(invalid["arbitrary_real_expression_rejected_not_approximated"])
        query = subject.sample_query()
        reversed_query = copy.deepcopy(query)
        reversed_query["components"].reverse()
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(query)),
                         subject.canonical_bytes(subject.analyze_target(reversed_query)))

    def test_11_formal_theorem_and_frozen_repository_boundaries(self):
        theorem_path = ROOT / "文档/分支01/定理/横超射线值的正实阶恢复律与精确语义.md"
        self.assertEqual(file_sha256(theorem_path), EXPECTED_THEOREM)
        text = theorem_path.read_text()
        for phrase in ("B01-T246", "B01-T247", "8<9", "正有理阶", "不调用求解器", "不自动开始第104轮"):
            self.assertIn(phrase, text)
        self.assertEqual(file_sha256(ROOT / "README.md"),
                         "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6")
        self.assertEqual(file_sha256(ROOT / "测试/test_第103轮.py"),
                         "0d08d1fbc90aa332c19008f7515b3424815cf5d5619897c1181aa28dd48579e5")
        self.assertEqual(file_sha256(ROOT / "思维过程/第103轮-2026-12-03.md"),
                         "b52bc10f78113c9c69745c54216785612e13aad06731ceb0b29a921dc1023426")
        self.assertFalse((ROOT / ".git").exists())
        self.assertFalse(list(ROOT.glob("src/typeb/transport/*round121*")))
        self.assertFalse(list(ROOT.glob("思维过程/分支01/第121轮*.md")))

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
            self.assertIn("id: B01-T246", registry)
            self.assertIn("id: B01-T247", registry)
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
