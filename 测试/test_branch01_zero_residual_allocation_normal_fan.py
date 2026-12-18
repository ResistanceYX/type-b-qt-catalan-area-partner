"""Focused round-119 linear-objective and normal-fan tests; never invoke a witness writer."""
from __future__ import annotations

import hashlib
import importlib.util
import os
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import unittest

from typeb.transport import branch01_zero_residual_allocation_normal_fan as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "eb66e0c990ebc64f49a9fc2a94baf7be08d34d60072b963c717277b4a6a9085e"
EXPECTED_AUDIT_BYTES = 93942
EXPECTED_ORDINARY = "7aeccda58d3dfd4fa73b3e8cd3f2cc2f3d093e5f89e5d511d973307c676328bf"
EXPECTED_FULL_NEWLINE = "361e2f2c43b13986ea279adf1db7ec5c94f35a04f457b96e5ba7480fbc135a58"
EXPECTED_STANDARD_OUTPUT = "61842c0a8db939d8193f878c1eb454b1ca0a5881e3440e5a152f26bed74c649d"
EXPECTED_SAMPLE = "7974d4b7a1d2f3c5b60128fb1dfcd56ac995e8bb35b419ec962180621af87bda"
EXPECTED_MAIN = "85c325e1e30d732e978f3b4aa220cbf6744e67d95cbd7c1aef07b288c0290cb6"
EXPECTED_INDEPENDENT = "04ebc0ed46267d32a55dc6bf0b9819a2637a7b54abe038f8f4bbd1ecb23148bb"
EXPECTED_THEOREM = "34d90de8b0ebf7199cbd3c5f3573ee2825a48035b253540ca622f308668c6c94"
EXPECTED_ROUND118_WITNESS = "919b593f4dc4b018feb5aeed6d6c9689055f5b542a6047969c93a2771c8155d5"


def load_independent():
    path = ROOT / "测试/只读分支01第119轮零残差分配法扇验证.py"
    spec = importlib.util.spec_from_file_location("round119_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def certificate(query, name):
    return subject.analyze_target(query)["zero_residual_allocation_normal_fan"]


class Round119ZeroResidualAllocationNormalFanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.audit = subject.build_audit()
        cls.independent = load_independent()
        cls.independent_audit = cls.independent.build_audit()
        cls.cases = {name: query for name, query, _ in subject._optimal_face_cases()}
        cls.symbolic = dict(subject._symbolic_cases())

    def test_01_dual_full_audit_and_frozen_source_identities(self):
        self.assertEqual(self.audit["status"], "PASS")
        self.assertEqual(self.audit["violation_count"], 0)
        raw = subject.canonical_bytes(self.audit)
        self.assertEqual(raw, subject.canonical_bytes(self.independent_audit))
        self.assertEqual(len(raw), EXPECTED_AUDIT_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_WITNESS)
        self.assertEqual(hashlib.sha256(raw + b"\n").hexdigest(), EXPECTED_FULL_NEWLINE)
        ordinary = subject.canonical_bytes(subject.audit_payload(self.audit)) + b"\n"
        self.assertEqual(hashlib.sha256(ordinary).hexdigest(), EXPECTED_ORDINARY)
        identities = {
            "src/typeb/transport/branch01_zero_residual_allocation_normal_fan.py": EXPECTED_MAIN,
            "测试/只读分支01第119轮零残差分配法扇验证.py": EXPECTED_INDEPENDENT,
            "文档/分支01/定理/横超射线值的零残差成本分配最优面与法扇.md": EXPECTED_THEOREM,
            "src/typeb/transport/branch01_zero_residual_allocation_face_lattice.py": "0987d4757a62c81cba401f39fcdd2f897e7a881c72ef53bd5d7bfc7e466c866d",
            "测试/只读分支01第118轮零残差分配面格验证.py": "7e237e87f95bb2d448457403543d6af00a385ede67cf142524c2308ade8bb3cb",
            "测试/test_branch01_zero_residual_allocation_face_lattice.py": "d8b68939673b5a228873589d1e991962fe95356de09dd0b2911bf8e08ab94cb5",
            "文档/分支01/定理/横超射线值的零残差成本分配面格与f向量.md": "0de229e1a45509704cdf7b0d30a5a28ac66d0349cf4a00dc706a18082675f16a",
            "思维过程/分支01/第118轮-2026-12-17.md": "f0cf294854eabd231cdd57badfd76821e50c5c2bd54b8e794bc033fe1f8b4f45",
            "见证/运输/branch01-zero-residual-allocation-face-lattice.json": EXPECTED_ROUND118_WITNESS,
            "测试/test_第119轮.py": "cd6a5d7fdefcae440330264fbe614da4401f6329f348857aa61bf98c2df615cb",
            "思维过程/第119轮-2026-12-04.md": "f55ddce3d4c368995b2ef2ee2118b9c364e70735cef4d77f9198e10ff09cacca",
            "测试/test_第120轮.py": "cc49517d3864ddc2927cb1c6af1fd943137121e6625cb23257b8fcc2e73b3523",
            "思维过程/第120轮-2026-12-04.md": "fed00439d6dd506cda2565aa3193a9ac0bdea2df913d852101023fdc50d5daf3",
            "README.md": "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6",
        }
        for relative, expected in identities.items():
            self.assertEqual(file_sha256(ROOT / relative), expected, relative)
        source = (ROOT / "测试/只读分支01第119轮零残差分配法扇验证.py").read_text()
        for forbidden in ("from typeb", "import typeb", "def write_witness", "--write-witness", '.open("xb")'):
            self.assertNotIn(forbidden, source)
        self.assertFalse((ROOT / ".git").exists())

    def test_02_complete_regions_and_standard_optimal_faces(self):
        section = self.audit["linear_objective_region_audit"]
        self.assertEqual(section["counts"], {"case_count": 14, "empty_case_count": 2,
            "symbolic_case_count": 3, "permutation_check_count": 14})
        result = subject.analyze_target(subject.sample_query())
        current = result["zero_residual_allocation_normal_fan"]
        maximum, minimum = current["maximization"], current["minimization"]
        self.assertEqual(maximum["optimal_value_exact_rational"], "2")
        self.assertEqual(maximum["optimal_face_support"], ["middle"])
        self.assertEqual(maximum["optimal_extreme_point_ids"], ["single:middle"])
        self.assertEqual(minimum["optimal_value_exact_rational"], "1/2")
        self.assertEqual(minimum["optimal_face_support"], ["fast", "slow"])
        self.assertEqual(minimum["optimal_extreme_point_ids"], ["pair:fast,slow"])
        self.assertEqual(maximum["dual_certificate"]["lambda"], "-1/2")
        self.assertEqual(maximum["dual_certificate"]["mu"], "3")
        self.assertEqual(minimum["dual_certificate"]["lambda"], "-1/2")
        self.assertEqual(minimum["dual_certificate"]["mu"], "3/2")
        self.assertEqual(current["normal_fan"]["normal_cone_count"], 3)
        self.assertTrue(result["round118_result_exactly_embedded"])

    def test_03_optimal_extreme_hull_and_positive_dimensional_ties(self):
        section = self.audit["optimal_face_audit"]
        self.assertEqual(section["counts"], {"case_count": 10, "exact_nonempty_case_count": 9,
            "empty_case_count": 1, "max_min_certificate_count": 18, "permutation_check_count": 10})
        self.assertTrue(section["optimal_extreme_point_convex_hull_equals_optimal_face"])
        whole = certificate(self.cases["whole_fiber_dual_tie"], "whole")
        for row in (whole["maximization"], whole["minimization"]):
            self.assertTrue(row["optimal_face_is_whole_fiber"])
            self.assertEqual(row["optimal_face_affine_dimension"], 1)
            self.assertEqual(row["optimal_extreme_point_count"], 2)
            self.assertFalse(row["unique_optimal_extreme_point"])
            self.assertFalse(row["unique_optimal_point"])
            self.assertTrue(row["all_optimal_points_are_convex_combinations_of_listed_optimal_extreme_points"])
        standard = certificate(subject.sample_query(), "standard")
        self.assertTrue(standard["maximization"]["unique_optimal_extreme_point"])
        self.assertTrue(standard["maximization"]["unique_optimal_point"])
        self.assertFalse(whole["unique_extreme_point_equated_with_unique_optimal_point"])

    def test_04_original_sense_duals_and_equal_time_nonzero_mu(self):
        query = self.cases["equal_time_vertex_requires_nonzero_mu"]
        current = certificate(query, "equal-time")
        maximum = current["maximization"]
        self.assertEqual(maximum["optimal_face_support"], ["middle"])
        self.assertEqual(maximum["optimal_value_exact_rational"], "10")
        self.assertEqual(maximum["dual_certificate"]["lambda"], "-20")
        self.assertEqual(maximum["dual_certificate"]["mu"], "50")
        weights = {row["component"]: Fraction(row["weight"]) for row in query["objective_weights"]}
        times = {row["component"]: Fraction(row["time"]) for row in query["times"]}
        for sense_name, row in (("max", current["maximization"]), ("min", current["minimization"])):
            dual = row["dual_certificate"]
            lam = Fraction(dual["lambda"])
            mu = None if dual["mu"] is None else Fraction(dual["mu"])
            self.assertIsNotNone(mu)
            support = set(row["optimal_face_support"])
            for name in times:
                bound = lam + mu / times[name]
                if sense_name == "max":
                    self.assertLessEqual(weights[name], bound)
                else:
                    self.assertGreaterEqual(weights[name], bound)
                if name in support:
                    self.assertEqual(weights[name], bound)
                else:
                    self.assertNotEqual(weights[name], bound)
            optimum = Fraction(row["optimal_value_exact_rational"])
            self.assertEqual(optimum, 2 * (lam + mu / 2))

    def test_05_complete_normal_fan_dimensions_and_relative_interiors(self):
        section = self.audit["normal_fan_audit"]
        self.assertEqual(section["counts"], {"strict_interior_case_count": 11,
            "normal_cone_count": 133, "relative_interior_witness_check_count": 133,
            "dimension_complement_check_count": 133, "permutation_check_count": 11})
        current = certificate(subject.sample_query(), "fan")
        fan = current["normal_fan"]
        self.assertTrue(fan["normal_fan_complete"])
        self.assertTrue(fan["relative_interiors_partition_objective_space"])
        self.assertEqual(fan["common_lineality_dimension"], 2)
        self.assertFalse(fan["pointed_or_essentialized_fan_claimed"])
        dimensions = sorted((cone["face_affine_dimension"], cone["normal_cone_dimension"])
                            for cone in fan["normal_cones"])
        self.assertEqual(dimensions, [(0, 3), (0, 3), (1, 2)])
        for cone in fan["normal_cones"]:
            self.assertTrue(cone["relative_interior_witness_exact_optimization_checked"])
            self.assertFalse(cone["empty_face_normal_cone_emitted"])
            self.assertEqual(cone["normal_cone_lineality_dimension"], 2)

    def test_06_simplex_boundary_zero_total_and_empty_semantics(self):
        fastest = certificate(self.cases["fastest_boundary_forced_weights_arbitrary"], "fastest")
        self.assertEqual(fastest["maximization"]["optimal_face_support"], ["c"])
        self.assertEqual(fastest["maximization"]["optimal_value_exact_rational"], "4")
        self.assertEqual(fastest["minimization"]["optimal_face_support"], ["b"])
        self.assertEqual(fastest["minimization"]["optimal_value_exact_rational"], "2")
        self.assertEqual(fastest["normal_fan"]["normal_cone_count"], 3)
        for cone in fastest["normal_fan"]["normal_cones"]:
            self.assertEqual(cone["forced_zero_components"], ["a", "d"])
            self.assertTrue(cone["forced_zero_objective_weights_arbitrary"])
        zero = certificate(self.cases["zero_total_all_objectives"], "zero")
        self.assertEqual(zero["maximization"]["optimal_value_exact_rational"], "0")
        self.assertEqual(zero["minimization"]["optimal_value_exact_rational"], "0")
        self.assertEqual(zero["normal_fan"]["normal_cone_count"], 1)
        self.assertEqual(zero["normal_fan"]["normal_cones"][0]["normal_cone_dimension"], 2)
        empty = certificate(self.cases["empty_has_no_optimum"], "empty")
        self.assertTrue(empty["fiber_empty"])
        self.assertIsNone(empty["maximization"]["optimal_value_exact_rational"])
        self.assertIsNone(empty["minimization"]["optimal_face_id"])
        self.assertEqual(empty["normal_fan"]["normal_cone_count"], 0)
        self.assertFalse(empty["normal_fan"]["normal_fan_complete"])

    def test_07_duplicate_layers_and_nonsimplex_face_fans(self):
        square_query = subject.from_previous_query(subject.previous._combinatorial_query(2, 0, 2))
        square_lattice = subject.analyze_target(square_query)["round118_face_lattice_result"]["zero_residual_allocation_face_lattice"]
        square = certificate(square_query, "square")["normal_fan"]
        self.assertEqual(square_lattice["f_vector"], [4, 4, 1])
        self.assertEqual(square["normal_cone_count"], 9)
        high_query = subject.from_previous_query(subject.previous._combinatorial_query(2, 2, 2))
        high = certificate(high_query, "high")["normal_fan"]
        self.assertEqual(high["normal_cone_count"], 39)
        self.assertFalse(high["repeated_time_layers_merged"])
        self.assertFalse(high["pointed_or_essentialized_fan_claimed"])
        for cone in high["normal_cones"]:
            self.assertEqual(cone["normal_cone_dimension"] + cone["face_affine_dimension"], 6)
            weights = {row["component"]: row["weight_exact_rational"]
                       for row in cone["relative_interior_objective_witness"]["weights"]}
            for name in cone["face_support"]:
                self.assertEqual(weights[name], "0")
            for name in cone["forced_zero_components"]:
                self.assertEqual(weights[name], "0")

    def test_08_symbolic_affine_values_and_nested_condition_leaves(self):
        section = self.audit["symbolic_objective_audit"]
        self.assertEqual(section["counts"], {"case_count": 8, "symbolic_case_count": 6,
            "conditional_regime_count": 16, "permutation_check_count": 8})
        three = certificate(self.symbolic["three_levels_three_types"], "three")
        first = three["conditional_regimes"][0]
        pair = next(row for row in first["vertex_objective_templates"]
                    if row["extreme_point_id"] == "pair:decay,grow")
        affine = pair["normalized_objective_affine_in_inverse_scalar"]
        self.assertEqual(affine["constant_exact_rational"], "-5/2")
        self.assertEqual(affine["inverse_scalar_coefficient_exact_rational"], "9/2")
        self.assertEqual(affine["expression"], "(-5/2)+(9/2)/s")
        self.assertFalse(pair["comparison_with_other_symbolic_vertices_numerically_decided"])
        nested = certificate(self.symbolic["zero_time_nested_three_positive_levels"], "nested")
        self.assertEqual(nested["conditional_regime_count"], 5)
        self.assertEqual([row["name"] for row in nested["conditional_regimes"]], [
            "below_minimum_positive_time", "fastest_level_boundary",
            "strict_interior/open_interval_1", "strict_interior/open_interval_2",
            "strict_interior/equal_time_level_1"])
        self.assertTrue(nested["conditional_regimes_mutually_exclusive_and_exhaustive"])
        self.assertFalse(nested["conditional_face_or_cone_count_equated_with_active_count"])
        for row in nested["conditional_regimes"][2:]:
            self.assertTrue(row["nested_conditional_regime_expanded"])
            self.assertIsNone(row["activation_certified"])
            self.assertEqual(row["outer_activation_condition"], "(2)<s<(7)")
            self.assertFalse(row["numeric_inverse_evaluated"])

    def test_09_round118_embedding_and_external_permutations(self):
        section = self.audit["round118_exact_embedding_audit"]
        self.assertEqual(section["counts"], {"round118_full_result_exact_count": 16,
            "permutation_check_count": 16})
        query = subject.sample_query()
        result = subject.analyze_target(query)
        old = subject.previous.analyze_target(subject.to_previous_query(query))
        self.assertEqual(result["round118_face_lattice_result"], old)
        self.assertTrue(result["round118_result_exactly_embedded"])
        self.assertEqual(result["previous_witness_sha256"], EXPECTED_ROUND118_WITNESS)
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(subject.permuted_query(query))),
                         subject.canonical_bytes(result))
        external = self.audit["external_examples"]
        self.assertEqual(external["counts"], {"external_example_count": 14,
            "semantic_field_check_count": 84, "permutation_check_count": 14})

    def test_10_standard_query_and_dual_cli_identities(self):
        result = subject.analyze_target(subject.sample_query())
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(len(raw), 57702)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample = subject.canonical_bytes(subject.sample_query()) + b"\n"
        self.assertEqual(len(sample), 680)
        self.assertEqual(hashlib.sha256(sample).hexdigest(), EXPECTED_SAMPLE)
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=str(ROOT / "src"))
        scripts = [ROOT / "src/typeb/transport/branch01_zero_residual_allocation_normal_fan.py",
                   ROOT / "测试/只读分支01第119轮零残差分配法扇验证.py"]
        for script in scripts:
            completed = subprocess.run([sys.executable, "-B", str(script), "--analyze", "-"],
                cwd=ROOT, env=env, input=sample, capture_output=True, timeout=60)
            self.assertEqual(completed.returncode, 0)
            self.assertEqual(completed.stdout, raw)
            self.assertEqual(completed.stderr, b"")
            generated = subprocess.run([sys.executable, "-B", str(script), "--sample"],
                cwd=ROOT, env=env, capture_output=True, timeout=60)
            self.assertEqual(generated.returncode, 0)
            self.assertEqual(generated.stdout, sample)
            self.assertEqual(generated.stderr, b"")

    def test_11_invalid_inputs_failures_and_no_overclaim(self):
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], 156)
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertFalse(invalid["legacy_round118_schema_accepted_by_round119"])
        self.assertTrue(invalid["negative_and_zero_objective_weights_accepted"])
        self.assertEqual(len(invalid["accepted_objective_weight_syntax"]), 6)
        failures = self.audit["failure_classification_audit"]
        self.assertEqual(failures["counts"], {"preserved_category_count": 8,
            "refined_category_count": 12, "forbidden_step_count": 20})
        boundaries = self.audit["boundaries"]
        self.assertTrue(boundaries["all_exact_nonempty_fiber_linear_objectives_classified"])
        self.assertTrue(boundaries["normal_fan_completeness_and_relative_interior_partition_proved"])
        self.assertTrue(boundaries["round118_result_exactly_embedded"])
        self.assertFalse(boundaries["normal_fan_claimed_pointed_or_essentialized"])
        self.assertFalse(boundaries["equal_time_dual_mu_universally_fixed_to_zero"])
        self.assertFalse(boundaries["empty_face_assigned_normal_cone"])
        self.assertFalse(boundaries["symbolic_conditional_count_equated_with_active_count"])
        self.assertFalse(boundaries["symbolic_boundary_numerically_decided"])
        self.assertTrue(boundaries["round119_formal_objects_created"])
        self.assertFalse(boundaries["round120_formal_objects_created"])
        self.assertFalse(boundaries["dual_route_closure_interpreted_as_complete_mathematical_correctness"])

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
