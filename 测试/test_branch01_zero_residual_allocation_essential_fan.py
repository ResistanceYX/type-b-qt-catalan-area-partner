"""Focused round-120 essential-fan and support-function tests; never invoke a witness writer."""
from __future__ import annotations

import hashlib
import importlib.util
import os
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import time
import unittest

from typeb.transport import branch01_zero_residual_allocation_essential_fan as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "f33ad311293cc295348a42d824dccf0dd1143a8a271c4b82e9ab3a520089814b"
EXPECTED_AUDIT_BYTES = 95195
EXPECTED_FULL_NEWLINE = "3d198e4b07bc9266fc03b3dff4bd0279a327c12b13ddc9b1b6019c7f9d44ea2d"
EXPECTED_ORDINARY = "d70f505ee0a7d97fccd6e953d764274cc487a4d8b1dcd6b352f99e42550588a8"
EXPECTED_STANDARD_OUTPUT = "eb57070f30f6205770b4a5437a6074fb5836ae94e987e945955ce8f44fa0a228"
EXPECTED_SAMPLE = "89400cd3bf52954b9b3339dbcf3c63543b145c318ffe993ac65b3b58898144fd"
EXPECTED_MAIN = "db383973dc549373ede436ed211b1d73861a36c72f72bed4b97931b1ebdcde2b"
EXPECTED_INDEPENDENT = "1137696d736f6fc30888edbf830ce630626a02006b57c619889ecc98a9999eb6"
EXPECTED_THEOREM = "6c1138a8d3b7598d95ce55cdfd335a6c3744fe948641cdc6d2e6421f89da7a72"
EXPECTED_ROUND119_WITNESS = "eb66e0c990ebc64f49a9fc2a94baf7be08d34d60072b963c717277b4a6a9085e"


def stable_bytes(path):
    for attempt in range(30):
        try:
            raw = Path(path).read_bytes()
            if raw is not None:
                return raw
        except BlockingIOError:
            if attempt == 29:
                raise
        if attempt == 29:
            raise AssertionError(f"unstable read returned no bytes: {path}")
        time.sleep(0.05 * (attempt + 1))
    raise AssertionError("unreachable")


def load_independent():
    path = ROOT / "测试/只读分支01第120轮零残差分配本质法扇验证.py"
    spec = importlib.util.spec_from_file_location("round120_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(stable_bytes(path)).hexdigest()


def certificate(query):
    return subject.analyze_target(query)["zero_residual_allocation_essential_fan"]


def costs(piece):
    return {row["component"]: Fraction(row["cost_exact_rational"])
            for row in piece["barycenter_costs"]}


def with_weights(query, weights):
    return subject._with_weights(query, {name: Fraction(value) for name, value in weights.items()})


def support_at(query, weights):
    result = subject.analyze_target(with_weights(query, weights))
    current = result["zero_residual_allocation_essential_fan"]
    return Fraction(current["support_function"]["current_value_exact_rational"]), result


class Round120ZeroResidualAllocationEssentialFanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.audit = subject.build_audit()
        cls.independent = load_independent()
        cls.independent_audit = cls.independent.build_audit()
        cls.cases = {name: subject.from_previous_query(query)
                     for name, query, _ in subject.previous._optimal_face_cases()}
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
        self.assertEqual(len(ordinary), 95180)
        self.assertEqual(hashlib.sha256(ordinary).hexdigest(), EXPECTED_ORDINARY)
        identities = {
            "src/typeb/transport/branch01_zero_residual_allocation_essential_fan.py": EXPECTED_MAIN,
            "测试/只读分支01第120轮零残差分配本质法扇验证.py": EXPECTED_INDEPENDENT,
            "文档/分支01/定理/横超射线值的零残差成本分配本质法扇与支撑函数.md": EXPECTED_THEOREM,
            "src/typeb/transport/branch01_zero_residual_allocation_normal_fan.py": "85c325e1e30d732e978f3b4aa220cbf6744e67d95cbd7c1aef07b288c0290cb6",
            "测试/只读分支01第119轮零残差分配法扇验证.py": "04ebc0ed46267d32a55dc6bf0b9819a2637a7b54abe038f8f4bbd1ecb23148bb",
            "测试/test_branch01_zero_residual_allocation_normal_fan.py": "4f7847204b29d03a34000a6c97c4ad8b295e68190e56328c6f79300eb5f2ef38",
            "文档/分支01/定理/横超射线值的零残差成本分配最优面与法扇.md": "34d90de8b0ebf7199cbd3c5f3573ee2825a48035b253540ca622f308668c6c94",
            "思维过程/分支01/第119轮-2026-12-17.md": "e57787fb1b4da79f8df685176d0cba0e268d5d0bdfa5812b8cfd426153bfc38c",
            "见证/运输/branch01-zero-residual-allocation-normal-fan.json": EXPECTED_ROUND119_WITNESS,
            "src/typeb/transport/branch01_zero_residual_allocation_face_lattice.py": "0987d4757a62c81cba401f39fcdd2f897e7a881c72ef53bd5d7bfc7e466c866d",
            "测试/只读分支01第118轮零残差分配面格验证.py": "7e237e87f95bb2d448457403543d6af00a385ede67cf142524c2308ade8bb3cb",
            "思维过程/分支01/第118轮-2026-12-17.md": "f0cf294854eabd231cdd57badfd76821e50c5c2bd54b8e794bc033fe1f8b4f45",
            "测试/test_第120轮.py": "cc49517d3864ddc2927cb1c6af1fd943137121e6625cb23257b8fcc2e73b3523",
            "思维过程/第120轮-2026-12-04.md": "fed00439d6dd506cda2565aa3193a9ac0bdea2df913d852101023fdc50d5daf3",
            "README.md": "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6",
        }
        for relative, expected in identities.items():
            self.assertEqual(file_sha256(ROOT / relative), expected, relative)
        source = stable_bytes(ROOT / "测试/只读分支01第120轮零残差分配本质法扇验证.py").decode()
        for forbidden in ("from typeb", "import typeb", "def write_witness", "--write-witness", '.open("xb")'):
            self.assertNotIn(forbidden, source)
        self.assertFalse((ROOT / ".git").exists())

    def test_02_complete_regions_and_standard_essential_fan(self):
        section = self.audit["essential_region_audit"]
        self.assertEqual(section["counts"], {"case_count": 14, "empty_case_count": 2,
            "symbolic_case_count": 3, "permutation_check_count": 14})
        result = subject.analyze_target(subject.sample_query())
        current = result["zero_residual_allocation_essential_fan"]
        fan = current["essential_normal_fan"]
        support = current["support_function"]
        self.assertEqual(current["fiber_affine_dimension"], 1)
        self.assertEqual(current["common_lineality_dimension"], 2)
        self.assertEqual(fan["essential_ambient_dimension"], 1)
        self.assertEqual((fan["essential_cone_count"], fan["chamber_count"], fan["ray_count"]), (3, 2, 2))
        self.assertTrue(fan["essential_fan_complete"])
        self.assertTrue(fan["relative_interiors_partition_quotient_space"])
        self.assertTrue(fan["pointed_after_lineality_quotient"])
        self.assertFalse(fan["pointed_before_essentialization_claimed"])
        self.assertFalse(fan["repeated_time_layers_merged"])
        self.assertEqual({row["vertex_id"] for row in fan["chambers"]}, {"single:middle", "pair:fast,slow"})
        pieces = {tuple(row["face_support"]): costs(row) for row in support["pieces"]}
        self.assertEqual(pieces[("middle",)], {"fast": Fraction(0), "middle": Fraction(2), "slow": Fraction(0)})
        self.assertEqual(pieces[("fast", "slow")], {"fast": Fraction(1, 2), "middle": Fraction(0), "slow": Fraction(3, 2)})
        self.assertEqual(pieces[("fast", "middle", "slow")], {"fast": Fraction(1, 4), "middle": Fraction(1), "slow": Fraction(3, 4)})
        self.assertEqual(support["current_face_id"], 'face:["middle"]')
        self.assertEqual(support["current_value_exact_rational"], "2")
        self.assertEqual(support["current_value_exact_rational"],
            result["round119_normal_fan_result"]["zero_residual_allocation_normal_fan"]["maximization"]["optimal_value_exact_rational"])
        self.assertTrue(result["round119_result_exactly_embedded"])

    def test_03_combinatorial_cones_chambers_rays_and_zero_dimension(self):
        section = self.audit["essential_combinatorial_audit"]
        self.assertEqual(section["counts"], {"strict_interior_case_count": 11,
            "essential_cone_count": 133, "chamber_count": 38, "ray_count": 37,
            "support_piece_count": 133, "permutation_check_count": 11})
        self.assertTrue(section["essential_fan_pointed_complete_and_dimension_checked"])
        rows = {tuple(row["f_vector"]): row for row in section["rows"]}
        point = rows[(1,)]
        self.assertEqual((point["essential_cone_count"], point["chamber_count"], point["ray_count"]), (1, 1, 0))
        square = rows[(4, 4, 1)]
        self.assertEqual((square["essential_cone_count"], square["chamber_count"], square["ray_count"]), (9, 4, 4))
        high = rows[(6, 13, 13, 6, 1)]
        self.assertEqual((high["essential_cone_count"], high["chamber_count"], high["ray_count"]), (39, 6, 6))
        for row in section["rows"]:
            expected = row["f_vector"]
            dimension = row["fiber_dimension"]
            self.assertEqual(row["essential_cone_count"], sum(expected))
            self.assertEqual(row["support_piece_count"], sum(expected))
            self.assertEqual(row["chamber_count"], expected[0])
            self.assertEqual(row["ray_count"], expected[dimension - 1] if dimension else 0)

    def test_04_support_pieces_gradients_and_relative_interior_uniqueness(self):
        query = subject.sample_query()
        result = subject.analyze_target(query)
        current = result["zero_residual_allocation_essential_fan"]
        support = current["support_function"]
        normal = result["round119_normal_fan_result"]["zero_residual_allocation_normal_fan"]["normal_fan"]
        cone_by_face = {row["face_id"]: row for row in normal["normal_cones"]}
        self.assertEqual(len(support["pieces"]), 3)
        for piece in support["pieces"]:
            gradient = costs(piece)
            cone = cone_by_face[piece["face_id"]]
            weights = {row["component"]: row["weight_exact_rational"]
                       for row in cone["relative_interior_objective_witness"]["weights"]}
            value, activated = support_at(query, weights)
            expected = sum((Fraction(weights[name]) * gradient[name] for name in weights), Fraction(0))
            self.assertEqual(value, expected)
            active = activated["zero_residual_allocation_essential_fan"]["support_function"]
            self.assertEqual(active["current_face_id"], piece["face_id"])
            self.assertTrue(piece["valid_on_normal_cone_closure"])
            self.assertTrue(piece["unique_active_face_on_relative_interior"])
            self.assertTrue(piece["barycenter_lies_in_relative_interior_of_face"])
        whole = certificate(self.cases["whole_fiber_dual_tie"])
        self.assertEqual(whole["support_function"]["current_face_id"], 'face:["fast","middle","slow"]')
        self.assertEqual(whole["support_function"]["current_value_exact_rational"], "4")
        active_piece = next(row for row in whole["support_function"]["pieces"]
                            if row["id"] == whole["support_function"]["current_piece_id"])
        self.assertEqual(costs(active_piece), {"fast": Fraction(1, 4), "middle": Fraction(1), "slow": Fraction(3, 4)})
        self.assertFalse(next(row for row in whole["essential_normal_fan"]["essential_cones"]
                              if row["face_id"] == whole["support_function"]["current_face_id"])["is_full_dimensional_chamber"])

    def test_05_support_homogeneity_convexity_and_subgradient(self):
        section = self.audit["support_function_audit"]
        self.assertEqual(section["counts"], {"case_count": 10, "exact_nonempty_case_count": 9,
            "empty_case_count": 1, "homogeneity_check_count": 18, "convexity_check_count": 9,
            "subgradient_check_count": 9, "lineality_covariance_check_count": 9,
            "non_quotient_example_count": 7, "permutation_check_count": 9})
        query = subject.sample_query()
        original = {"fast": Fraction(1), "middle": Fraction(1), "slow": Fraction(0)}
        zero = {name: Fraction(0) for name in original}
        double = {name: 2 * value for name, value in original.items()}
        other = {"fast": Fraction(-2), "middle": Fraction(-1), "slow": Fraction(0)}
        combined = {name: original[name] + other[name] for name in original}
        h_zero, _ = support_at(query, zero)
        h_double, _ = support_at(query, double)
        h_other, _ = support_at(query, other)
        h_combined, _ = support_at(query, combined)
        self.assertEqual(h_zero, 0)
        self.assertEqual(h_double, 4)
        self.assertLessEqual(h_combined, Fraction(2) + h_other)
        current = certificate(query)["support_function"]
        active = next(row for row in current["pieces"] if row["id"] == current["current_piece_id"])
        gradient = costs(active)
        self.assertGreaterEqual(h_other, sum((other[name] * gradient[name] for name in other), Fraction(0)))
        self.assertTrue(current["convex"])
        self.assertTrue(current["positively_homogeneous"])
        self.assertTrue(current["finite_on_all_objective_space"])
        self.assertTrue(current["full_chamber_gradient_is_its_vertex"])
        self.assertFalse(section["support_function_descended_to_quotient"])

    def test_06_lineality_covariance_is_not_quotient_descent(self):
        query = subject.sample_query()
        original = {"fast": Fraction(1), "middle": Fraction(1), "slow": Fraction(0)}
        shift = {"fast": Fraction(-1), "middle": Fraction(1, 2), "slow": Fraction(1)}
        shifted = {name: original[name] + shift[name] for name in original}
        value, _ = support_at(query, original)
        shifted_value, _ = support_at(query, shifted)
        gradients = [
            {"fast": Fraction(0), "middle": Fraction(2), "slow": Fraction(0)},
            {"fast": Fraction(1, 2), "middle": Fraction(0), "slow": Fraction(3, 2)},
            {"fast": Fraction(1, 4), "middle": Fraction(1), "slow": Fraction(3, 4)},
        ]
        for gradient in gradients:
            covariance = sum((shift[name] * gradient[name] for name in shift), Fraction(0))
            self.assertEqual(covariance, 1)
            self.assertEqual(shifted_value, value + covariance)
        self.assertEqual((value, shifted_value), (Fraction(2), Fraction(3)))
        current = certificate(query)
        self.assertFalse(current["support_function"]["descends_to_lineality_quotient_as_ordinary_function"])
        self.assertTrue(current["support_function"]["quotient_descent_requires_additional_affine_normalization"])
        rows = self.audit["support_function_audit"]["rows"]
        standard = next(row for row in rows if row["name"] == "standard_two_distinct_optimal_vertices")
        self.assertEqual(standard["lineality_covariance_exact_rational"], "1")
        self.assertTrue(standard["non_quotient_example"])
        zero = next(row for row in rows if row["name"] == "zero_total_all_objectives")
        self.assertEqual(zero["lineality_covariance_exact_rational"], "0")
        self.assertFalse(zero["non_quotient_example"])

    def test_07_simplex_fastest_zero_total_and_empty_semantics(self):
        fastest = certificate(self.cases["fastest_boundary_forced_weights_arbitrary"])
        self.assertEqual(fastest["support_function"]["current_face_id"], 'face:["c"]')
        self.assertEqual(fastest["support_function"]["current_value_exact_rational"], "4")
        self.assertEqual((fastest["essential_normal_fan"]["essential_cone_count"],
                          fastest["essential_normal_fan"]["chamber_count"],
                          fastest["essential_normal_fan"]["ray_count"]), (3, 2, 2))
        for piece in fastest["support_function"]["pieces"]:
            gradient = costs(piece)
            self.assertEqual((gradient["a"], gradient["d"]), (Fraction(0), Fraction(0)))
        zero = certificate(self.cases["zero_total_all_objectives"])
        self.assertEqual(zero["fiber_affine_dimension"], 0)
        self.assertEqual(zero["essential_normal_fan"]["essential_ambient_dimension"], 0)
        self.assertEqual((zero["essential_normal_fan"]["essential_cone_count"],
                          zero["essential_normal_fan"]["chamber_count"],
                          zero["essential_normal_fan"]["ray_count"]), (1, 1, 0))
        self.assertEqual(zero["support_function"]["current_value_exact_rational"], "0")
        self.assertTrue(zero["essential_normal_fan"]["essential_cones"][0]["is_full_dimensional_chamber"])
        self.assertFalse(zero["essential_normal_fan"]["essential_cones"][0]["is_ray"])
        empty = certificate(self.cases["empty_has_no_optimum"])
        self.assertTrue(empty["fiber_empty"])
        self.assertEqual(empty["essential_normal_fan"]["essential_cone_count"], 0)
        self.assertIsNone(empty["essential_normal_fan"]["pointed_after_lineality_quotient"])
        self.assertIsNone(empty["support_function"]["current_value_exact_rational"])
        self.assertEqual(empty["support_function"]["pieces"], [])
        self.assertFalse(empty["support_function"]["empty_fiber_assigned_minus_infinity_or_zero"])
        triangle_query = next(query for _, query, _, _, _, expected in subject._combinatorial_queries()
                              if expected == [3, 3, 1])
        triangle = certificate(triangle_query)
        self.assertEqual((triangle["essential_normal_fan"]["essential_cone_count"],
                          triangle["essential_normal_fan"]["chamber_count"],
                          triangle["essential_normal_fan"]["ray_count"]), (7, 3, 3))

    def test_08_duplicate_layers_nonsimplex_and_high_dimensional_facets(self):
        queries = list(subject._combinatorial_queries())
        square_query = next(query for _, query, _, _, _, expected in queries if expected == [4, 4, 1])
        square_result = subject.analyze_target(square_query)
        square = square_result["zero_residual_allocation_essential_fan"]
        square_lattice = square_result["round119_normal_fan_result"]["round118_face_lattice_result"]["zero_residual_allocation_face_lattice"]
        self.assertEqual(square_lattice["f_vector"], [4, 4, 1])
        self.assertEqual((square["essential_normal_fan"]["essential_cone_count"],
                          square["essential_normal_fan"]["chamber_count"],
                          square["essential_normal_fan"]["ray_count"]), (9, 4, 4))
        high_query = next(query for _, query, _, _, _, expected in queries if expected == [6, 13, 13, 6, 1])
        high = certificate(high_query)
        fan = high["essential_normal_fan"]
        self.assertEqual(high["fiber_affine_dimension"], 4)
        self.assertEqual(high["common_lineality_dimension"], 2)
        self.assertEqual((fan["essential_cone_count"], fan["chamber_count"], fan["ray_count"]), (39, 6, 6))
        self.assertFalse(fan["repeated_time_layers_merged"])
        for cone in fan["essential_cones"]:
            self.assertEqual(cone["essential_cone_dimension"] + cone["face_affine_dimension"], 4)
            self.assertEqual(cone["is_full_dimensional_chamber"], cone["face_affine_dimension"] == 0)
            self.assertEqual(cone["is_ray"], cone["face_affine_dimension"] == 3)
            self.assertTrue(cone["pointed_after_common_lineality_quotient"])
        self.assertTrue(fan["rays_exactly_facet_normal_cones_for_positive_dimensional_fiber"])
        self.assertFalse(fan["pointed_before_essentialization_claimed"])

    def test_09_symbolic_templates_nested_leaves_and_round119_embedding(self):
        section = self.audit["symbolic_essential_audit"]
        self.assertEqual(section["counts"], {"case_count": 8, "symbolic_case_count": 6,
            "conditional_regime_count": 16, "conditional_chamber_template_count": 27,
            "permutation_check_count": 8})
        three = certificate(self.symbolic["three_levels_three_types"])
        templates = [template for regime in three["conditional_regimes"]
                     for template in regime["conditional_support_function"]["vertex_objective_templates"]]
        pair = next(row for row in templates if row["extreme_point_id"] == "pair:decay,grow")
        affine = pair["normalized_objective_affine_in_inverse_scalar"]
        self.assertEqual(affine["constant_exact_rational"], "-5/2")
        self.assertEqual(affine["inverse_scalar_coefficient_exact_rational"], "9/2")
        self.assertEqual(affine["expression"], "(-5/2)+(9/2)/s")
        self.assertFalse(pair["comparison_with_other_symbolic_vertices_numerically_decided"])
        nested = certificate(self.symbolic["zero_time_nested_three_positive_levels"])
        self.assertEqual(nested["conditional_regime_count"], 5)
        self.assertEqual(nested["conditional_chamber_template_count"], 7)
        self.assertEqual([row["name"] for row in nested["conditional_regimes"]], [
            "below_minimum_positive_time", "fastest_level_boundary",
            "strict_interior/open_interval_1", "strict_interior/open_interval_2",
            "strict_interior/equal_time_level_1"])
        self.assertTrue(nested["conditional_regimes_mutually_exclusive_and_exhaustive"])
        self.assertFalse(nested["conditional_count_equated_with_active_count"])
        for row in nested["conditional_regimes"][2:]:
            self.assertTrue(row["nested_conditional_regime_expanded"])
            self.assertIsNone(row["activation_certified"])
            self.assertEqual(row["outer_activation_condition"], "(2)<s<(7)")
            self.assertTrue(row["conditional_pointed_after_lineality_quotient"])
            self.assertFalse(row["conditional_count_equated_with_active_count"])
            self.assertFalse(row["numeric_inverse_evaluated"])
        embedding = self.audit["round119_exact_embedding_audit"]
        self.assertEqual(embedding["counts"], {"round119_full_result_exact_count": 16,
            "permutation_check_count": 16})
        query = subject.sample_query()
        result = subject.analyze_target(query)
        old = subject.previous.analyze_target(subject.to_previous_query(query))
        self.assertEqual(result["round119_normal_fan_result"], old)
        self.assertEqual(result["previous_witness_sha256"], EXPECTED_ROUND119_WITNESS)
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(subject.permuted_query(query))),
                         subject.canonical_bytes(result))

    def test_10_standard_query_and_dual_cli_identities(self):
        result = subject.analyze_target(subject.sample_query())
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(len(raw), 64776)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample = subject.canonical_bytes(subject.sample_query()) + b"\n"
        self.assertEqual(len(sample), 683)
        self.assertEqual(hashlib.sha256(sample).hexdigest(), EXPECTED_SAMPLE)
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=str(ROOT / "src"))
        scripts = [ROOT / "src/typeb/transport/branch01_zero_residual_allocation_essential_fan.py",
                   ROOT / "测试/只读分支01第120轮零残差分配本质法扇验证.py"]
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

    def test_11_invalid_inputs_failures_finite_semantics_and_no_overclaim(self):
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], 53)
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertFalse(invalid["legacy_round119_schema_accepted_by_round120"])
        self.assertTrue(invalid["negative_and_zero_objective_weights_accepted"])
        self.assertEqual(len(invalid["accepted_objective_weight_syntax"]), 6)
        self.assertNotIn("null_component_costs", {row["name"] for row in invalid["rows"]})
        legal = subject.sample_query()
        legal["component_costs"] = None
        self.assertEqual(subject.analyze_target(legal)["schema"], subject.OUTPUT_SCHEMA)
        failures = self.audit["failure_classification_audit"]
        self.assertEqual(failures["counts"], {"preserved_category_count": 8,
            "refined_category_count": 14, "forbidden_step_count": 22})
        finite = self.audit["finite_target_semantics_audit"]
        self.assertEqual(finite["counts"], {"finite_query_count": 10,
            "semantic_field_check_count": 50, "permutation_check_count": 10})
        external = self.audit["external_examples"]
        self.assertEqual(external["counts"], {"external_example_count": 14,
            "semantic_field_check_count": 84, "permutation_check_count": 14})
        construction = self.audit["construction"]
        self.assertFalse(construction["reads_saved_round120_target"])
        self.assertFalse(construction["solver_used"])
        self.assertFalse(construction["numeric_optimization_used"])
        self.assertFalse(construction["round112_through_round119_write_witness_entry_called"])
        boundaries = self.audit["boundaries"]
        self.assertTrue(boundaries["essential_normal_fan_pointed_and_complete_proved"])
        self.assertTrue(boundaries["essential_dimension_complement_proved"])
        self.assertTrue(boundaries["support_function_lineality_covariance_proved"])
        self.assertFalse(boundaries["support_function_descends_to_lineality_quotient"])
        self.assertFalse(boundaries["original_normal_fan_claimed_pointed"])
        self.assertFalse(boundaries["empty_fiber_assigned_essential_fan_or_support_value"])
        self.assertFalse(boundaries["conditional_counts_equated_with_active_counts"])
        self.assertFalse(boundaries["symbolic_boundary_numerically_decided"])
        self.assertFalse(boundaries["finite_grid_used_as_general_proof"])
        self.assertTrue(boundaries["round120_formal_objects_created"])
        self.assertFalse(boundaries["round121_formal_objects_created"])
        self.assertFalse(boundaries["round066_formal_objects_created"])
        self.assertEqual(boundaries["NO_GIT_METADATA"], "local commit not performed")

    def test_12_saved_witness_exact_if_present(self):
        if not subject.WITNESS.exists():
            self.skipTest("unique witness has not yet been written")
        raw = stable_bytes(subject.WITNESS)
        self.assertEqual(len(raw), EXPECTED_AUDIT_BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_WITNESS)
        self.assertEqual(raw, subject.canonical_bytes(self.audit))
        self.assertEqual(subject.read_witness(), self.audit)
        self.assertEqual(self.independent.read_witness(), self.independent_audit)


if __name__ == "__main__":
    unittest.main()
