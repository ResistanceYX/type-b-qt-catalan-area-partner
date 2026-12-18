"""Focused round-117 allocation-fiber acceptance tests; never invoke a witness writer."""
from __future__ import annotations

import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import unittest

from typeb.transport import branch01_zero_residual_allocation_fiber as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "8873fcc3dd4894fa4735600fbf3a0e6c55942a8e156e3bfc9d96d97e36a9c246"
EXPECTED_AUDIT_BYTES = 78131
EXPECTED_ORDINARY = "a6f10239a1f3e1d29f42c8395a9c366c21349f14b9dd7b665c9188ba132529e6"
EXPECTED_FULL_NEWLINE = "8693e0a200ad94df872468c0c32ef3f5c430039018f2cf3f81ee97635a571ac7"
EXPECTED_STANDARD_OUTPUT = "c774dd9e9fbd72b0bfe87b00b19ba4536d0e5c2a1cd9d908a1a489de32cfd000"
EXPECTED_SAMPLE = "b20248b945691ed318376d0d7ae98b02f8c150542e690cb7756a7b94e19e4a81"
EXPECTED_MAIN = "359f6f6c582e2f11e9c5485ab43f4a655e9f51c9208141d2e4e7ef3b17c6e326"
EXPECTED_INDEPENDENT = "3072b081baf91ac091a95780fd1eb4a729adb5fcd6b36348b8c5c6c306e3cc33"
EXPECTED_THEOREM = "a15463fc1bc6cd695f0fea363b702649363fe5d6d844ca05ba3607040d277604"
EXPECTED_ROUND116_WITNESS = "5c92e4c234ce13067f7f2dfa6236627307c73c265322f7cd0165c6e83e765bed"


def load_independent():
    path = ROOT / "测试/只读分支01第117轮零残差分配纤维验证.py"
    spec = importlib.util.spec_from_file_location("round117_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class Round117ZeroResidualAllocationFiberTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.audit = subject.build_audit()
        cls.independent = load_independent()
        cls.independent_audit = cls.independent.build_audit()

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
            "src/typeb/transport/branch01_zero_residual_allocation_fiber.py": EXPECTED_MAIN,
            "测试/只读分支01第117轮零残差分配纤维验证.py": EXPECTED_INDEPENDENT,
            "文档/分支01/定理/横超射线值的零残差成本分配完整纤维与极点.md": EXPECTED_THEOREM,
            "src/typeb/transport/branch01_independent_time_cost_allocation.py": "1e20aa592988b635e32c8c9104286254b97e5e55b0e48065f54891c61904197b",
            "测试/只读分支01第116轮零残差成本分配验证.py": "7abe9f388dd060167c3509d547008ff1cd21100407c976f54b554323372086a1",
            "测试/test_branch01_independent_time_cost_allocation.py": "fe861d1174279658945d66fb2ed993b3d22f7ef4e53417c3381142215c856c88",
            "文档/分支01/定理/横超射线值的独立时间零残差成本分配与唯一性.md": "d21887e5926da46404bf991f7a45bc87d2990d5ebe86b7876b24e2a0697d1664",
            "思维过程/分支01/第116轮-2026-12-17.md": "3cb0db535d3909e1e322b960a8acaf60d462df1d7ab09afa08c699451e15a0f7",
            "见证/运输/branch01-independent-time-cost-allocation.json": EXPECTED_ROUND116_WITNESS,
            "测试/test_第117轮.py": "257c4988a293ee6651b065392f80b1f5c38959989f0d6da46c25a228a9da0875",
            "思维过程/第117轮-2026-12-03.md": "a6d21e1ed74c8ffcc562ec1d680c60617af711906bff7fcec4ee01c56a102e95",
            "测试/test_第118轮.py": "afa6123bd4c98029dcfc2bdb5e7bc1636c9ca6e8a32f0807db2830992cfa2440",
            "思维过程/第118轮-2026-12-04.md": "079c0c1ece4993754a17939af7135d7dd9cf4adb2ddfff95088490e5580697e9",
        }
        for relative, expected in identities.items():
            self.assertEqual(file_sha256(ROOT / relative), expected)
        source = (ROOT / "测试/只读分支01第117轮零残差分配纤维验证.py").read_text()
        self.assertNotIn("from typeb", source)
        self.assertNotIn("import typeb", source)
        self.assertNotIn("def write_witness", source)
        self.assertNotIn("--write-witness", source)
        self.assertNotIn('.open("xb")', source)

    def test_02_complete_region_dimension_counts(self):
        section = self.audit["fiber_region_dimension_audit"]
        self.assertEqual(section["counts"], {"case_count": 14, "empty_case_count": 2,
            "symbolic_case_count": 3, "permutation_check_count": 14})
        sample = subject.analyze_target(subject.sample_query())["zero_residual_allocation_fiber"]
        self.assertEqual(sample["region"], "strict_interior")
        self.assertEqual(sample["affine_dimension"], 1)
        self.assertEqual(sample["positive_time_component_count"], 3)
        self.assertEqual(sample["extreme_point_count"], 2)
        self.assertTrue(sample["fiber_is_extreme_point_convex_hull"])

    def test_03_empty_boundary_and_zero_cost_semantics(self):
        rows = {row["name"]: row for row in self.audit["fiber_region_dimension_audit"]["rows"]}
        self.assertIsNone(rows["infeasible_multiple_levels"]["dimension"])
        self.assertEqual(rows["infeasible_multiple_levels"]["extreme_point_count"], 0)
        self.assertIsNone(rows["infeasible_single_symbolic_level"]["dimension"])
        self.assertEqual(rows["boundary_duplicate"]["dimension"], 1)
        self.assertEqual(rows["boundary_duplicate"]["extreme_point_count"], 2)
        self.assertEqual(rows["zero_total"]["dimension"], 0)
        query = subject.calibrated_query(subject.constant_specification(("a", "b", "c", "d")),
                                         {"a": 0, "b": 2, "c": 2, "d": 4}, 2)
        fiber = subject.analyze_target(query)["zero_residual_allocation_fiber"]
        self.assertEqual([p["id"] for p in fiber["extreme_points"]], ["boundary:b", "boundary:c"])

    def test_04_both_strict_interior_extreme_classes(self):
        section = self.audit["strict_interior_extreme_point_audit"]
        self.assertEqual(section["counts"], {"strict_interior_case_count": 5,
            "single_component_extreme_count": 4, "cross_time_extreme_count": 9})
        fiber = subject.analyze_target(subject.sample_query())["zero_residual_allocation_fiber"]
        self.assertEqual([point["id"] for point in fiber["extreme_points"]],
                         ["single:middle", "pair:fast,slow"])
        costs = [{row["component"]: row["cost_exact_rational"] for row in point["rows"]}
                 for point in fiber["extreme_points"]]
        self.assertEqual(costs[0], {"fast": "0", "middle": "2", "slow": "0"})
        self.assertEqual(costs[1], {"fast": "1/2", "middle": "0", "slow": "3/2"})
        self.assertTrue(section["support_size_at_most_two_proved"])
        self.assertTrue(section["all_strict_interior_extreme_points_listed"])

    def test_05_duplicate_levels_and_extreme_count_formula(self):
        query = subject.calibrated_query(subject.constant_specification(("a", "b", "c", "d", "e")),
                                         {"a": 1, "b": 1, "c": 2, "d": 3, "e": 3}, 2)
        fiber = subject.analyze_target(query)["zero_residual_allocation_fiber"]
        self.assertEqual(fiber["affine_dimension"], 3)
        self.assertEqual(fiber["extreme_point_count"], 5)
        self.assertEqual(sum(p["kind"] == "single_component_at_scalar_time"
                             for p in fiber["extreme_points"]), 1)
        self.assertEqual(sum(p["kind"] == "two_component_strictly_crossing_scalar_time"
                             for p in fiber["extreme_points"]), 4)
        self.assertEqual(fiber["caratheodory_term_bound"], 4)

    def test_06_standard_full_support_convex_decomposition(self):
        fiber = subject.analyze_target(subject.sample_query())["zero_residual_allocation_fiber"]
        decomposition = fiber["actual_allocation_convex_decomposition"]
        self.assertEqual(decomposition["terms"], [
            {"extreme_point_id": "single:middle", "weight_exact_rational": "1/3"},
            {"extreme_point_id": "pair:fast,slow", "weight_exact_rational": "2/3"}])
        self.assertEqual(decomposition["actual_support"], ["fast", "middle", "slow"])
        self.assertEqual(decomposition["term_count"], 2)
        self.assertFalse(decomposition["solver_used"])
        section = self.audit["convex_decomposition_support_audit"]
        self.assertEqual(section["counts"], {"case_count": 10,
            "certified_decomposition_count": 8, "nonmember_or_undecided_count": 2})
        self.assertIn("c_B=(2/3)c_A+(1/3)c_M", section["standard_identity"])

    def test_07_simplex_decompositions_and_support_scope(self):
        query = subject.calibrated_query(subject.constant_specification(("a", "b", "c")),
            {"a": 2, "b": 2, "c": 2}, 4, {"a": 1, "b": 1, "c": 2})
        fiber = subject.analyze_target(query)["zero_residual_allocation_fiber"]
        self.assertEqual(fiber["region"], "common_positive_simplex")
        self.assertEqual(fiber["affine_dimension"], 2)
        self.assertEqual(fiber["actual_allocation_convex_decomposition"]["terms"], [
            {"extreme_point_id": "simplex:a", "weight_exact_rational": "1/4"},
            {"extreme_point_id": "simplex:b", "weight_exact_rational": "1/4"},
            {"extreme_point_id": "simplex:c", "weight_exact_rational": "1/2"}])
        self.assertIn("every nonempty subset", fiber["support_characterization"])

    def test_08_symbolic_templates_do_not_fake_active_counts(self):
        section = self.audit["symbolic_boundary_audit"]
        self.assertEqual(section["counts"], {"case_count": 6, "general_symbolic_case_count": 5})
        query = subject.calibrated_query((("a", 1, 1, ()), ("b", 1, -1, ()), ("c", 1, 0, ())),
                                         {"a": 1, "b": 3, "c": 5}, 2)
        fiber = subject.analyze_target(query)["zero_residual_allocation_fiber"]
        self.assertEqual(fiber["region"], "strict_interior_symbolic_extreme_templates")
        self.assertEqual(fiber["affine_dimension"], 1)
        self.assertIsNone(fiber["extreme_point_count"])
        self.assertEqual(fiber["extreme_point_template_count"], 4)
        self.assertEqual(fiber["certified_active_extreme_point_count"], 1)
        self.assertFalse(fiber["general_symbolic_inverse_numerically_evaluated"])
        zero = subject.calibrated_query((("a", 1, 1, ()), ("b", 1, -1, ()), ("c", 1, 0, ())),
                                        {"a": 0, "b": 2, "c": 5}, 2)
        conditional = subject.analyze_target(zero)["zero_residual_allocation_fiber"]
        self.assertEqual(len(conditional["conditional_regimes"]), 3)
        self.assertIsNone(conditional["affine_dimension"])

    def test_09_round116_full_result_embedding_and_external_permutations(self):
        section = self.audit["round116_exact_embedding_audit"]
        self.assertEqual(section["counts"], {"round116_full_result_exact_count": 16,
            "permutation_check_count": 16})
        query = subject.sample_query()
        result = subject.analyze_target(query)
        old = subject.previous.analyze_target(subject.to_previous_query(query))
        self.assertEqual(result["round116_cost_allocated_result"], old)
        self.assertTrue(result["round116_result_exactly_embedded"])
        self.assertEqual(result["previous_witness_sha256"], EXPECTED_ROUND116_WITNESS)
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(subject.permuted_query(query))),
                         subject.canonical_bytes(result))
        external = self.audit["external_examples"]
        self.assertEqual(external["counts"], {"external_example_count": 12,
            "permutation_check_count": 12, "semantic_field_check_count": 108})

    def test_10_standard_query_cli_and_sample_identities(self):
        result = subject.analyze_target(subject.sample_query())
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(len(raw), 43150)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample = subject.canonical_bytes(subject.sample_query()) + b"\n"
        self.assertEqual(len(sample), 555)
        self.assertEqual(hashlib.sha256(sample).hexdigest(), EXPECTED_SAMPLE)
        command = [sys.executable, "-B",
                   str(ROOT / "src/typeb/transport/branch01_zero_residual_allocation_fiber.py"),
                   "--analyze", "-"]
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=str(ROOT / "src"))
        completed = subprocess.run(command, cwd=ROOT, env=env, input=sample, capture_output=True)
        self.assertEqual(completed.returncode, 0)
        self.assertEqual(completed.stdout, raw)
        self.assertEqual(completed.stderr, b"")

    def test_11_invalid_inputs_failures_and_no_overclaim(self):
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], 132)
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertFalse(invalid["legacy_round116_schema_accepted_by_round117"])
        failures = self.audit["failure_classification_audit"]
        self.assertEqual(failures["counts"], {"preserved_category_count": 8,
            "refined_category_count": 10, "forbidden_step_count": 16})
        boundaries = self.audit["boundaries"]
        self.assertTrue(boundaries["complete_zero_residual_fiber_region_classification_proved"])
        self.assertTrue(boundaries["strict_interior_extreme_point_completeness_proved"])
        self.assertTrue(boundaries["single_component_scalar_time_extreme_points_included"])
        self.assertFalse(boundaries["all_fiber_points_claimed_to_be_two_term_allocations"])
        self.assertFalse(boundaries["empty_fiber_assigned_dimension_or_uniqueness_boolean"])
        self.assertFalse(boundaries["symbolic_template_count_equated_with_active_count"])
        self.assertFalse(boundaries["round118_formal_objects_created"])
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
