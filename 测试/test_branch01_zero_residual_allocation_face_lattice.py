"""Focused round-118 face-lattice acceptance tests; never invoke a witness writer."""
from __future__ import annotations

import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import unittest

from typeb.transport import branch01_zero_residual_allocation_face_lattice as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "919b593f4dc4b018feb5aeed6d6c9689055f5b542a6047969c93a2771c8155d5"
EXPECTED_AUDIT_BYTES = 85278
EXPECTED_ORDINARY = "79535668f2c74ed14b5c06db7fe71ed66b7131d5c3a78d56cda5e238b7bc922f"
EXPECTED_FULL_NEWLINE = "694c906d547e4ebc156e18d8041fd1ee354692d86e954b7110c5f400fd3c87f8"
EXPECTED_STANDARD_OUTPUT = "cf0f8912bd95e4fc0578aa55a9ce81187f2bd704eb65edc4bcae64ab7430dc97"
EXPECTED_SAMPLE = "4fa739fc1bd1ecfc71b6d8e550cfcfcfbc9f1a539a03bf4942dcf4e557e2ae7b"
EXPECTED_MAIN = "0987d4757a62c81cba401f39fcdd2f897e7a881c72ef53bd5d7bfc7e466c866d"
EXPECTED_INDEPENDENT = "7e237e87f95bb2d448457403543d6af00a385ede67cf142524c2308ade8bb3cb"
EXPECTED_THEOREM = "0de229e1a45509704cdf7b0d30a5a28ac66d0349cf4a00dc706a18082675f16a"
EXPECTED_ROUND117_WITNESS = "8873fcc3dd4894fa4735600fbf3a0e6c55942a8e156e3bfc9d96d97e36a9c246"


def load_independent():
    path = ROOT / "测试/只读分支01第118轮零残差分配面格验证.py"
    spec = importlib.util.spec_from_file_location("round118_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class Round118ZeroResidualAllocationFaceLatticeTests(unittest.TestCase):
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
            "src/typeb/transport/branch01_zero_residual_allocation_face_lattice.py": EXPECTED_MAIN,
            "测试/只读分支01第118轮零残差分配面格验证.py": EXPECTED_INDEPENDENT,
            "文档/分支01/定理/横超射线值的零残差成本分配面格与f向量.md": EXPECTED_THEOREM,
            "src/typeb/transport/branch01_zero_residual_allocation_fiber.py": "359f6f6c582e2f11e9c5485ab43f4a655e9f51c9208141d2e4e7ef3b17c6e326",
            "测试/只读分支01第117轮零残差分配纤维验证.py": "3072b081baf91ac091a95780fd1eb4a729adb5fcd6b36348b8c5c6c306e3cc33",
            "测试/test_branch01_zero_residual_allocation_fiber.py": "4e3eab4daeaac06526cc84623a9e4054567dded1647b62e86dc1a3b3a142aaf7",
            "文档/分支01/定理/横超射线值的零残差成本分配完整纤维与极点.md": "a15463fc1bc6cd695f0fea363b702649363fe5d6d844ca05ba3607040d277604",
            "思维过程/分支01/第117轮-2026-12-17.md": "8a091b6f6140f76ff72dde04679763a219f77081406c7af023ca5fccbbd8f6fe",
            "见证/运输/branch01-zero-residual-allocation-fiber.json": EXPECTED_ROUND117_WITNESS,
            "测试/test_第118轮.py": "afa6123bd4c98029dcfc2bdb5e7bc1636c9ca6e8a32f0807db2830992cfa2440",
            "思维过程/第118轮-2026-12-04.md": "079c0c1ece4993754a17939af7135d7dd9cf4adb2ddfff95088490e5580697e9",
        }
        for relative, expected in identities.items():
            self.assertEqual(file_sha256(ROOT / relative), expected)
        source = (ROOT / "测试/只读分支01第118轮零残差分配面格验证.py").read_text()
        self.assertNotIn("from typeb", source)
        self.assertNotIn("import typeb", source)
        self.assertNotIn("def write_witness", source)
        self.assertNotIn("--write-witness", source)
        self.assertNotIn('.open("xb")', source)

    def test_02_complete_region_and_f_vector_counts(self):
        section = self.audit["face_region_lattice_audit"]
        self.assertEqual(section["counts"], {"case_count": 14, "empty_case_count": 2,
            "symbolic_case_count": 3, "permutation_check_count": 14})
        lattice = subject.analyze_target(subject.sample_query())["zero_residual_allocation_face_lattice"]
        self.assertEqual(lattice["region"], "strict_interior")
        self.assertEqual(lattice["affine_dimension"], 1)
        self.assertEqual(lattice["f_vector"], [2, 1])
        self.assertEqual(lattice["face_count"], 3)
        self.assertEqual(lattice["face_lattice_element_count_including_empty"], 4)

    def test_03_empty_boundary_and_zero_total_semantics(self):
        rows = {row["name"]: row for row in self.audit["face_region_lattice_audit"]["rows"]}
        self.assertEqual(rows["infeasible_multiple_levels"]["face_count"], 0)
        self.assertEqual(rows["infeasible_multiple_levels"]["f_vector"], [])
        self.assertIsNone(rows["infeasible_multiple_levels"]["dimension"])
        self.assertEqual(rows["boundary_duplicate"]["f_vector"], [2, 1])
        self.assertEqual(rows["zero_total"]["face_count"], 1)
        query = subject.calibrated_query(subject.constant_specification(("a", "b")),
                                         {"a": 0, "b": 3}, 0, {"a": 0, "b": 0})
        lattice = subject.analyze_target(query)["zero_residual_allocation_face_lattice"]
        self.assertEqual(lattice["f_vector"], [1])
        self.assertEqual(lattice["faces"][0]["support"], [])
        self.assertEqual(lattice["face_lattice_isomorphism"], "two-element chain")

    def test_04_all_strict_faces_and_meet_join_audit(self):
        section = self.audit["strict_face_lattice_audit"]
        self.assertEqual(section["counts"], {"strict_interior_case_count": 11,
            "enumerated_nonempty_face_count": 133, "meet_join_pair_check_count": 2755,
            "permutation_check_count": 11})
        self.assertTrue(section["all_faces_are_nonempty_coordinate_support_restrictions"])
        self.assertTrue(section["all_face_extreme_points_are_previous_extreme_points_in_the_face"])
        self.assertFalse(section["all_faces_claimed_to_be_simplices"])

    def test_05_duplicate_levels_and_nonsimplex_faces(self):
        square = subject.analyze_target(subject._combinatorial_query(2, 0, 2))["zero_residual_allocation_face_lattice"]
        self.assertEqual(square["affine_dimension"], 2)
        self.assertEqual(square["f_vector"], [4, 4, 1])
        self.assertEqual(square["face_count"], 9)
        high = subject.analyze_target(subject._combinatorial_query(2, 2, 2))["zero_residual_allocation_face_lattice"]
        self.assertEqual(high["f_vector"], [6, 13, 13, 6, 1])
        self.assertEqual(high["face_count"], 39)
        self.assertFalse(high["repeated_time_layers_merged"])
        self.assertFalse(high["combinatorial_product_is_an_affine_equivalence_claimed"])

    def test_06_standard_face_supports_and_actual_minimal_face(self):
        result = subject.analyze_target(subject.sample_query())
        lattice = result["zero_residual_allocation_face_lattice"]
        vertices = [face for face in lattice["faces"] if face["affine_dimension"] == 0]
        self.assertEqual({tuple(face["support"]) for face in vertices},
                         {("middle",), ("fast", "slow")})
        self.assertEqual({face["extreme_point_count"] for face in vertices}, {1})
        whole = next(face for face in lattice["faces"] if face["is_whole_fiber"])
        self.assertEqual(whole["extreme_point_ids"], ["single:middle", "pair:fast,slow"])
        minimal = lattice["actual_allocation_minimal_face"]
        self.assertEqual(minimal["status"], "exact_minimal_support_face_certified")
        self.assertTrue(minimal["is_whole_fiber"])
        self.assertEqual(minimal["face_id"], lattice["whole_fiber_face_id"])

    def test_07_simplex_lattices_and_covering_rules(self):
        query = subject.calibrated_query(subject.constant_specification(("a", "b", "c")),
            {"a": 2, "b": 2, "c": 2}, 4, {"a": 1, "b": 1, "c": 2})
        lattice = subject.analyze_target(query)["zero_residual_allocation_face_lattice"]
        self.assertEqual(lattice["f_vector"], [3, 3, 1])
        self.assertEqual(lattice["face_count"], 7)
        self.assertEqual(lattice["actual_allocation_minimal_face"]["affine_dimension"], 2)
        for face in lattice["faces"]:
            for covered_id in face["covered_by_face_ids"]:
                covered = next(other for other in lattice["faces"] if other["id"] == covered_id)
                self.assertEqual(covered["affine_dimension"], face["affine_dimension"] + 1)
                self.assertLess(set(face["support"]), set(covered["support"]))
        section = self.audit["f_vector_audit"]
        self.assertEqual(section["counts"], {"strict_parameter_case_count": 11,
            "simplex_parameter_case_count": 4, "euler_check_count": 15})

    def test_08_symbolic_interval_and_equality_regimes(self):
        section = self.audit["symbolic_face_lattice_audit"]
        self.assertEqual(section["counts"], {"case_count": 7, "general_symbolic_case_count": 6,
            "permutation_check_count": 7})
        query = subject.calibrated_query((("a", 1, 1, ()), ("b", 1, -1, ()), ("c", 1, 0, ())),
                                         {"a": 1, "b": 3, "c": 5}, 2)
        lattice = subject.analyze_target(query)["zero_residual_allocation_face_lattice"]
        self.assertEqual(lattice["conditional_regime_count"], 3)
        self.assertIsNone(lattice["f_vector"])
        self.assertEqual([r["activation_condition"] for r in lattice["conditional_regimes"]],
                         ["(1)<s<(3)", "(3)<s<(5)", "s=(3)"])
        self.assertTrue(all(r["f_vector"] == [2, 1] for r in lattice["conditional_regimes"]))
        zero = subject.calibrated_query((("a", 1, 1, ()), ("b", 1, -1, ()), ("c", 1, 0, ())),
                                        {"a": 0, "b": 2, "c": 5}, 2)
        outer = subject.analyze_target(zero)["zero_residual_allocation_face_lattice"]
        self.assertEqual(outer["conditional_regime_count"], 3)
        self.assertIsNone(outer["affine_dimension"])

    def test_09_round117_full_embedding_and_external_permutations(self):
        section = self.audit["round117_exact_embedding_audit"]
        self.assertEqual(section["counts"], {"round117_full_result_exact_count": 16,
            "permutation_check_count": 16})
        query = subject.sample_query()
        result = subject.analyze_target(query)
        old = subject.previous.analyze_target(subject.to_previous_query(query))
        self.assertEqual(result["round117_allocation_fiber_result"], old)
        self.assertTrue(result["round117_result_exactly_embedded"])
        self.assertEqual(result["previous_witness_sha256"], EXPECTED_ROUND117_WITNESS)
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(subject.permuted_query(query))),
                         subject.canonical_bytes(result))
        external = self.audit["external_examples"]
        self.assertEqual(external["counts"], {"external_example_count": 12,
            "permutation_check_count": 12, "semantic_field_check_count": 120})

    def test_10_standard_query_cli_and_sample_identities(self):
        result = subject.analyze_target(subject.sample_query())
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(len(raw), 48612)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample = subject.canonical_bytes(subject.sample_query()) + b"\n"
        self.assertEqual(len(sample), 562)
        self.assertEqual(hashlib.sha256(sample).hexdigest(), EXPECTED_SAMPLE)
        command = [sys.executable, "-B",
                   str(ROOT / "src/typeb/transport/branch01_zero_residual_allocation_face_lattice.py"),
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
        self.assertFalse(invalid["legacy_round117_schema_accepted_by_round118"])
        failures = self.audit["failure_classification_audit"]
        self.assertEqual(failures["counts"], {"preserved_category_count": 8,
            "refined_category_count": 11, "forbidden_step_count": 18})
        boundaries = self.audit["boundaries"]
        self.assertTrue(boundaries["all_nonempty_faces_classified_by_feasible_support"])
        self.assertTrue(boundaries["strict_f_vector_formula_proved"])
        self.assertTrue(boundaries["round117_result_exactly_embedded"])
        self.assertFalse(boundaries["all_faces_claimed_to_be_simplices"])
        self.assertFalse(boundaries["combinatorial_product_claimed_as_affine_equivalence"])
        self.assertFalse(boundaries["face_count_equated_with_extreme_point_count"])
        self.assertFalse(boundaries["round119_formal_objects_created"])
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
