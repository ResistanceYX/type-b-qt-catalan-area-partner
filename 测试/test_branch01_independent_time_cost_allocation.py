"""Focused round-116 cost-allocation acceptance tests; never invoke a witness writer."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import unittest

from typeb.transport import branch01_independent_time_cost_allocation as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "5c92e4c234ce13067f7f2dfa6236627307c73c265322f7cd0165c6e83e765bed"
EXPECTED_AUDIT_BYTES = 75321
EXPECTED_ORDINARY = "e70f2a661b9463fcdf342dc7b7ce2347c9ac7e348770ef81b2879337e7cbc0dc"
EXPECTED_FULL_NEWLINE = "ee4eaa498a399ecdd75bcea0ec96a11f886686d57c956df21fdfd279b3af3a97"
EXPECTED_STANDARD_OUTPUT = "f2b9488c9485b62f4354dc8627c14546caa0dd92da55e7417b4f1a73d254c854"
EXPECTED_SAMPLE = "e8ef774945a016c67a9e712b522039b3592f8dd57ea034d0b857a63faddb2e35"
EXPECTED_MAIN = "1e20aa592988b635e32c8c9104286254b97e5e55b0e48065f54891c61904197b"
EXPECTED_INDEPENDENT = "7abe9f388dd060167c3509d547008ff1cd21100407c976f54b554323372086a1"
EXPECTED_THEOREM = "d21887e5926da46404bf991f7a45bc87d2990d5ebe86b7876b24e2a0697d1664"
EXPECTED_ROUND115_WITNESS = "d81c57386b09eb3f40c5e336597696eaef9b53af5a2f8d19430468126146de9c"


def load_independent():
    path = ROOT / "测试/只读分支01第116轮零残差成本分配验证.py"
    spec = importlib.util.spec_from_file_location("round116_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class Round116IndependentTimeCostAllocationTests(unittest.TestCase):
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
            "src/typeb/transport/branch01_independent_time_cost_allocation.py": EXPECTED_MAIN,
            "测试/只读分支01第116轮零残差成本分配验证.py": EXPECTED_INDEPENDENT,
            "文档/分支01/定理/横超射线值的独立时间零残差成本分配与唯一性.md": EXPECTED_THEOREM,
            "src/typeb/transport/branch01_independent_time_scalarization.py": "0890126747a2d293dd8c5247a241001b7f457054c8815db6f341d38430ce39fe",
            "测试/只读分支01第115轮独立时间标量化与恢复转移验证.py": "f59a35f46f4460f7a56e41c62167b2e59c7e3a24275ec67a7c727f4a751c335c",
            "测试/test_branch01_independent_time_scalarization.py": "20ade52b2773af2fe78eded3da6d7c527ce4d6c87a67cd13c88279d2490bf099",
            "文档/分支01/定理/横超射线值的独立时间共同标量化与全实阶恢复转移.md": "949b93b2650a0061f81518307040fd40793f57abdcda8dcaebd5ee0890b4269c",
            "思维过程/分支01/第115轮-2026-12-17.md": "46616085ce997735aaf1d727631b31ff54cddf509e740a5e11d7fa977b07ac2f",
            "见证/运输/branch01-independent-time-scalarization.json": EXPECTED_ROUND115_WITNESS,
            "测试/test_第116轮.py": "7c097c7ec9f258c41d6878c1af555393dabfd550976c92b227549c710c682b72",
            "思维过程/第116轮-2026-12-03.md": "b21e925c957ad8f03f420fa4af44863491324dd2a6af8de12897083780431b46",
        }
        for relative, expected in identities.items():
            self.assertEqual(file_sha256(ROOT / relative), expected)
        source = (ROOT / "测试/只读分支01第116轮零残差成本分配验证.py").read_text()
        self.assertNotIn("from typeb", source)
        self.assertNotIn("import typeb", source)
        self.assertNotIn("def write_witness", source)
        self.assertNotIn("--write-witness", source)
        self.assertNotIn('.open("xb")', source)

    def test_02_sharp_finite_range_and_existence_counts(self):
        section = self.audit["cost_range_and_existence_audit"]
        self.assertEqual(section["counts"], {"case_count": 12, "existence_yes": 9,
            "existence_no": 2, "existence_symbolic_undecided": 1})
        result = subject.analyze_target(subject.sample_query())
        certificate = result["cost_allocation_realizability"]
        self.assertEqual(certificate["finite_raw_rate_interval"]["lower_T"], "2/3")
        self.assertEqual(certificate["finite_raw_rate_interval"]["upper_T"], "2")
        self.assertTrue(certificate["finite_raw_rate_interval"]["sharp"])
        self.assertEqual(certificate["scalar_time_exact_rational"], "2")
        self.assertTrue(certificate["lossless_allocation_exists"])
        self.assertIn("s>=t_min_positive", certificate["existence_criterion"])

    def test_03_zero_time_obstruction_boundary_and_symbolic_null(self):
        rows = {row["name"]: row for row in self.audit["cost_range_and_existence_audit"]["rows"]}
        self.assertFalse(rows["zero_time_infeasible"]["exists"])
        self.assertEqual(rows["zero_time_infeasible"]["scalar_time"], "5/3")
        self.assertEqual(rows["zero_time_boundary_unique"]["status"], "zero_time_boundary_single_level")
        self.assertTrue(rows["zero_time_boundary_unique"]["unique"])
        self.assertTrue(rows["zero_time_interior_unique"]["unique"])
        self.assertEqual(rows["zero_time_interior_unique"]["scalar_time"], "7/3")
        self.assertIsNone(rows["general_zero_symbolic_undecided"]["exists"])
        self.assertIsNone(rows["general_zero_symbolic_undecided"]["unique"])
        self.assertFalse(rows["general_zero_single_level_infeasible"]["exists"])
        query = subject.calibrated_query((("a", 1, 1, ()), ("b", 1, -1, ()), ("c", 1, 0, ())),
                                         {"a": 0, "b": 2, "c": 5}, 2)
        certificate = subject.analyze_target(query)["cost_allocation_realizability"]
        self.assertIsNone(certificate["lossless_allocation_exists"])
        self.assertIsNotNone(certificate["conditional_allocation"])
        self.assertFalse(certificate["general_symbolic_inverse_numerically_evaluated"])

    def test_04_two_term_exact_and_symbolic_constructions(self):
        exact = subject.analyze_target(subject.calibrated_query(
            subject.constant_specification(("a", "b")), {"a": 1, "b": 3}, 2))
        allocation = exact["cost_allocation_realizability"]["explicit_allocation"]
        self.assertEqual(allocation["kind"], "two_term_interior")
        self.assertEqual({row["component"]: row["cost_exact_rational"] for row in allocation["rows"]},
                         {"a": "1/2", "b": "3/2"})
        self.assertEqual(allocation["sum_identity"], "x_a+x_b=1")
        self.assertEqual(allocation["reciprocal_identity"], "x_a/a+x_b/b=1/s")
        symbolic = subject.analyze_target(subject.calibrated_query(
            (("decay", 1, 1, ()), ("grow", 1, -1, ())), {"decay": 1, "grow": 3}, 2))
        certificate = symbolic["cost_allocation_realizability"]
        self.assertEqual(certificate["status"], "all_positive_symbolic_two_term")
        self.assertTrue(certificate["lossless_allocation_exists"])
        self.assertIsNone(certificate["scalar_time_exact_rational"])
        self.assertFalse(certificate["explicit_allocation"]["exact_rational_costs_certified"])
        self.assertTrue(certificate["explicit_allocation"]["symbolic_formula_certified_without_numeric_inverse"])
        self.assertFalse(certificate["numeric_root_finding_used"])

    def test_05_monotone_full_support_and_deep_initial_factors(self):
        section = self.audit["monotone_full_support_audit"]
        self.assertEqual(section["counts"], {"full_support_case_count": 5,
            "applicable_case_count": 4, "exact_rational_case_count": 3})
        sample = subject.analyze_target(subject.sample_query())["cost_allocation_realizability"]
        full = sample["monotone_full_support_allocation"]
        self.assertEqual({row["component"]: row["cost_exact_rational"] for row in full["rows"]},
                         {"fast": "1/3", "middle": "2/3", "slow": "1"})
        deep = subject.analyze_target(subject.calibrated_query(
            (("deep", 3, -1, (-1, -2)), ("zero", 2, 0, ())),
            {"deep": 2, "zero": 5}, 3))["cost_allocation_realizability"]
        full = deep["monotone_full_support_allocation"]
        self.assertTrue(full["applicable"])
        self.assertFalse(full["exact_rational_costs_certified"])
        self.assertIn("log(e+1)^2", full["Q_0"])
        self.assertTrue(full["deep_H_j_1_factors_preserved"])
        self.assertFalse(full["zero_time_extension_claimed"])

    def test_06_uniqueness_classification(self):
        section = self.audit["explicit_allocation_uniqueness_audit"]
        self.assertEqual(section["counts"], {"allocation_case_count": 8,
            "unique_case_count": 4, "nonunique_case_count": 4})
        self.assertTrue(section["uniqueness_classification_proved_not_brute_forced"])
        rows = {row["name"]: row for row in section["rows"]}
        self.assertTrue(rows["two_component_unique"]["unique"])
        self.assertTrue(rows["zero_interior_unique"]["unique"])
        self.assertFalse(rows["duplicate_boundary_nonunique"]["unique"])
        self.assertFalse(rows["common_positive_nonunique"]["unique"])
        self.assertTrue(rows["zero_total_unique"]["unique"])
        self.assertEqual(rows["zero_interior_unique"]["costs"],
                         {"fast": "16", "middle": "0", "slow": "5"})

    def test_07_cost_nonidentifiability_and_three_distinct_sync_questions(self):
        section = self.audit["cost_allocation_nonidentifiability_audit"]
        self.assertEqual(section["shared_observable_field_count"], 8)
        self.assertEqual(section["fixed_actual_sign_contrast_count"], 2)
        self.assertEqual(len(section["rows"]), 5)
        self.assertEqual(section["shared_observables"]["independent_envelope"]["exact_rational_value"], "9")
        self.assertEqual(section["shared_observables"]["canonical_common_time"]["value"], "2")
        self.assertEqual(section["shared_observables"]["calibrated_modulus_value"]["value"], "2/3")
        self.assertEqual(section["shared_observables"]["independent_T"], "1")
        self.assertFalse(section["cost_vector_recoverable_from_declared_observables"])
        self.assertFalse(section["support_recoverable_from_declared_observables"])
        residuals = {row["name"]: row.get("residual") for row in section["rows"]}
        self.assertEqual(residuals["actual_negative_despite_existence"], "-1/3")
        self.assertEqual(residuals["actual_positive_despite_existence"], "1")
        sample = subject.analyze_target(subject.sample_query())["cost_allocation_realizability"]
        self.assertTrue(sample["actual_allocation"]["lossless"])
        self.assertTrue(sample["existence_does_not_imply_universal_all_cost_transfer"])
        self.assertFalse(sample["common_time"])

    def test_08_round115_full_result_embedding(self):
        section = self.audit["round115_exact_embedding_audit"]
        self.assertEqual(section["counts"], {"round115_full_result_exact_count": 16,
            "permutation_check_count": 16})
        query = subject.sample_query()
        result = subject.analyze_target(query)
        old = subject.previous.analyze_target(subject.to_previous_query(query))
        self.assertEqual(result["round115_scalarized_result"], old)
        self.assertTrue(result["round115_result_exactly_embedded"])
        self.assertEqual(result["previous_witness_sha256"], EXPECTED_ROUND115_WITNESS)
        self.assertFalse(section["round115_result_modified"])
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(subject.permuted_query(query))),
                         subject.canonical_bytes(result))

    def test_09_finite_target_and_external_permutations(self):
        finite = self.audit["finite_target_semantics_audit"]
        self.assertEqual(finite["counts"], {"finite_query_count": 8,
            "permutation_check_count": 8, "semantic_field_check_count": 64})
        self.assertFalse(finite["finite_examples_replace_general_proof"])
        external = self.audit["external_examples"]
        self.assertEqual(external["counts"], {"external_example_count": 12,
            "permutation_check_count": 12, "semantic_field_check_count": 108})
        self.assertFalse(external["finite_examples_replace_general_proof"])
        self.assertTrue(self.audit["construction"]["finite_target_audit_separately_named"])
        self.assertTrue(self.audit["construction"]["candidate_uniqueness_audit_separately_named"])

    def test_10_standard_query_cli_and_sample_identities(self):
        result = subject.analyze_target(subject.sample_query())
        certificate = result["cost_allocation_realizability"]
        self.assertEqual(certificate["status"], "all_positive_exact_two_term")
        self.assertTrue(certificate["actual_allocation"]["lossless"])
        self.assertFalse(certificate["actual_allocation"]["equals_explicit_allocation"])
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(len(raw), 38303)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample = subject.canonical_bytes(subject.sample_query()) + b"\n"
        self.assertEqual(len(sample), 557)
        self.assertEqual(hashlib.sha256(sample).hexdigest(), EXPECTED_SAMPLE)
        command = [sys.executable, "-B",
                   str(ROOT / "src/typeb/transport/branch01_independent_time_cost_allocation.py"),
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
        self.assertEqual(len(invalid["accepted_order_syntax"]), 6)
        self.assertEqual(len(invalid["accepted_time_syntax"]), 6)
        self.assertFalse(invalid["legacy_round115_schema_accepted_by_round116"])
        failures = self.audit["failure_classification_audit"]
        self.assertEqual(failures["counts"], {"preserved_category_count": 8,
            "refined_category_count": 8, "forbidden_step_count": 14})
        boundaries = self.audit["boundaries"]
        self.assertTrue(boundaries["zero_residual_allocation_existence_criterion_proved"])
        self.assertTrue(boundaries["lossless_allocation_uniqueness_classified"])
        self.assertFalse(boundaries["fixed_actual_cost_existential_and_universal_allocations_conflated"])
        self.assertFalse(boundaries["zero_time_full_support_formula_claimed_without_condition"])
        self.assertFalse(boundaries["all_lossless_allocations_claimed_unique"])
        self.assertFalse(boundaries["symbolic_boundary_numerically_decided"])
        self.assertFalse(boundaries["round117_formal_objects_created"])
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
