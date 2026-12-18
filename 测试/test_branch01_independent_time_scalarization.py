"""Focused round-115 independent-time acceptance tests; never invoke a witness writer."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import unittest

from typeb.transport import branch01_independent_time_scalarization as subject

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_WITNESS = "d81c57386b09eb3f40c5e336597696eaef9b53af5a2f8d19430468126146de9c"
EXPECTED_AUDIT_BYTES = 288987
EXPECTED_ORDINARY = "cdd87ecbe93cf4ed0a6ae96d3e2f00d43b1bcf9b304eee87a96d994afbe21811"
EXPECTED_FULL_NEWLINE = "c9c546720f3672becdb180051e49d38115e64687254ca8621da9ea4855f38c12"
EXPECTED_STANDARD_OUTPUT = "3cdd7417dcb67cfb57f0334748e3714a2f07e6621ab4cb2e5383626748871fc2"
EXPECTED_SAMPLE = "d7527edba98d22f40dbf5f5f8d3d45c585cf90e4ad8f497664be1ae533864905"
EXPECTED_MAIN = "0890126747a2d293dd8c5247a241001b7f457054c8815db6f341d38430ce39fe"
EXPECTED_INDEPENDENT = "f59a35f46f4460f7a56e41c62167b2e59c7e3a24275ec67a7c727f4a751c335c"
EXPECTED_THEOREM = "949b93b2650a0061f81518307040fd40793f57abdcda8dcaebd5ee0890b4269c"
EXPECTED_ROUND114_WITNESS = "e19aa424ebda1a212a3326bb17880b6ed9c480ed1d5a7d534df83018b81a9f7a"


def load_independent():
    path = ROOT / "测试/只读分支01第115轮独立时间标量化与恢复转移验证.py"
    spec = importlib.util.spec_from_file_location("round115_test_independent", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def file_sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def normalized(specification):
    query = subject.make_query(components=specification)
    components, _, _, _, _, _ = subject.normalize_query(query)
    return components


class Round115IndependentTimeScalarizationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.audit = subject.build_audit()
        cls.independent = load_independent()
        cls.independent_audit = cls.independent.build_audit()

    def test_01_dual_full_audit_and_frozen_source_identities(self):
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
        identities = {
            "src/typeb/transport/branch01_independent_time_scalarization.py": EXPECTED_MAIN,
            "测试/只读分支01第115轮独立时间标量化与恢复转移验证.py": EXPECTED_INDEPENDENT,
            "文档/分支01/定理/横超射线值的独立时间共同标量化与全实阶恢复转移.md": EXPECTED_THEOREM,
            "src/typeb/transport/branch01_all_real_order_terminal_growth.py": "bb1d6387b3466ef7d8917a4b7fc7914658586edd0f0dc9a63e184820ac2c7862",
            "测试/只读分支01第114轮全实阶终端增长与支配验证.py": "f956ec60c353e9d6002de09c456129b490f4a91a58312f0d506d6294619ceeb4",
            "测试/test_branch01_all_real_order_terminal_growth.py": "976c01a9058cbdab1b80a8258b1d521d29fdda36a607e1f97fa751ce40e1ccbc",
            "文档/分支01/定理/横超射线值的全实阶终端增长统一直线支配与恢复.md": "0f7a5962fd776537b251bce0ead1b83ece5f604a749d752adea6a5efea90c5cb",
            "思维过程/分支01/第114轮-2026-12-17.md": "ac2b2159b4e77b3a29a8dae3aa6de5cfe28034747585275a7cb24eae1228e5f7",
            "见证/运输/branch01-all-real-order-terminal-growth.json": EXPECTED_ROUND114_WITNESS,
            "测试/test_第115轮.py": "4c61ecf4b270d33438685ef5eef2c8b5aa96eb462bd84520bb79e0fe3b9121e0",
            "思维过程/第115轮-2026-12-03.md": "de4a71509fc4cd8877bea32c2c70f619ce4a3261ee363498109268a7baaf429c",
        }
        for relative, expected in identities.items():
            self.assertEqual(file_sha256(ROOT / relative), expected)
        source = (ROOT / "测试/只读分支01第115轮独立时间标量化与恢复转移验证.py").read_text()
        self.assertNotIn("from typeb", source)
        self.assertNotIn("import typeb", source)
        self.assertNotIn("def write_witness", source)
        self.assertNotIn("--write-witness", source)

    def test_02_envelope_properties_and_eight_scalarization_samples(self):
        section = self.audit["independent_time_scalarization_audit"]
        self.assertEqual(section["counts"], {"scalarization_sample_count": 8})
        self.assertEqual([row["status"] for row in section["rows"]], [
            "common_time_direct", "exact_weighted_mean", "exact_weighted_mean",
            "exact_weighted_mean", "symbolic_inverse", "symbolic_inverse",
            "common_time_direct", "exact_weighted_mean"])
        sample = subject.analyze_target(subject.sample_query())
        certificate = sample["canonical_common_time"]
        self.assertIn("continuous strictly increasing and unbounded", certificate["existence"])
        self.assertIn("strict increase", certificate["uniqueness"])
        self.assertIn("finitely many affine lines", certificate["continuity_proof"])
        self.assertIn("q_k_v>0", certificate["strict_increase_proof"])
        self.assertIn("only finitely many", certificate["unbounded_proof"])
        self.assertFalse(certificate["numeric_inverse_or_root_finding_used"])

    def test_03_exact_weighted_mean_and_deep_initial_factors(self):
        two = subject.make_query(components=(("left", 1, 0, ()), ("right", 1, 0, ())),
                                 times={"left": 6, "right": 0})
        result = subject.analyze_target(two)
        self.assertEqual(result["canonical_common_time"]["value"], "3")
        self.assertEqual(result["independent_envelope"]["exact_rational_value"], "8")
        three = subject.make_query(components=(("one", 1, 0, ()), ("two", 2, 0, ()),
                                                ("three", 3, 0, ())),
                                   times={"one": 0, "two": 2, "three": 8})
        self.assertEqual(subject.analyze_target(three)["canonical_common_time"]["value"], "14/3")
        deep = subject.analyze_target(subject.sample_query())["canonical_common_time"]
        weighted = deep["weighted_mean_certificate"]
        self.assertEqual(weighted["Q_0"], "3*log(e+1)^2+1+2")
        self.assertIsNone(weighted["canonical_time_exact_rational"])
        self.assertIn("3*log(e+1)^2", weighted["canonical_time_expression"])
        self.assertFalse(weighted["q_0_equals_amplitude_for_deep_negative_powers_claimed"])
        self.assertEqual(weighted["all_time_ratio_identity"],
                         "R=C/(1+s)=Q_0*C/F exactly for every s>=0")
        fractional = subject.make_query(components=(("negative", 2, "-1/2", ()), ("zero", 3, 0, ())),
                                        times={"negative": "1/2", "zero": "5/2"})
        row = subject.analyze_target(fractional)
        self.assertEqual(row["canonical_common_time"]["value"], "17/10")
        self.assertEqual(row["independent_envelope"]["exact_rational_value"], "27/2")

    def test_04_symbolic_inverse_bounds_and_limit_translation(self):
        query = subject.make_query(components=(("negative", 5, -1, (-1, 2, -3)),
                                                ("positive", 2, 1, (1,))),
                                   times={"negative": 1, "positive": 4})
        result = subject.analyze_target(query)
        certificate = result["canonical_common_time"]
        self.assertEqual(certificate["status"], "symbolic_inverse")
        self.assertIsNone(certificate["value"])
        self.assertEqual(certificate["expression"], "H^(-1)(F)")
        self.assertEqual(certificate["minimum_time_bound"], "1")
        self.assertEqual(certificate["maximum_time_bound"], "4")
        self.assertIn("min_alpha t_alpha<=s<=max_alpha t_alpha", certificate["bounds"])
        self.assertIn("max_alpha t_alpha,n->infinity", certificate["infinity_equivalence"])
        self.assertFalse(result["general_symbolic_inverse_numerically_evaluated"])
        self.assertEqual(result["candidate_modulus_value"]["kind"], "symbolic_exact")
        self.assertFalse(result["numeric_root_finding_used"])

    def test_05_scalarized_recovery_and_candidate_uniqueness(self):
        section = self.audit["scalarized_recovery_and_transfer_audit"]
        self.assertEqual(section["counts"], {"recovery_family_count": 4, "calibrated_count": 4,
            "wrong_parameter_count": 18, "three_phase_check_count": 12,
            "all_time_ratio_check_count": 2})
        self.assertTrue(section["arbitrary_sequence_zero_limit_iff_transferred"])
        self.assertTrue(section["three_phase_equivalence_transferred"])
        self.assertTrue(section["candidate_uniqueness_necessity_uses_common_time_diagonal"])
        for row in section["wrong_parameter_rows"]:
            lift = row["independent_time_diagonal_lift"]
            self.assertFalse(lift["new_separation_family_needed"])
            self.assertFalse(lift["numeric_inverse_used"])
            self.assertIn("F_n=H(s_n)", lift["identity"])
        components = normalized((("negative", 2, -1, (-1, -2)),))
        good = subject.previous.calibration_certificate(components, 1, ())
        self.assertTrue(good["is_universal_zero_limit_certificate"])
        bad = subject.previous.calibration_certificate(components, 1, (-1, -2))
        self.assertFalse(bad["is_universal_zero_limit_certificate"])

    def test_06_fixed_cost_residual_is_not_universal_sync(self):
        section = self.audit["fixed_cost_and_universal_sync_audit"]
        self.assertEqual(section["counts"], {"synchronization_case_count": 8,
            "fixed_exact_yes_count": 4, "fixed_exact_no_count": 3,
            "cost_unspecified_count": 1, "universal_exact_yes_count": 2})
        rows = {row["name"]: row for row in section["rows"]}
        self.assertTrue(rows["zero_residual_noncommon"]["fixed_exact"])
        self.assertFalse(rows["zero_residual_noncommon"]["universal_exact"])
        self.assertTrue(rows["zero_cost_noncommon"]["fixed_exact"])
        self.assertFalse(rows["zero_cost_noncommon"]["universal_exact"])
        self.assertEqual(rows["zero_residual_noncommon"]["residual"], "0")
        self.assertEqual(rows["common_zero_positive_cost"]["residual"], "0")
        self.assertTrue(rows["common_zero_positive_cost"]["fixed_exact"])
        self.assertTrue(rows["common_zero_positive_cost"]["universal_exact"])
        self.assertFalse(section["fixed_cost_yes_implies_universal_all_cost"])
        self.assertFalse(section["zero_cost_transfer_implies_universal_all_cost"])

    def test_07_raw_time_vector_and_modulus_nonidentifiability(self):
        certificate = subject.nonidentifiability_certificate()
        self.assertEqual(certificate["shared_exact_envelope"], "8")
        self.assertEqual(certificate["shared_canonical_common_time"], "3")
        self.assertEqual(certificate["shared_calibrated_recovery_modulus"], "1/2")
        self.assertEqual(certificate["independent_time_moduli"], ["infinity", "2/3"])
        self.assertFalse(certificate["raw_time_vector_recoverable"])
        self.assertFalse(certificate["raw_time_modulus_recoverable"])
        self.assertFalse(certificate["universal_synchronization_flag_recoverable_from_shared_value_observables"])
        self.assertFalse(certificate["complete_input_vectors_claimed_identical"])
        self.assertFalse(certificate["other_observables_claimed_nonidentifying"])

    def test_08_round114_common_time_six_field_embedding(self):
        section = self.audit["round114_common_time_embedding_audit"]
        self.assertEqual(section["counts"], {"round114_common_time_query_count": 16,
            "exact_field_check_count": 96, "permutation_check_count": 16})
        self.assertEqual(len(section["exact_fields"]), 6)
        specification = (("negative", 1, -1, (-1,)), ("zero", 2, 0, ()),
                         ("positive", 3, 1, (1,)))
        old_query = subject.previous.make_query(components=specification, time=3, cost=2,
                                                cost_exponent=1, candidate_log_powers=())
        query = subject.from_round114_query(old_query)
        result = subject.analyze_target(query)
        old = subject.previous.analyze_target(old_query)
        for key in section["exact_fields"]:
            self.assertEqual(result[key], old[key])
        self.assertEqual(result["canonical_common_time"]["value"], "3")
        self.assertTrue(result["round114_common_time_exact_embedding"])
        self.assertEqual(subject.canonical_bytes(subject.analyze_target(subject.permuted_query(query))),
                         subject.canonical_bytes(result))
        self.assertTrue(section["round102_special_case_not_claimed_as_new"])

    def test_09_finite_target_and_external_permutations(self):
        finite = self.audit["finite_target_semantics_audit"]
        self.assertEqual(finite["counts"], {"finite_query_count": 8,
            "permutation_check_count": 8, "semantic_field_check_count": 56})
        self.assertFalse(finite["finite_query_infers_sequence_limit"])
        self.assertFalse(finite["finite_stage_or_grid_limit_inference_used"])
        external = self.audit["external_examples"]
        self.assertEqual(external["counts"], {"external_example_count": 12,
            "permutation_check_count": 12, "semantic_field_check_count": 84})
        self.assertFalse(external["finite_examples_replace_general_proof"])
        self.assertEqual(self.audit["construction"]["finite_target_audit_separately_named"], True)

    def test_10_standard_query_cli_and_sample_identities(self):
        result = subject.analyze_target(subject.sample_query())
        self.assertEqual(result["canonical_common_time"]["status"], "exact_weighted_mean")
        self.assertIsNone(result["canonical_common_time"]["value"])
        self.assertEqual(result["independent_time_modulus"]["independent_T"], "47/70")
        self.assertEqual(result["independent_time_modulus"]["fixed_actual_cost_exact_transfer"],
                         "iff_Delta_equals_zero")
        self.assertFalse(result["independent_time_modulus"]["universal_all_cost_exact_transfer"])
        raw = subject.canonical_bytes(result) + b"\n"
        self.assertEqual(len(raw), 40077)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_STANDARD_OUTPUT)
        sample = subject.canonical_bytes(subject.sample_query()) + b"\n"
        self.assertEqual(len(sample), 632)
        self.assertEqual(hashlib.sha256(sample).hexdigest(), EXPECTED_SAMPLE)
        command = [sys.executable, "-B",
                   str(ROOT / "src/typeb/transport/branch01_independent_time_scalarization.py"),
                   "--analyze", "-"]
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=str(ROOT / "src"))
        completed = subprocess.run(command, cwd=ROOT, env=env, input=sample, capture_output=True)
        self.assertEqual(completed.returncode, 0)
        self.assertEqual(completed.stdout, raw)
        self.assertEqual(completed.stderr, b"")

    def test_11_invalid_inputs_and_failure_classification(self):
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], 132)
        self.assertTrue(invalid["all_invalid_cases_rejected"])
        self.assertEqual(len(invalid["accepted_order_syntax"]), 6)
        self.assertEqual(len(invalid["accepted_time_syntax"]), 6)
        self.assertFalse(invalid["zero_time_itself_rejected"])
        self.assertTrue(invalid["component_costs_may_be_unspecified"])
        self.assertFalse(invalid["legacy_round114_schema_accepted_by_round115"])
        self.assertTrue(invalid["float_and_decimal_text_rejected"])
        failures = self.audit["failure_classification_audit"]
        self.assertEqual(failures["counts"], {"preserved_category_count": 8,
            "refined_category_count": 8, "forbidden_step_count": 14})
        self.assertIn("numerical root finding for H^(-1)(F)", failures["forbidden_or_failed_steps"])
        self.assertIn("inferring universal all-cost transfer from one fixed-cost zero residual",
                      failures["forbidden_or_failed_steps"])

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
