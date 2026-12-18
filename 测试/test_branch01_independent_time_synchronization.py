from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

sys.dont_write_bytecode = True
from typeb.transport import branch01_independent_time_synchronization as subject

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT.parent
INDEPENDENT_PATH = ROOT / "测试/只读分支01第102轮同步迁移验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的独立时间同步迁移与最小证书.md"
RECORD = ROOT / "思维过程/分支01/第102轮-2026-12-16.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_WITNESS = "a2a053d93055b2bacfa00ef616063f67155df4c1c0f29e62fcf8298be519276f"
EXPECTED_AUDIT_BYTES = 44536
EXPECTED_ORDINARY = "ba2a0d58653c5944749992874ee97da9709361246050b6be18dcf966f3f9569e"
EXPECTED_FULL_NEWLINE = "087c6cee0df2eff109938d7479c10c48cff96af04a0a3a826938bfa5e40beef7"
EXPECTED_CANONICAL_ROWS = "5b6dbcb890a13dbce2783d356a7154b6046e7e2799efa51f1014168a2cc605dc"
EXPECTED_UNIVERSAL_ROWS = "03b642aa3f67f712fd71ebd169385630f99f6011720f35cf95bbafa0fc650455"
EXPECTED_JOINT_ROWS = "70a770cfc0d01ec6fd8852a7bfbdd7b552ed580baf2ac6ef89d1261f55810655"
EXPECTED_FINITE_ROWS = "1d60cc39c8bcf829fb1fed73792987f8f80e035992e38a46e9612f85bb97ae9e"
EXPECTED_COMPATIBILITY_ROWS = "cd0d8127ed1a2713eb457434d14ac4f040972ad547c453edf7d0530f38510d26"
EXPECTED_PREFIX_ROWS = "7bb36941e2f3fc2017d317674ee25f7bd2b59f34345c05975401c3f23281dcc2"
EXPECTED_EXTERNAL_ROWS = "563b152e8cfab8d3d4dfe6426a2d4491d7c8e9957c817c52ff9ecee56610ad3b"
EXPECTED_STANDARD_OUTPUT = "9e2462fd1cd517167d082c79debf62dece26e3cfaada8fc765e7acc007ff2f77"
EXPECTED_EXACT_OUTPUT = "efc730d9266a1e1a869bef9f9723a65dcce0786a83e59bb08bd7eddd8f6d26ff"
ROOT_README = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND101 = {
    "src/typeb/transport/branch01_local_value_shifted_time.py": "0e2edc06b4a65aecd225ed6a131c72e6c5262b6c7efe62dc7aba4b3ee62db22e",
    "测试/只读分支01第101轮局部值平移时间验证.py": "d9216743126c6e4a0b09fd123c0498b349afc6f40f76048cb4625f5459071df1",
    "文档/分支01/定理/横超射线值的局部值模与单位平移时间模.md": "2ac5c7b5f9317a5f965b6b353bb4aaa6c7da94c02e9fe502d52b96c2334743fd",
    "思维过程/分支01/第101轮-2026-12-16.md": "08d8023f9aa322c9a41082fd892cb3719fee5cc6d8da1c8f2a2898ea8e63617c",
    "见证/运输/branch01-local-value-shifted-time.json": subject.PREVIOUS_WITNESS_SHA256,
}
ROUND101_ORIGINAL_TEST = "1d5747aa2d46f4677235c7e3382d124b8e963835c7d13b263e185c09c0692c71"
ROUND101_COMPATIBLE_TEST = "6f27d408ba7252aa88915cfa5f41dfd14b7a897fec3c5ff0631447a7ab2e7972"
ENV = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONPATH": str(ROOT / "src")}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load_independent():
    spec = importlib.util.spec_from_file_location("round102_test_independent", INDEPENDENT_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class IndependentTimeSynchronizationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.audit = subject.build_audit()

    @staticmethod
    def run_cli(script, *args, raw=None):
        completed = subprocess.run([sys.executable, "-B", str(script), *map(str, args)], input=raw,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=ROOT, env=ENV, check=False)
        if completed.returncode:
            raise AssertionError((script, args, completed.returncode, completed.stdout.decode(errors="replace"),
                                  completed.stderr.decode(errors="replace")))
        if completed.stderr:
            raise AssertionError((script, args, completed.stderr.decode(errors="replace")))
        return completed.stdout

    def test_01_theorem_record_and_construction_boundaries(self):
        theorem = THEOREM.read_text(encoding="utf-8")
        for marker in ("B01-T244", "B01-T245", "独立时间同步迁移与最小证书", "全成本普适迁移",
                       "不自动开始第103轮", "NO_GIT_METADATA", "44536字节", "2/15"):
            self.assertIn(marker, theorem)
        record = RECORD.read_text(encoding="utf-8")
        for marker in ("开始分支01第102轮", "不自动开始第103轮", "NO_GIT_METADATA",
                       "专项、唯一见证、登记、限定兼容和最终验收尚未完成", "R=2/15"):
            self.assertIn(marker, record)
        main_source = Path(subject.__file__).read_text(encoding="utf-8")
        independent_source = INDEPENDENT_PATH.read_text(encoding="utf-8")
        ast.parse(main_source)
        ast.parse(independent_source)
        self.assertEqual(main_source.count('WITNESS.open("xb")'), 1)
        self.assertEqual(main_source.count("def write_witness"), 1)
        for forbidden in ("from typeb", "import typeb", "def write_witness", "--write-witness", '.open("xb")'):
            self.assertNotIn(forbidden, independent_source)
        for source in (main_source, independent_source):
            for forbidden in ("scipy", "numpy", "sympy", "nsolve", "root_scalar"):
                self.assertNotIn(forbidden, source)
        self.assertFalse((ROOT / ".git").exists())

    def test_02_strict_input_and_standard_sample_semantics(self):
        result = subject.analyze_input_bytes(subject.canonical_bytes(subject.sample_query()))
        self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
        self.assertEqual(result["claim_ids"], ["B01-T244", "B01-T245"])
        self.assertEqual(result["counts"], {"stage_count": 8, "record_count": 16,
            "common_time_stage_count": 1, "independent_time_stage_count": 7,
            "zero_gap_stage_count": 1, "infinite_time_relative_stage_count": 1,
            "zero_cost_positive_time_record_count": 4, "ambiguous_optimal_cutoff_record_count": 7,
            "exact_optimal_yes_count": 1, "exact_optimal_no_count": 7,
            "positive_cost_record_count": 11, "zero_cost_record_count": 5,
            "local_value_zero_stage_count": 1, "shifted_time_zero_stage_count": 1,
            "powered_local_inequality_check_count": 16, "certified_exact_transfer_stage_count": 1,
            "exact_transfer_yes_stage_count": 3, "exact_transfer_no_stage_count": 3,
            "exact_transfer_undetermined_stage_count": 2, "zero_gap_transfer_stage_count": 1,
            "universal_common_time_stage_count": 1})
        rows = result["stages"]
        self.assertEqual([row["exact_stage_transfer"] for row in rows],
                         ["yes", "yes", "no", "no", "no", "yes", "undetermined", "undetermined"])
        expected = [
            ("3/4", "8", "3/20", "5", "0", "3/32"),
            ("1", "9", "2/13", "13/2", "0", "2/15"),
            ("1", "9", "1/15", "13/2", "-17/195", "2/15"),
            ("1", "9", "1", "13/2", "11/13", "2/15"),
            ("1", "8", "infinity", "5", "infinity", "1/6"),
            ("0", "8", "0", None, "0", "0"),
            ("2", "9", "16/15", None, None, None),
            ("2", "9", "16/15", None, None, None),
        ]
        fields = ("total_gap", "composite_optimal_ray", "time_relative", "canonical_common_time",
                  "synchronization_time_residual", "legacy_common_time_value_modulus")
        self.assertEqual([tuple(row[field] for field in fields) for row in rows], expected)
        self.assertEqual(result["pointwise_lossless_sequence_transfer"], "no")
        self.assertFalse(result["old_limsup_tower_transfer_via_pointwise_lossless_representation"])
        self.assertFalse(result["limsup_only_subsequence_conditions_claimed_necessary"])
        self.assertTrue(all(not row["finite_stage_limit_claimed"] for row in rows))
        self.assertEqual(self.audit["invalid_input_audit"]["invalid_case_count"], 42)
        with self.assertRaises(ValueError):
            subject.analyze_target(subject.previous.sample_query())

    def test_03_canonical_certificate_three_valued_semantics(self):
        exact = subject.analyze_target(subject.exact_noncommon_query())["stages"][0]
        self.assertEqual((exact["total_gap"], exact["composite_optimal_ray"], exact["time_relative"]),
                         ("1", "9", "2/13"))
        self.assertEqual(exact["canonical_common_time"], "13/2")
        self.assertEqual(exact["synchronization_time_residual"], "0")
        self.assertTrue(exact["pointwise_lossless_common_time_representative_exists"])
        missing = subject.analyze_target(subject.missing_certificate_query())["stages"][0]
        self.assertEqual(missing["exact_stage_transfer"], "undetermined")
        self.assertIsNone(missing["pointwise_lossless_common_time_representative_exists"])
        audit = self.audit["canonical_certificate_audit"]
        self.assertEqual(audit["rows_sha256"], EXPECTED_CANONICAL_ROWS)
        self.assertEqual(audit["counts"], {"case_count": 8, "exact_yes_count": 3,
            "exact_no_count": 3, "undetermined_count": 2, "certificate_envelope_check_count": 5,
            "inverse_uniqueness_probe_count": 6})
        self.assertTrue(audit["undetermined_is_not_no"])
        self.assertFalse(audit["finite_rows_replace_general_proof"])

    def test_04_universal_cost_forcing_and_fixed_cost_distinction(self):
        audit = self.audit["universal_cost_forcing_audit"]
        self.assertEqual(audit["rows_sha256"], EXPECTED_UNIVERSAL_ROWS)
        self.assertEqual(audit["counts"], {"unit_basis_probe_count": 6,
            "noncommon_unit_basis_count": 4, "common_unit_basis_count": 2,
            "fixed_cost_nonuniversal_example_count": 2})
        self.assertTrue(audit["fixed_cost_transfer_does_not_imply_universal_transfer"])
        self.assertTrue(audit["zero_gap_transfer_does_not_imply_universal_transfer"])
        self.assertFalse(audit["finite_basis_checks_replace_general_forcing_proof"])
        fixed = subject.analyze_target(subject.exact_noncommon_query())["stages"][0]
        self.assertEqual(fixed["exact_stage_transfer"], "yes")
        self.assertFalse(fixed["universal_all_cost_exact_transfer"])
        zero = subject.analyze_target(subject.zero_gap_query())["stages"][0]
        self.assertEqual(zero["exact_stage_transfer"], "yes")
        self.assertFalse(zero["universal_all_cost_exact_transfer"])

    def test_05_legacy_joint_law_uses_R_not_actual_value_ratio(self):
        audit = self.audit["joint_law_boundary_audit"]
        self.assertEqual(audit["rows_sha256"], EXPECTED_JOINT_ROWS)
        self.assertEqual(audit["counts"], {"joint_triple_count": 3,
            "legacy_R_identity_check_count": 3, "sharp_boundary_check_count": 3,
            "old_joint_law_cross_check_count": 3})
        self.assertEqual([(row["A"], row["R"], row["T"], row["old_joint_law_feasible"])
                          for row in audit["rows"]], [("1", "2/15", "2/13", True),
                          ("1", "2/15", "1/15", False), ("1", "2/15", "1", True)])
        self.assertTrue(all(row["actual_C_over_F"] == "1/9" and row["B_1_A_R"] == "2/13"
                            for row in audit["rows"]))
        self.assertTrue(audit["certificate_failure_is_not_absolute_unrealizability"])
        self.assertFalse(audit["raw_independent_time_joint_law_classified"])

    def test_06_finite_synchronization_census_is_not_general_proof(self):
        finite = self.audit["finite_synchronization_census"]
        self.assertEqual(finite["rows_sha256"], EXPECTED_FINITE_ROWS)
        self.assertEqual(finite["counts"], {"query_count": 92, "common_time_query_count": 80,
            "zero_gap_noncommon_query_count": 12, "record_count": 184,
            "envelope_identity_check_count": 80, "zero_residual_check_count": 92,
            "legacy_R_identity_check_count": 92, "permutation_invariance_check_count": 92,
            "round101_comparison_count": 92, "round101_semantic_field_check_count": 5060})
        self.assertFalse(finite["finite_grid_replaces_inverse_or_migration_proof"])
        self.assertFalse(finite["finite_rows_infer_recovery_or_clock_law"])
        self.assertFalse(finite["automatic_inverse_or_numeric_root_finding_used"])

    def test_07_round101_and_common_time_compatibility(self):
        compatibility = self.audit["previous_independent_time_compatibility_audit"]
        self.assertEqual(compatibility["rows_sha256"], EXPECTED_COMPATIBILITY_ROWS)
        self.assertEqual(compatibility["counts"], {"old_query_count": 6,
            "semantic_field_check_count": 591, "old_schema_rejection_count": 2})
        self.assertFalse(compatibility["old_schema_directly_accepted_by_new_parser"])
        self.assertFalse(compatibility["old_limsup_certificates_silently_reused"])
        self.assertTrue(compatibility["round101_semantics_preserved_and_strictly_extended"])
        old = subject.previous.sample_query()
        new = subject.from_previous_query(old)
        actual, checks = subject._compare_previous_result(new)
        expected = subject.previous.analyze_target(old)
        self.assertEqual(checks, 275)
        for left, right in zip(actual["stages"], expected["stages"]):
            for field in ("total_gap", "composite_optimal_ray", "value_relative", "time_relative",
                          "local_value_sum", "shifted_time_modulus"):
                self.assertEqual(left[field], right[field])

    def test_08_finite_prefix_external_examples_and_boundaries(self):
        prefixes = self.audit["finite_prefix_audit"]
        self.assertEqual(prefixes["rows_sha256"], EXPECTED_PREFIX_ROWS)
        self.assertEqual(prefixes["counts"], {"prefixed_query_count": 11,
                                               "semantic_invariance_check_count": 989})
        self.assertTrue(prefixes["finite_prefix_may_be_prepended_without_changing_tail_limits"])
        self.assertFalse(prefixes["finite_prefix_alone_proves_limit"])
        external = self.audit["external_examples"]
        self.assertEqual(external["rows_sha256"], EXPECTED_EXTERNAL_ROWS)
        self.assertEqual(external["counts"], {"external_example_count": 11,
            "permutation_check_count": 11, "semantic_field_check_count": 230})
        self.assertFalse(external["finite_external_examples_replace_general_proof"])
        boundaries = self.audit["boundaries"]
        for key in ("unique_envelope_equivalent_common_time_exists_for_every_stage",
                    "positive_gap_fixed_cost_exact_transfer_iff_zero_residual_proved",
                    "zero_gap_exact_transfer_without_certificate_proved",
                    "all_stage_zero_residual_suffices_for_pointwise_lossless_old_limsup_tower_transfer",
                    "cost_independent_universal_exact_transfer_iff_common_time_proved",
                    "negative_residual_old_joint_law_counterexample_proved",
                    "positive_residual_distinguished_from_absolute_unrealizability",
                    "missing_or_mismatched_certificate_is_undetermined_not_no"):
            self.assertTrue(boundaries[key], key)
        for key in ("limsup_only_subsequence_synchronization_classified",
                    "zero_residual_claimed_necessary_for_every_limsup_only_migration_form",
                    "arbitrary_independent_time_exact_limsup_triples_classified",
                    "independent_time_joint_regions_projections_or_fibers_classified",
                    "automatic_independent_time_synchronization_performed",
                    "arbitrary_real_exact_inputs_accepted", "arbitrary_real_orders_covered",
                    "infinite_component_families_covered", "finite_stage_list_proves_recovery_limit",
                    "finite_grid_used_as_general_proof", "round066_formal_objects_created",
                    "further_independent_time_projection_tower_authorized"):
            self.assertFalse(boundaries[key], key)


    def test_09_analytic_hashes_invalid_cases_and_construction_flags(self):
        self.assertTrue(all(row["rejected"] for row in self.audit["invalid_input_audit"]["rows"]))
        self.assertEqual(self.audit["invalid_input_audit"]["invalid_case_count"], 42)
        construction = self.audit["construction"]
        self.assertFalse(construction["reads_saved_round102_target"])
        self.assertFalse(construction["solver_used"])
        self.assertFalse(construction["automatic_common_time_inverse_performed"])
        self.assertFalse(construction["numeric_root_finding_used"])
        self.assertFalse(construction["finite_samples_used_as_general_limit_proof"])
        self.assertFalse(construction["finite_stages_used_to_infer_recovery_or_clock_law"])
        for key in ("canonical_certificate_audit_separately_named",
                    "universal_cost_forcing_audit_separately_named", "joint_law_boundary_audit_separately_named",
                    "finite_synchronization_census_separately_named",
                    "previous_independent_time_compatibility_audit_separately_named",
                    "finite_prefix_audit_separately_named",
                    "external_examples_and_invalid_input_audit_separately_named"):
            self.assertTrue(construction[key], key)
        self.assertEqual(construction["round101_claims_used_as_direct_predecessor"], ["B01-T242", "B01-T243"])
        self.assertEqual(construction["round093_exact_joint_law_used"], ["B01-T226", "B01-T227"])

    def test_10_independent_full_audit_byte_equality(self):
        independent = load_independent()
        other = independent.build_audit()
        self.assertEqual(independent.canonical_bytes(other), subject.canonical_bytes(self.audit))
        self.assertEqual(independent.canonical_bytes(independent.audit_payload(other)),
                         subject.canonical_bytes(subject.audit_payload(self.audit)))
        self.assertEqual(self.audit["status"], "PASS")
        self.assertEqual(self.audit["violation_count"], 0)
        self.assertEqual(len(subject.canonical_bytes(self.audit)), EXPECTED_AUDIT_BYTES)
        self.assertEqual(sha(subject.canonical_bytes(self.audit)), EXPECTED_WITNESS)
        self.assertEqual(len(subject.canonical_bytes(subject.audit_payload(self.audit)) + b"\n"), 44521)
        self.assertEqual(sha(subject.canonical_bytes(subject.audit_payload(self.audit)) + b"\n"), EXPECTED_ORDINARY)
        self.assertEqual(sha(subject.canonical_bytes(self.audit) + b"\n"), EXPECTED_FULL_NEWLINE)
        print("FULL_AUDIT_EQUAL", independent.canonical_bytes(other) == subject.canonical_bytes(self.audit))

    def test_11_external_routes_unique_witness_and_read_only_replay(self):
        for query, expected_hash, expected_size in (
                (subject.sample_query(), EXPECTED_STANDARD_OUTPUT, 20148),
                (subject.exact_noncommon_query(), EXPECTED_EXACT_OUTPUT, 4558)):
            raw = subject.canonical_bytes(query)
            expected = subject.canonical_bytes(subject.analyze_input_bytes(raw)) + b"\n"
            with tempfile.TemporaryDirectory(prefix="round102-test-") as folder:
                path = Path(folder) / "input.json"
                path.write_bytes(raw)
                outputs = [self.run_cli(Path(subject.__file__), "--analyze", path),
                           self.run_cli(INDEPENDENT_PATH, "--analyze", path),
                           self.run_cli(Path(subject.__file__), "--analyze", "-", raw=raw),
                           self.run_cli(INDEPENDENT_PATH, "--analyze", "-", raw=raw)]
            self.assertEqual(len(set(outputs)), 1)
            self.assertEqual(outputs[0], expected)
            self.assertEqual(len(outputs[0]), expected_size)
            self.assertEqual(sha(outputs[0]), expected_hash)
        if not subject.WITNESS.exists():
            self.skipTest("unique round-102 witness has not yet been created")
        saved = subject.read_witness()
        independent = load_independent()
        self.assertEqual(subject.canonical_bytes(saved), subject.canonical_bytes(self.audit))
        self.assertEqual(sha(subject.canonical_bytes(saved)), EXPECTED_WITNESS)
        replay_expected = subject.canonical_bytes(subject.audit_payload(saved)) + b"\n"
        replays = [self.run_cli(Path(subject.__file__), "--verify"), self.run_cli(INDEPENDENT_PATH, "--verify"),
                   self.run_cli(Path(subject.__file__), "--replay-read-only"),
                   self.run_cli(INDEPENDENT_PATH, "--replay-read-only")]
        self.assertTrue(all(output == replay_expected for output in replays))
        self.assertEqual(independent.read_witness(), saved)

    def test_12_registry_round101_frozen_and_static_boundaries(self):
        for relative, expected in ROUND101.items():
            self.assertEqual(sha((ROOT / relative).read_bytes()), expected, relative)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        claims, snapshot = registry["claims"], registry["snapshot"]
        self.assertIn(snapshot["through_round"], (101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120))
        previous_test_sha = sha((ROOT / "测试/test_branch01_local_value_shifted_time.py").read_bytes())
        if snapshot["through_round"] == 101:
            self.assertEqual(snapshot["claim_count"], len(claims), 243)
            self.assertEqual(len(snapshot), 591)
            self.assertNotIn("round102_direct_predecessor_round", snapshot)
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 100)
            self.assertEqual(previous_test_sha, ROUND101_ORIGINAL_TEST)
        elif snapshot["through_round"] == 102:
            self.assertEqual(snapshot["claim_count"], len(claims), 245)
            self.assertEqual(len(snapshot), 607)
            self.assertEqual(snapshot["round102_direct_predecessor_round"], 101)
            self.assertEqual([row["id"] for row in claims], [f"B01-T{i:03d}" for i in range(1, 246)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 101)
            self.assertIsNotNone(ROUND101_COMPATIBLE_TEST)
            self.assertEqual(previous_test_sha, ROUND101_COMPATIBLE_TEST)
            self.assertTrue(snapshot["positive_gap_fixed_cost_exact_transfer_iff_zero_residual_proved"])
            self.assertTrue(snapshot["cost_independent_universal_exact_transfer_iff_common_time_proved"])
            self.assertFalse(snapshot["independent_time_synchronization_exact_limsup_triples_classified"])
            self.assertFalse(snapshot["further_independent_time_projection_tower_authorized"])
            for claim_id in ("B01-T244", "B01-T245"):
                row = claims[int(claim_id[-3:]) - 1]
                self.assertEqual(row["id"], claim_id)
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-independent-time-synchronization.json",
                    "sha256": EXPECTED_WITNESS}])
        elif snapshot["through_round"] == 103:
            self.assertEqual(snapshot["claim_count"], len(claims), 247)
            self.assertEqual(len(snapshot), 623)
            self.assertEqual(snapshot["round103_direct_predecessor_round"], 102)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 248)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 102)
            self.assertTrue(snapshot["all_positive_real_orders_covered_by_theorem"])
            self.assertTrue(snapshot["real_order_subunit_old_D_lower_bound_counterexample_proved"])
            self.assertFalse(snapshot["real_order_arbitrary_real_order_syntax_accepted"])
            self.assertFalse(snapshot["real_order_independent_component_times_covered"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-real-order-recovery.json",
                    "sha256": "97c464d04aea85389ace26369d3cf7fc103334d3950135059c83b5682520b022",
                }])
        elif snapshot["through_round"] == 104:
            self.assertEqual(snapshot["claim_count"], len(claims), 249)
            self.assertEqual(len(snapshot), 640)
            self.assertEqual(snapshot["round104_direct_predecessor_round"], 103)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 250)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 103)
            self.assertTrue(snapshot["mixed_order_global_sandwich_proved"])
            self.assertTrue(snapshot["mixed_order_adaptive_dual_rate_spectrum_proved"])
            self.assertFalse(snapshot["mixed_order_nonextreme_orders_enter_leading_constants"])
            self.assertFalse(snapshot["general_positive_rational_order_exact_cutoff_evaluator_implemented"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-mixed-real-order-classification.json",
                    "sha256": "a1d89be6a60e36afd0fa06c0e1c28afa3cd584863782af1e378c019c3453d871",
                }])
        elif snapshot["through_round"] == 105:
            self.assertEqual(snapshot["claim_count"], len(claims), 251)
            self.assertEqual(len(snapshot), 658)
            self.assertEqual(snapshot["round105_direct_predecessor_round"], 104)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 252)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 104)
            self.assertTrue(snapshot["log_algebraic_tail_product_closure_proved"])
            self.assertTrue(snapshot["log_algebraic_envelope_asymptotic_proved"])
            self.assertTrue(snapshot["log_recovery_modulus_zero_limit_criterion_proved"])
            self.assertTrue(snapshot["bounded_cost_old_modulus_equivalence_restored"])
            self.assertTrue(snapshot["unbounded_cost_old_modulus_counterexample_proved"])
            self.assertFalse(snapshot["log_algebraic_tail_arbitrary_sum_closure"])
            self.assertFalse(snapshot["generic_log_tail_exact_fold_evaluator_implemented"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-log-algebraic-tail-foundation.json",
                    "sha256": "c5508ef278d175a369b3e0a065083803d2f57760515d39b770d96e595124e4f3",
                }])
        elif snapshot["through_round"] == 106:
            self.assertEqual(snapshot["claim_count"], len(claims), 253)
            self.assertEqual(len(snapshot), 676)
            self.assertEqual(snapshot["round106_direct_predecessor_round"], 105)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 254)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 105)
            self.assertTrue(snapshot["log_tail_limsup_constant_transfer_proved"])
            self.assertTrue(snapshot["log_tail_arbitrary_sequence_phase_equivalence_proved"])
            self.assertTrue(snapshot["log_tail_candidate_two_exponent_uniqueness_proved"])
            self.assertTrue(snapshot["log_tail_lower_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["log_tail_upper_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["log_tail_old_algebraic_exact_embedding_preserved"])
            self.assertTrue(snapshot["log_tail_old_modulus_positive_log_failure_proved"])
            self.assertFalse(snapshot["log_tail_finite_query_limit_inference_used"])
            self.assertFalse(snapshot["log_tail_bounded_time_constant_transfer_claimed"])
            self.assertFalse(snapshot["log_tail_uniqueness_all_observables_claimed"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-log-tail-recovery-uniqueness.json",
                    "sha256": "c643226c63da0fe5fc27fc5c27994b2a058a6a870167a57ce4adcd84fde86e90",
                }])
        elif snapshot["through_round"] == 107:
            self.assertEqual(snapshot["claim_count"], len(claims), 255)
            self.assertEqual(len(snapshot), 697)
            self.assertEqual(snapshot["round107_direct_predecessor_round"], 106)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 256)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 106)
            self.assertTrue(snapshot["iterated_log_three_layer_dominance_proved"])
            self.assertTrue(snapshot["iterated_log_full_envelope_asymptotic_proved"])
            self.assertTrue(snapshot["iterated_log_second_layer_constant_independence_proved"])
            self.assertTrue(snapshot["iterated_log_constant_power_excludes_r_denominator"])
            self.assertTrue(snapshot["iterated_log_recovery_limsup_constant_transfer_proved"])
            self.assertTrue(snapshot["iterated_log_arbitrary_sequence_phase_equivalence_proved"])
            self.assertTrue(snapshot["iterated_log_three_exponent_unique_calibration_proved"])
            self.assertTrue(snapshot["iterated_log_lower_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["iterated_log_upper_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["iterated_log_round106_componentwise_embedding_proved"])
            self.assertTrue(snapshot["iterated_log_round106_law_only_embedding_distinguished"])
            self.assertTrue(snapshot["iterated_log_old_double_exponent_failure_proved"])
            self.assertFalse(snapshot["iterated_log_finite_query_limit_inference_used"])
            self.assertFalse(snapshot["iterated_log_bounded_time_constant_transfer_claimed"])
            self.assertFalse(snapshot["iterated_log_uniqueness_all_observables_claimed"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-iterated-log-tail-recovery.json",
                    "sha256": "44a04e193ce3e8ecb1d2ea0b135484bd5009edc53a37a274b631e6393c6d0aa1",
                }])
        elif snapshot["through_round"] == 108:
            self.assertEqual(snapshot["claim_count"], len(claims), 257)
            self.assertEqual(len(snapshot), 721)
            self.assertEqual(snapshot["round108_direct_predecessor_round"], 107)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 258)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 107)
            self.assertTrue(snapshot["finite_log_tower_arbitrary_finite_depth_dominance_proved"])
            self.assertTrue(snapshot["finite_log_tower_trailing_zero_canonicalization_proved"])
            self.assertTrue(snapshot["finite_log_tower_full_envelope_asymptotic_proved"])
            self.assertTrue(snapshot["finite_log_tower_deeper_levels_constant_independence_proved"])
            self.assertTrue(snapshot["finite_log_tower_canonical_constant_power_scope_proved"])
            self.assertFalse(snapshot["finite_log_tower_absolute_least_rational_power_claimed"])
            self.assertTrue(snapshot["finite_log_tower_recovery_limsup_constant_transfer_proved"])
            self.assertTrue(snapshot["finite_log_tower_arbitrary_sequence_phase_equivalence_proved"])
            self.assertTrue(snapshot["finite_log_tower_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["finite_log_tower_lower_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["finite_log_tower_upper_explicit_counterexample_family_proved"])
            self.assertTrue(snapshot["finite_log_tower_round107_componentwise_embedding_proved"])
            self.assertTrue(snapshot["finite_log_tower_round107_law_only_embedding_distinguished"])
            self.assertTrue(snapshot["finite_log_tower_fixed_depth_noncoverage_proved"])
            self.assertFalse(snapshot["finite_log_tower_finite_query_limit_inference_used"])
            self.assertFalse(snapshot["finite_log_tower_bounded_time_constant_transfer_claimed"])
            self.assertFalse(snapshot["finite_log_tower_uniqueness_all_observables_claimed"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-finite-log-tower-recovery.json",
                    "sha256": "cfebdc140fe0d2863bf46fdaede1994e2e2daac38c65e6aaaf419ca27a5ecca9",
                }])
        elif snapshot["through_round"] == 109:
            self.assertEqual(snapshot["claim_count"], len(claims), 259)
            self.assertEqual(len(snapshot), 750)
            self.assertEqual(snapshot["round109_direct_predecessor_round"], 108)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 260)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 108)
            self.assertTrue(snapshot["weighted_log_tower_arbitrary_positive_real_amplitudes_proved"])
            self.assertTrue(snapshot["weighted_log_tower_amplitude_independent_dominance_proved"])
            self.assertTrue(snapshot["weighted_log_tower_dominant_root_sum_proved"])
            self.assertTrue(snapshot["weighted_log_tower_equal_amplitude_constant_power_scope_proved"])
            self.assertFalse(snapshot["weighted_log_tower_nonuniform_single_radical_power_claimed"])
            self.assertFalse(snapshot["weighted_log_tower_general_rational_power_nonexistence_claimed"])
            self.assertTrue(snapshot["weighted_log_tower_amplitude_blind_recovery_modulus_proved"])
            self.assertTrue(snapshot["weighted_log_tower_recovery_limsup_constant_transfer_proved"])
            self.assertTrue(snapshot["weighted_log_tower_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["weighted_log_tower_two_explicit_amplitude_blind_separation_families_proved"])
            self.assertTrue(snapshot["weighted_log_tower_round108_unit_amplitude_embedding_proved"])
            self.assertTrue(snapshot["weighted_log_tower_component_decomposition_nonidentifiability_proved"])
            self.assertFalse(snapshot["weighted_log_tower_finite_query_limit_inference_used"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-weighted-log-tower-recovery.json",
                    "sha256": "93bc9c0e23c4f90a6b5fa7f7fd8665b304420c5826f69e38a1f72089aed71a71",
                }])
        elif snapshot["through_round"] == 110:
            self.assertEqual(snapshot["claim_count"], len(claims), 261)
            self.assertEqual(len(snapshot), 784)
            self.assertEqual(snapshot["round110_direct_predecessor_round"], 109)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 262)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 109)
            self.assertTrue(snapshot["critical_log_tower_nonnegative_real_orders_proved"])
            self.assertTrue(snapshot["critical_log_tower_zero_order_constant_tail_exact_envelope_proved"])
            self.assertTrue(snapshot["critical_log_tower_zero_order_nonzero_strict_convexity_proved"])
            self.assertTrue(snapshot["critical_log_tower_zero_order_pure_log_asymptotic_proved"])
            self.assertTrue(snapshot["critical_log_tower_complete_mixed_dominance_proved"])
            self.assertTrue(snapshot["critical_log_tower_zero_order_amplitude_sum_proved"])
            self.assertTrue(snapshot["critical_log_tower_positive_order_root_sum_preserved"])
            self.assertFalse(snapshot["critical_log_tower_zero_order_root_sum_used"])
            self.assertFalse(snapshot["critical_log_tower_positive_formula_substituted_at_zero"])
            self.assertTrue(snapshot["critical_log_tower_amplitude_blind_recovery_modulus_proved"])
            self.assertTrue(snapshot["critical_log_tower_recovery_limsup_constant_transfer_proved"])
            self.assertTrue(snapshot["critical_log_tower_candidate_unique_calibration_including_zero_order_proved"])
            self.assertTrue(snapshot["critical_log_tower_two_explicit_amplitude_blind_separation_families_proved"])
            self.assertTrue(snapshot["critical_log_tower_round109_positive_order_embedding_proved"])
            self.assertTrue(snapshot["critical_log_tower_component_decomposition_nonidentifiability_proved"])
            self.assertFalse(snapshot["critical_log_tower_finite_query_limit_inference_used"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-critical-log-tower-recovery.json",
                    "sha256": "d9101461a1ba34a7a47d723608dde6bf6d4bf66d281c059639f6933c4a087b0d",
                }])
        elif snapshot["through_round"] == 111:
            self.assertEqual(snapshot["claim_count"], len(claims), 263)
            self.assertEqual(len(snapshot), 819)
            self.assertEqual(snapshot["round111_direct_predecessor_round"], 110)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 264)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 110)
            self.assertTrue(snapshot["signed_log_tower_strictly_positive_real_orders_proved"])
            self.assertTrue(snapshot["signed_log_tower_arbitrary_real_log_powers_proved"])
            self.assertTrue(snapshot["signed_log_tower_eventual_monotonicity_proved"])
            self.assertTrue(snapshot["signed_log_tower_eventual_strict_convexity_proved"])
            self.assertTrue(snapshot["signed_log_tower_large_time_unique_continuous_global_minimizer_proved"])
            self.assertFalse(snapshot["signed_log_tower_integer_minimizer_uniqueness_claimed"])
            self.assertTrue(snapshot["signed_log_tower_complete_signed_mixed_dominance_proved"])
            self.assertTrue(snapshot["signed_log_tower_negative_first_exact_reciprocal_constant_power_proved"])
            self.assertTrue(snapshot["signed_log_tower_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["signed_log_tower_two_explicit_amplitude_blind_signed_separation_families_proved"])
            self.assertTrue(snapshot["signed_log_tower_round110_strictly_positive_nonnegative_embedding_proved"])
            self.assertTrue(snapshot["signed_log_tower_signed_nonidentifiability_pair_proved"])
            self.assertFalse(snapshot["signed_log_tower_finite_query_limit_inference_used"])
            self.assertFalse(snapshot["signed_log_tower_zero_order_covered"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-signed-log-tower-recovery.json",
                    "sha256": "942cc2b431adfe1afa20fd4dbcf406dc04daa8fd10ca0f8946b972166e5046df",
                }])
        elif snapshot["through_round"] == 112:
            self.assertEqual(snapshot["claim_count"], len(claims), 265)
            self.assertEqual(len(snapshot), 861)
            self.assertEqual(snapshot["round112_direct_predecessor_round"], 111)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 266)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 111)
            self.assertTrue(snapshot["nonnegative_signed_tower_all_nonnegative_real_orders_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_arbitrary_real_log_powers_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_zero_order_three_phase_transition_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_negative_first_Q_min_existence_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_negative_first_eventual_exact_affine_envelope_proved"])
            self.assertFalse(snapshot["nonnegative_signed_tower_general_Q_min_closed_form_claimed"])
            self.assertFalse(snapshot["nonnegative_signed_tower_general_Q_min_numeric_evaluation_used"])
            self.assertTrue(snapshot["nonnegative_signed_tower_positive_first_eventual_shape_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_zero_and_positive_three_tier_dominance_proved"])
            self.assertFalse(snapshot["nonnegative_signed_tower_zero_order_root_sum_used"])
            self.assertFalse(snapshot["nonnegative_signed_tower_nondecaying_raw_powers_enter_recovery_modulus"])
            self.assertTrue(snapshot["nonnegative_signed_tower_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_round111_strictly_positive_signed_embedding_proved"])
            self.assertTrue(snapshot["nonnegative_signed_tower_zero_phase_nonidentifiability_proved"])
            self.assertFalse(snapshot["nonnegative_signed_tower_finite_query_limit_inference_used"])
            self.assertFalse(snapshot["nonnegative_signed_tower_negative_orders_covered"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-nonnegative-signed-tower-recovery.json",
                    "sha256": "acd4d7832d8622cf46ee961bdeb0b9198f9ce33952be17bf2c10200bf88abb1e",
                }])
        elif snapshot["through_round"] == 113:
            self.assertEqual(snapshot["claim_count"], len(claims), 267)
            self.assertEqual(len(snapshot), 907)
            self.assertEqual(snapshot["round113_direct_predecessor_round"], 112)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 268)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 112)
            self.assertTrue(snapshot["zero_order_initial_factor_all_nonpositive_q0_formula_proved"])
            self.assertTrue(snapshot["zero_order_initial_factor_all_nonpositive_exact_envelope_proved"])
            self.assertFalse(snapshot["zero_order_initial_factor_q0_equals_c_for_every_all_nonpositive_claimed"])
            self.assertTrue(snapshot["zero_order_initial_factor_first_level_only_q0_equals_c_proved"])
            self.assertTrue(snapshot["zero_order_initial_factor_deep_negative_q0_strictly_greater_than_c_proved"])
            self.assertTrue(snapshot["zero_order_initial_factor_standard_constant_corrected"])
            self.assertTrue(snapshot["zero_order_initial_factor_candidate_uniqueness_rechecked"])
            self.assertTrue(snapshot["zero_order_initial_factor_round110_embedding_rechecked"])
            self.assertTrue(snapshot["zero_order_initial_factor_round111_embedding_rechecked"])
            self.assertTrue(snapshot["zero_order_initial_factor_old_nonidentifiability_pair_retired"])
            self.assertTrue(snapshot["zero_order_initial_factor_replacement_nonidentifiability_pair_proved"])
            self.assertFalse(snapshot["round112_final_closure_is_complete_math_proof"])
            self.assertFalse(snapshot["zero_order_initial_factor_round112_witness_overwritten"])
            self.assertFalse(snapshot["zero_order_initial_factor_round112_claims_silently_rewritten"])
            self.assertFalse(snapshot["zero_order_initial_factor_round114_formal_objects_created"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-zero-order-initial-factor-correction.json",
                    "sha256": "c8142080800623db05e879a82285662dcf4f07fe1b9cb70128e1ef8268ef4426",
                }])
        elif snapshot["through_round"] == 114:
            self.assertEqual(snapshot["claim_count"], len(claims), 269)
            self.assertEqual(len(snapshot), 953)
            self.assertEqual(snapshot["round114_direct_predecessor_round"], 113)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 270)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 113)
            self.assertTrue(snapshot["all_real_order_negative_growth_log_asymptotic_proved"])
            self.assertTrue(snapshot["all_real_order_negative_Q_min_finite_positive_proved"])
            self.assertTrue(snapshot["all_real_order_negative_eventual_exact_affine_envelope_proved"])
            self.assertFalse(snapshot["all_real_order_negative_continuous_minimizer_uniqueness_claimed"])
            self.assertFalse(snapshot["all_real_order_negative_general_Q_min_closed_form_claimed"])
            self.assertTrue(snapshot["all_real_order_negative_all_nonpositive_q0_formula_proved"])
            self.assertTrue(snapshot["all_real_order_negative_all_nonpositive_exact_envelope_proved"])
            self.assertTrue(snapshot["all_real_order_negative_deep_initial_factors_preserved"])
            self.assertTrue(snapshot["all_real_order_terminal_linear_layer_unified"])
            self.assertTrue(snapshot["all_real_order_nonnegative_round113_embedding_exact"])
            self.assertTrue(snapshot["all_real_order_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["all_real_order_cross_order_exact_envelope_nonidentifiability_proved"])
            self.assertFalse(snapshot.get("all_real_order_algebraic_order_sign_identifiable_claimed"))
            self.assertFalse(snapshot.get("all_real_order_nonidentifiability_all_observables_claimed"))
            self.assertFalse(snapshot["all_real_order_round112_witness_overwritten"])
            self.assertFalse(snapshot["all_real_order_round113_witness_overwritten"])
            self.assertFalse(snapshot["all_real_order_round115_formal_objects_created"])
            for row in list(claims):
                if row.get("extends") is None:
                    continue
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-all-real-order-terminal-growth.json",
                    "sha256": "e19aa424ebda1a212a3326bb17880b6ed9c480ed1d5a7d534df83018b81a9f7a",
                }])
        elif snapshot["through_round"] == 115:
            self.assertEqual(snapshot["claim_count"], len(claims), 271)
            self.assertEqual(len(snapshot), 996)
            self.assertEqual(snapshot["round115_direct_predecessor_round"], 114)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 272)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 114)
            self.assertTrue(snapshot["independent_time_component_envelope_continuity_proved"])
            self.assertTrue(snapshot["independent_time_component_envelope_strict_increase_proved"])
            self.assertTrue(snapshot["independent_time_component_envelope_unboundedness_proved"])
            self.assertTrue(snapshot["independent_time_unique_common_time_scalarization_proved"])
            self.assertTrue(snapshot["independent_time_all_nonpositive_weighted_mean_proved"])
            self.assertTrue(snapshot["independent_time_deep_initial_factors_preserved"])
            self.assertTrue(snapshot["independent_time_all_nonpositive_all_time_ratio_proved"])
            self.assertTrue(snapshot["independent_time_round114_recovery_transfer_proved"])
            self.assertTrue(snapshot["independent_time_candidate_unique_calibration_proved"])
            self.assertTrue(snapshot["independent_time_fixed_cost_residual_criterion_proved"])
            self.assertTrue(snapshot["independent_time_universal_all_cost_iff_common_time_proved"])
            self.assertTrue(snapshot["all_real_order_round115_formal_objects_created"])
            self.assertFalse(snapshot["independent_time_general_symbolic_inverse_numerically_evaluated"])
            self.assertFalse(snapshot.get("independent_time_all_nonpositive_q0_equals_c_claimed"))
            self.assertFalse(snapshot.get("independent_time_fixed_cost_implies_universal_claimed"))
            self.assertFalse(snapshot.get("independent_time_zero_cost_implies_universal_claimed"))
            self.assertFalse(snapshot.get("independent_time_raw_vector_identifiable_claimed"))
            self.assertFalse(snapshot.get("independent_time_raw_modulus_identifiable_claimed"))
            self.assertFalse(snapshot.get("independent_time_nonidentifiability_all_observables_claimed"))
            self.assertFalse(snapshot["independent_time_round112_witness_overwritten"])
            self.assertFalse(snapshot["independent_time_round113_witness_overwritten"])
            self.assertFalse(snapshot["independent_time_round114_witness_overwritten"])
            self.assertFalse(snapshot["independent_time_round116_formal_objects_created"])
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-independent-time-scalarization.json",
                    "sha256": "d81c57386b09eb3f40c5e336597696eaef9b53af5a2f8d19430468126146de9c",
                }])
        elif snapshot["through_round"] == 116:
            self.assertEqual(snapshot["claim_count"], len(claims), 273)
            self.assertEqual(len(snapshot), 1037)
            self.assertEqual(snapshot["round116_direct_predecessor_round"], 115)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 274)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 115)
            self.assertTrue(snapshot["cost_allocation_finite_raw_interval_sharp_proved"])
            self.assertTrue(snapshot["cost_allocation_zero_time_cost_forcing_proved"])
            self.assertTrue(snapshot["cost_allocation_existence_criterion_proved"])
            self.assertTrue(snapshot["cost_allocation_all_positive_existence_proved"])
            self.assertTrue(snapshot["cost_allocation_two_term_formula_proved"])
            self.assertTrue(snapshot["cost_allocation_monotone_full_support_proved"])
            self.assertTrue(snapshot["cost_allocation_deep_initial_factors_preserved"])
            self.assertTrue(snapshot["cost_allocation_uniqueness_classified"])
            self.assertTrue(snapshot["cost_allocation_cost_vector_nonidentifiable"])
            self.assertTrue(snapshot["cost_allocation_support_nonidentifiable"])
            self.assertTrue(snapshot["cost_allocation_round115_full_result_embedding_exact"])
            self.assertTrue(snapshot["independent_time_round116_formal_objects_created"])
            self.assertFalse(snapshot.get("cost_allocation_nonidentifiability_all_observables_claimed"))
            self.assertFalse(snapshot.get("cost_allocation_zero_time_full_support_extension_claimed"))
            self.assertFalse(snapshot.get("cost_allocation_existence_implies_actual_claimed"))
            self.assertFalse(snapshot.get("cost_allocation_existence_implies_universal_claimed"))
            self.assertFalse(snapshot.get("cost_allocation_fixed_actual_existential_universal_conflated"))
            self.assertFalse(snapshot.get("cost_allocation_all_lossless_unique_claimed"))
            self.assertFalse(snapshot.get("cost_allocation_general_inverse_numerically_evaluated"))
            self.assertFalse(snapshot.get("cost_allocation_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("cost_allocation_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("cost_allocation_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("cost_allocation_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("cost_allocation_round117_formal_objects_created"))
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-independent-time-cost-allocation.json",
                    "sha256": "5c92e4c234ce13067f7f2dfa6236627307c73c265322f7cd0165c6e83e765bed",
                }])
        elif snapshot["through_round"] == 117:
            self.assertEqual(snapshot["claim_count"], len(claims), 275)
            self.assertEqual(len(snapshot), 1085)
            self.assertEqual(snapshot["round117_direct_predecessor_round"], 116)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 276)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 116)
            self.assertTrue(snapshot["allocation_fiber_complete_region_classification_proved"])
            self.assertTrue(snapshot["allocation_fiber_affine_dimension_classified"])
            self.assertTrue(snapshot["allocation_fiber_strict_interior_dimension_m_minus_two_proved"])
            self.assertTrue(snapshot["allocation_fiber_zero_time_components_excluded_from_dimension"])
            self.assertTrue(snapshot["allocation_fiber_extreme_support_at_most_two_proved"])
            self.assertTrue(snapshot["allocation_fiber_single_component_extreme_points_included"])
            self.assertTrue(snapshot["allocation_fiber_cross_time_pair_extreme_points_included"])
            self.assertTrue(snapshot["allocation_fiber_extreme_point_completeness_proved"])
            self.assertTrue(snapshot["allocation_fiber_extreme_point_convex_hull_proved"])
            self.assertTrue(snapshot["allocation_fiber_caratheodory_m_minus_one_bound_proved"])
            self.assertTrue(snapshot["allocation_fiber_support_structure_classified"])
            self.assertTrue(snapshot["allocation_fiber_exact_face_peeling_certified"])
            self.assertTrue(snapshot["allocation_fiber_standard_two_extreme_points_certified"])
            self.assertTrue(snapshot["allocation_fiber_standard_full_support_decomposition_certified"])
            self.assertTrue(snapshot["allocation_fiber_general_symbolic_boundaries_conditional"])
            self.assertTrue(snapshot["allocation_fiber_round116_full_result_embedding_exact"])
            self.assertTrue(snapshot["cost_allocation_round117_formal_objects_created"])
            self.assertFalse(snapshot.get("allocation_fiber_empty_dimension_or_uniqueness_boolean_emitted"))
            self.assertFalse(snapshot.get("allocation_fiber_every_point_two_term_claimed"))
            self.assertFalse(snapshot.get("allocation_fiber_face_peeling_called_solver"))
            self.assertFalse(snapshot.get("allocation_fiber_symbolic_template_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_fiber_general_inverse_numerically_evaluated"))
            self.assertFalse(snapshot.get("allocation_fiber_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_fiber_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_fiber_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_fiber_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_fiber_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_fiber_round118_formal_objects_created"))
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-zero-residual-allocation-fiber.json",
                    "sha256": "8873fcc3dd4894fa4735600fbf3a0e6c55942a8e156e3bfc9d96d97e36a9c246",
                }])
        elif snapshot["through_round"] == 118:
            self.assertEqual(snapshot["claim_count"], len(claims), 277)
            self.assertEqual(len(snapshot), 1135)
            self.assertEqual(snapshot["round118_direct_predecessor_round"], 117)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 278)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 117)
            self.assertTrue(snapshot["allocation_face_lattice_all_nonempty_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_coordinate_support_theorem_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_time_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_crossing_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_dimensions_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_face_extreme_points_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_meet_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_join_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_simplex_geometric_join_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_combinatorial_product_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_f_vector_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_total_face_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_duplicate_levels_preserved"])
            self.assertTrue(snapshot["allocation_face_lattice_symbolic_regimes_complete"])
            self.assertTrue(snapshot["allocation_face_lattice_round117_full_result_embedding_exact"])
            self.assertTrue(snapshot["allocation_fiber_round118_formal_objects_created"])
            self.assertFalse(snapshot.get("allocation_face_lattice_affine_product_equivalence_claimed"))
            self.assertFalse(snapshot.get("allocation_face_lattice_all_faces_claimed_simplex"))
            self.assertFalse(snapshot.get("allocation_face_lattice_empty_dimension_or_uniqueness_emitted"))
            self.assertFalse(snapshot.get("allocation_face_lattice_symbolic_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round117_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round119_formal_objects_created"))
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-zero-residual-allocation-face-lattice.json",
                    "sha256": "919b593f4dc4b018feb5aeed6d6c9689055f5b542a6047969c93a2771c8155d5",
                }])
        elif snapshot["through_round"] == 119:
            self.assertEqual(snapshot["claim_count"], len(claims), 279)
            self.assertEqual(len(snapshot), 1190)
            self.assertEqual(snapshot["round119_direct_predecessor_round"], 118)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 280)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 118)
            self.assertTrue(snapshot["allocation_face_lattice_all_nonempty_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_coordinate_support_theorem_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_time_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_crossing_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_dimensions_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_face_extreme_points_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_meet_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_join_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_simplex_geometric_join_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_combinatorial_product_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_f_vector_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_total_face_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_duplicate_levels_preserved"])
            self.assertTrue(snapshot["allocation_face_lattice_symbolic_regimes_complete"])
            self.assertTrue(snapshot["allocation_face_lattice_round117_full_result_embedding_exact"])
            self.assertTrue(snapshot["allocation_fiber_round118_formal_objects_created"])
            self.assertFalse(snapshot.get("allocation_face_lattice_affine_product_equivalence_claimed"))
            self.assertFalse(snapshot.get("allocation_face_lattice_all_faces_claimed_simplex"))
            self.assertFalse(snapshot.get("allocation_face_lattice_empty_dimension_or_uniqueness_emitted"))
            self.assertFalse(snapshot.get("allocation_face_lattice_symbolic_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round117_witness_overwritten"))
            self.assertTrue(snapshot["allocation_face_lattice_round119_formal_objects_created"])
            self.assertTrue(snapshot["allocation_normal_fan_all_exact_nonempty_linear_objectives_classified"])
            self.assertTrue(snapshot["allocation_normal_fan_optimal_extreme_point_hull_proved"])
            self.assertTrue(snapshot["allocation_normal_fan_strict_dual_certified"])
            self.assertTrue(snapshot["allocation_normal_fan_equal_time_dual_interval_constructed"])
            self.assertTrue(snapshot["allocation_normal_fan_all_nonempty_face_normal_cones_classified"])
            self.assertTrue(snapshot["allocation_normal_fan_dimension_complement_proved"])
            self.assertTrue(snapshot["allocation_normal_fan_explicit_relative_interior_witnesses"])
            self.assertTrue(snapshot["allocation_normal_fan_complete"])
            self.assertTrue(snapshot["allocation_normal_fan_relative_interiors_partition_objective_space"])
            self.assertTrue(snapshot["allocation_normal_fan_nested_conditions_expanded_to_leaves"])
            self.assertTrue(snapshot["allocation_normal_fan_round118_full_result_embedding_exact"])
            self.assertFalse(snapshot.get("allocation_normal_fan_equal_time_mu_universally_zero"))
            self.assertFalse(snapshot.get("allocation_normal_fan_pointed_or_essentialized_claimed"))
            self.assertFalse(snapshot.get("allocation_normal_fan_empty_optimum_emitted"))
            self.assertFalse(snapshot.get("allocation_normal_fan_empty_face_cone_emitted"))
            self.assertFalse(snapshot.get("allocation_normal_fan_conditional_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round117_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round118_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round120_formal_objects_created"))
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-zero-residual-allocation-normal-fan.json",
                    "sha256": "eb66e0c990ebc64f49a9fc2a94baf7be08d34d60072b963c717277b4a6a9085e",
                }])
        else:
            self.assertEqual(snapshot["claim_count"], len(claims), 281)
            self.assertEqual(len(snapshot), 1254)
            self.assertEqual(snapshot["round120_direct_predecessor_round"], 119)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 282)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 119)
            self.assertTrue(snapshot["allocation_face_lattice_all_nonempty_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_coordinate_support_theorem_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_time_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_crossing_faces_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_dimensions_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_face_extreme_points_classified"])
            self.assertTrue(snapshot["allocation_face_lattice_meet_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_join_rule_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_equal_simplex_geometric_join_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_combinatorial_product_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_f_vector_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_total_face_formula_proved"])
            self.assertTrue(snapshot["allocation_face_lattice_duplicate_levels_preserved"])
            self.assertTrue(snapshot["allocation_face_lattice_symbolic_regimes_complete"])
            self.assertTrue(snapshot["allocation_face_lattice_round117_full_result_embedding_exact"])
            self.assertTrue(snapshot["allocation_fiber_round118_formal_objects_created"])
            self.assertFalse(snapshot.get("allocation_face_lattice_affine_product_equivalence_claimed"))
            self.assertFalse(snapshot.get("allocation_face_lattice_all_faces_claimed_simplex"))
            self.assertFalse(snapshot.get("allocation_face_lattice_empty_dimension_or_uniqueness_emitted"))
            self.assertFalse(snapshot.get("allocation_face_lattice_symbolic_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_face_lattice_round117_witness_overwritten"))
            self.assertTrue(snapshot["allocation_face_lattice_round119_formal_objects_created"])
            self.assertTrue(snapshot["allocation_normal_fan_all_exact_nonempty_linear_objectives_classified"])
            self.assertTrue(snapshot["allocation_normal_fan_optimal_extreme_point_hull_proved"])
            self.assertTrue(snapshot["allocation_normal_fan_strict_dual_certified"])
            self.assertTrue(snapshot["allocation_normal_fan_equal_time_dual_interval_constructed"])
            self.assertTrue(snapshot["allocation_normal_fan_all_nonempty_face_normal_cones_classified"])
            self.assertTrue(snapshot["allocation_normal_fan_dimension_complement_proved"])
            self.assertTrue(snapshot["allocation_normal_fan_explicit_relative_interior_witnesses"])
            self.assertTrue(snapshot["allocation_normal_fan_complete"])
            self.assertTrue(snapshot["allocation_normal_fan_relative_interiors_partition_objective_space"])
            self.assertTrue(snapshot["allocation_normal_fan_nested_conditions_expanded_to_leaves"])
            self.assertTrue(snapshot["allocation_normal_fan_round118_full_result_embedding_exact"])
            self.assertFalse(snapshot.get("allocation_normal_fan_equal_time_mu_universally_zero"))
            self.assertFalse(snapshot.get("allocation_normal_fan_pointed_or_essentialized_claimed"))
            self.assertFalse(snapshot.get("allocation_normal_fan_empty_optimum_emitted"))
            self.assertFalse(snapshot.get("allocation_normal_fan_empty_face_cone_emitted"))
            self.assertFalse(snapshot.get("allocation_normal_fan_conditional_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round117_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_normal_fan_round118_witness_overwritten"))
            self.assertTrue(snapshot["allocation_normal_fan_round120_formal_objects_created"])
            self.assertTrue(snapshot["allocation_essential_fan_all_exact_nonempty_fibers_classified"])
            self.assertTrue(snapshot["allocation_essential_fan_common_lineality_quotient_proved"])
            self.assertTrue(snapshot["allocation_essential_fan_complete"])
            self.assertTrue(snapshot["allocation_essential_fan_pointed_after_quotient"])
            self.assertTrue(snapshot["allocation_essential_fan_dimension_complement_proved"])
            self.assertTrue(snapshot["allocation_essential_fan_chambers_exactly_vertex_cones"])
            self.assertTrue(snapshot["allocation_essential_fan_rays_exactly_facet_cones_positive_dimension"])
            self.assertTrue(snapshot["allocation_essential_fan_zero_dimensional_single_zero_chamber_no_rays"])
            self.assertTrue(snapshot["allocation_essential_fan_round119_full_result_embedding_exact"])
            self.assertTrue(snapshot["allocation_support_function_face_barycenter_formula_proved"])
            self.assertTrue(snapshot["allocation_support_function_convex"])
            self.assertTrue(snapshot["allocation_support_function_positive_homogeneous"])
            self.assertTrue(snapshot["allocation_support_function_subgradient_inequality_proved"])
            self.assertTrue(snapshot["allocation_support_function_lineality_covariance_proved"])
            self.assertFalse(snapshot.get("allocation_essential_fan_original_fan_pointed_claimed"))
            self.assertFalse(snapshot.get("allocation_essential_fan_repeated_layers_merged"))
            self.assertFalse(snapshot.get("allocation_essential_fan_empty_fiber_essential_fan_emitted"))
            self.assertFalse(snapshot.get("allocation_essential_fan_conditional_count_equated_with_active_count"))
            self.assertFalse(snapshot.get("allocation_support_function_descends_to_quotient"))
            self.assertFalse(snapshot.get("allocation_support_function_empty_minus_infinity_convention_used"))
            self.assertFalse(snapshot.get("allocation_support_function_symbolic_comparison_numerically_decided"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round112_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round113_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round114_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round115_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round116_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round117_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round118_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round119_witness_overwritten"))
            self.assertFalse(snapshot.get("allocation_essential_fan_round121_formal_objects_created"))
            for row in list(claims)[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-zero-residual-allocation-essential-fan.json",
                    "sha256": "f33ad311293cc295348a42d824dccf0dd1143a8a271c4b82e9ab3a520089814b",
                }])
        for row in claims:
            self.assertTrue((ROOT / row["document"].split("#", 1)[0]).is_file())
            self.assertEqual(len(row["witnesses"]), 1)
            for reference in row["witnesses"]:
                self.assertEqual(sha((ROOT / reference["path"]).read_bytes()), reference["sha256"])
        self.assertEqual(sha((WORK / "round101-postrecord-seal-summary.json").read_bytes()),
                         "3fc6da63dc5a68e7eb0990cfef91e3ccc559a48249c26a7e6bfa0d3c40f3f8ed")
        self.assertEqual(sha((WORK / "round101-postrecord-postseal-readback.json").read_bytes()),
                         "ee4a352e9c65e96c99c116659360878c925d6850f4578d9ccd810597a1997de1")
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha((ROOT / "README.md").read_bytes()), ROOT_README)
        self.assertEqual(sha((ROOT / "src/typeb/transport/branch01_unified_observation_gateway.py").read_bytes()),
                         "83cfff0fd5ec6a432bf51401df0d504530939cc5659a4a01e0d53e765f23e767")
        legacy = {
            "测试/test_第100轮.py": "836c309f6dc3a0e54d3ca2a8c0f4e15c6bd38c2b7d7ab1ba5233f43f30c1fefe",
            "思维过程/第100轮-2026-12-02.md": "ad6b95e14f9c2e3a58e28d1d30e879a0fe9d0dac58a1d8cd98c9ffe660bf988c",
            "测试/test_第101轮.py": "7b07aa527a548325e136697b3f964ccded7417c8e6273e885bce819aa025a994",
            "思维过程/第101轮-2026-12-03.md": "8ac710cb4dc551ca69dcb2245bcd121175bc3b871a501ad288efcd5e07f93130",
            "测试/test_第102轮.py": "5e34b275e589496d6c81f32ff8996330fb2e18b817202f8ac224027be7533b9b",
            "思维过程/第102轮-2026-12-03.md": "d00b7e0efb5df2782306385c2f4c6111654e8d17b62d405b29689af5be7d67ee",
        }
        for relative, expected in legacy.items():
            self.assertEqual(sha((ROOT / relative).read_bytes()), expected, relative)
        caches = list(ROOT.rglob("__pycache__")) + list(ROOT.rglob("*.pyc"))
        self.assertEqual(caches, [])
        future, formal66 = [], []
        for base in ("src", "测试", "文档", "思维过程", "见证"):
            for path in (ROOT / base).rglob("*"):
                if not path.is_file():
                    continue
                relative = str(path.relative_to(ROOT))
                branch01_future = ("121" in path.name or "round121" in path.name) and (
                    "branch01" in path.name.lower() or "分支01" in relative)
                if branch01_future:
                    future.append(path)
                if "066" in path.name or "round066" in path.name:
                    formal66.append(path)
        self.assertEqual(future, [])
        self.assertEqual(formal66, [])


if __name__ == "__main__":
    unittest.main()
