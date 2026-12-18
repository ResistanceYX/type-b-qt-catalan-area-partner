from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import yaml

sys.dont_write_bytecode = True
from typeb.transport import branch01_local_value_shifted_time as subject

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT.parent
INDEPENDENT_PATH = ROOT / "测试/只读分支01第101轮局部值平移时间验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的局部值模与单位平移时间模.md"
RECORD = ROOT / "思维过程/分支01/第101轮-2026-12-16.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_WITNESS = "649c65a31aaf42fb1eb70ff829b86360664a857c083c8c567c75e47e971beed7"
EXPECTED_AUDIT_BYTES = 94272
EXPECTED_ORDINARY = "68224b0cd45d5b0837771329ea4a542cd3f75ba1747d60684b4d8742a486c042"
EXPECTED_FULL_NEWLINE = "1fff5a14784c3f841078781498e810d04a6840c363a91a83e449b7ccc9beb83b"
EXPECTED_GRID_ROWS = "5deb4417f043c80335e37116e2468473891eef125981025fbaf333d8413cad1d"
EXPECTED_RECOVERY_ROWS = "3b20b45a831319713a6ab0d595741481ea79a1e77e96245eaec0096079ea642c"
EXPECTED_DONOR_ROWS = "bfe75101f37c44d1b5a9e572920bd0da6351a3cdd1a5023b025e4ef65d5acdb3"
EXPECTED_STALL_ROWS = "df57ba51a00d86dc4d4aa2cf9488919c4c939789ad2fd0ffab4e4b34777f22b3"
EXPECTED_UNBOUNDED_ROWS = "1dd669e651fdb779b63b215a62587d5561870394d0fe438d8d0ec59474869667"
EXPECTED_FINITE_ROWS = "21f2974d25e7a5723e98af9b0761fae41fd2c7953f8f5149d41c327aabb6f15a"
EXPECTED_COMPATIBILITY_ROWS = "fc7345c15a5a38e111772c54a730221666629033588cca7082c78304fe1aac9a"
EXPECTED_PREFIX_ROWS = "2e8d6c52762c11f9020f59d9a0d11e9719c699a62204aa17045468c49d28b526"
EXPECTED_EXTERNAL_ROWS = "82f8110f7883e2f47cbf8fc82100044ffafadfc49706224cf513c1adee5cafce"
EXPECTED_STANDARD_OUTPUT = "fccf22ebbf0bdcd9cf5ff83677035359b550b9b7a34cf6391e1a43606b7c8c0b"
EXPECTED_DONOR_OUTPUT = "4ddcdf1a9f6ceded3c8bddf5c764e7576843a104ed34dea03d1f03b739d7ab28"
ROOT_README = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND100 = {
    "src/typeb/transport/branch01_independent_time_envelope.py": "308f1147292c6d31ee6fbc5ae8c59e5602c9b8586a289c8ddcf7e7f3973d5f6c",
    "测试/只读分支01第100轮独立时间包络验证.py": "e0712d7cd1178b040ed3511972a594d8da937f4fcbdda90d67acc8683985824b",
    "文档/分支01/定理/横超射线值的独立时间包络与零成本时间捐赠.md": "7099324f848d3708771d8be54cee838e5e2b64fd8b8d922d86e27d651a413c7b",
    "思维过程/分支01/第100轮-2026-12-16.md": "9c9b0570d36aeda91274138251bec957ec3a0f6ab72d3126003b1827c413334d",
    "见证/运输/branch01-independent-time-envelope.json": subject.PREVIOUS_WITNESS_SHA256,
}
ROUND100_ORIGINAL_TEST = "72b7a4121ae02b6757824f463f32b3e1d30dd7cf6c95ad34dc61ee49f13c99ce"
ROUND100_COMPATIBLE_TEST = "853f64765d7441bee4f14afd6f46ad8a711fe697bfcb7c8a428bbbd76fef8654"
ENV = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONPATH": str(ROOT / "src")}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load_independent():
    spec = importlib.util.spec_from_file_location("round101_test_independent", INDEPENDENT_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class LocalValueShiftedTimeTests(unittest.TestCase):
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
        for marker in ("B01-T242", "B01-T243", "局部值模与单位平移时间模", "正成本停滞",
                       "不自动开始第102轮", "NO_GIT_METADATA", "94272字节"):
            self.assertIn(marker, theorem)
        record = RECORD.read_text(encoding="utf-8")
        for marker in ("开始分支01第101轮", "不自动开始第102轮", "NO_GIT_METADATA",
                       "专项、唯一见证、登记、限定兼容和最终验收尚未完成", "L_2=2/(2^4"):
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
        query = subject.sample_query()
        result = subject.analyze_input_bytes(subject.canonical_bytes(query))
        self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
        self.assertEqual(result["claim_ids"], ["B01-T242", "B01-T243"])
        self.assertEqual(result["counts"], {"stage_count": 5, "record_count": 10,
            "common_time_stage_count": 1, "independent_time_stage_count": 4,
            "zero_gap_stage_count": 1, "infinite_time_relative_stage_count": 2,
            "zero_cost_positive_time_record_count": 2, "ambiguous_optimal_cutoff_record_count": 1,
            "exact_optimal_yes_count": 1, "exact_optimal_no_count": 4,
            "positive_cost_record_count": 6, "zero_cost_record_count": 4,
            "local_value_zero_stage_count": 1, "shifted_time_zero_stage_count": 1,
            "powered_local_inequality_check_count": 10})
        rows = result["stages"]
        self.assertEqual([row["time_regime"] for row in rows],
                         ["common", "independent", "independent", "independent", "independent"])
        expected = [
            ("0", "2", "0", "0", "0", "0"),
            ("1", "47/9", "9/47", "1", "1", "infinity"),
            ("6/5", "47/9", "54/235", "83/190", "1/4", "infinity"),
            ("3/4", "80/9", "27/320", "23/140", "43/612", "5/64"),
            ("1/3", "353/36", "12/353", "12/281", "1/303", "1/300"),
        ]
        fields = ("total_gap", "composite_optimal_ray", "value_relative", "local_value_sum",
                  "shifted_time_modulus", "time_relative")
        self.assertEqual([tuple(row[field] for field in fields) for row in rows], expected)
        self.assertTrue(all(not row["finite_stage_limit_claimed"] for row in rows))
        self.assertFalse(result["ordinary_analysis_proves_recovery_limit"])
        self.assertFalse(result["ordinary_analysis_proves_asymptotic_recovery"])
        self.assertFalse(result["finite_rows_authorize_recovery_or_clock_inference"])
        self.assertFalse(result["shifted_time_modulus_replaces_extended_time_relative"])
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], 36)
        self.assertEqual(invalid["violation_count"], 0)
        with self.assertRaises(ValueError):
            subject.analyze_target(subject.previous.sample_query())
        adapted = subject.from_previous_query(subject.previous.sample_query())
        self.assertEqual(adapted["schema"], subject.INPUT_SCHEMA)

    def test_03_local_values_shifted_times_and_integer_power_grid(self):
        self.assertEqual(subject.lower_power(1), Fraction(1, 16))
        self.assertEqual(subject.lower_power(2), Fraction(1, 24))
        row = subject.local_shifted_row(2, 5, Fraction(1, 2))
        local = Fraction(row["local_value_relative"])
        shifted = Fraction(row["shifted_time_relative"])
        self.assertEqual(local, Fraction(1, 2) / Fraction(row["optimal_ray"]))
        self.assertEqual(shifted, Fraction(1, 12))
        self.assertLessEqual(shifted, 16 * local)
        self.assertLessEqual(Fraction(row["tight_powered_lower"]), Fraction(row["tight_powered_upper"]))
        self.assertLessEqual(Fraction(row["tight_powered_upper"]), Fraction(row["loose_powered_upper"]))
        audit = self.audit["local_shifted_grid_audit"]
        self.assertEqual(audit["violation_count"], 0)
        self.assertEqual(audit["rows_sha256"], EXPECTED_GRID_ROWS)
        self.assertEqual(audit["counts"], {"local_row_count": 144,
            "global_ray_lower_bound_check_count": 144, "local_to_shifted_check_count": 144,
            "tight_powered_inequality_check_count": 144, "loose_powered_inequality_check_count": 144,
            "finite_old_time_comparison_count": 124})
        self.assertEqual(audit["exact_input_arithmetic"], "Fraction and integer powers only")
        self.assertFalse(audit["numeric_root_finding_used"])
        self.assertFalse(audit["finite_grid_replaces_general_proof"])

    def test_04_bounded_recovery_chain_and_sixteen_analytic_rows(self):
        row = subject.bounded_family_row(2, 5)
        self.assertEqual(row["total_gap"], "1")
        self.assertEqual(row["shifted_time_modulus"], "1/26")
        self.assertEqual(row["time_relative"], "1/25")
        self.assertEqual(Fraction(row["value_relative"]), Fraction(row["local_value_sum"]))
        self.assertEqual(row["analytic_limits"], {"absolute": "no", "value": "yes",
            "local_value": "yes", "shifted_time": "yes", "time": "yes"})
        audit = self.audit["recovery_chain_audit"]
        self.assertEqual(audit["violation_count"], 0)
        self.assertEqual(audit["bounded_rows_sha256"], EXPECTED_RECOVERY_ROWS)
        self.assertEqual(audit["counts"], {"bounded_recovery_row_count": 16,
            "aggregate_local_identity_check_count": 16, "shifted_local_comparison_check_count": 16,
            "shifted_old_time_comparison_check_count": 16})
        self.assertEqual(audit["bounded_cost_recovery_chain"], "T=>U->0=>Lambda->0=>V when C is bounded")
        self.assertIn("once r_alpha<=1", audit["bounded_equivalence_proof"])
        self.assertFalse(audit["general_proof_replaced_by_analytic_rows"])

    def test_05_three_sharp_separations(self):
        donor = subject.donor_family_row(1, 2, 5)
        self.assertEqual((donor["total_gap"], donor["local_value_sum"],
                          donor["shifted_time_modulus"], donor["time_relative"]), ("1", "1", "1", "infinity"))
        self.assertEqual(donor["analytic_limits"], {"absolute": "no", "value": "yes",
            "local_value": "no", "shifted_time": "no", "time": "no"})
        stall = subject.stall_family_row(1, 2, 5)
        self.assertEqual(stall["total_gap"], "6/5")
        self.assertEqual(stall["shifted_time_modulus"], "11/30")
        self.assertEqual(stall["zero_cost_record_count"], 0)
        self.assertEqual(stall["analytic_limits"], {"absolute": "no", "value": "yes",
            "local_value": "yes", "shifted_time": "yes", "time": "no"})
        unbounded = subject.unbounded_family_row(5)
        self.assertEqual((unbounded["total_gap"], unbounded["shifted_time_modulus"],
                          unbounded["time_relative"]), ("5", "5/26", "1/5"))
        self.assertGreaterEqual(Fraction(unbounded["local_value_sum"]), Fraction(1, 2))
        self.assertEqual(unbounded["analytic_limits"], {"absolute": "no", "value": "no",
            "local_value": "no", "shifted_time": "yes", "time": "yes"})
        audit = self.audit["sharp_separation_audit"]
        self.assertEqual(audit["violation_count"], 0)
        self.assertEqual(audit["donor_rows_sha256"], EXPECTED_DONOR_ROWS)
        self.assertEqual(audit["stall_rows_sha256"], EXPECTED_STALL_ROWS)
        self.assertEqual(audit["unbounded_rows_sha256"], EXPECTED_UNBOUNDED_ROWS)
        self.assertEqual(audit["counts"], {"donor_family_row_count": 16,
            "positive_cost_stall_row_count": 16, "unbounded_cost_row_count": 4,
            "sharp_separation_count": 3})
        self.assertFalse(audit["zero_cost_donation_is_the_only_obstruction"])
        self.assertFalse(audit["boundedness_can_be_deleted_from_U_to_Lambda"])
        self.assertFalse(audit["finite_rows_replace_general_limit_proofs"])

    def test_06_finite_local_value_census_is_not_general_proof(self):
        finite = self.audit["finite_local_value_census"]
        self.assertEqual(finite["violation_count"], 0)
        self.assertEqual(finite["rows_sha256"], EXPECTED_FINITE_ROWS)
        self.assertEqual(finite["counts"], {"query_count": 80, "record_count": 160,
            "finite_line_check_count": 896, "local_value_identity_count": 160,
            "shifted_time_identity_count": 160, "powered_local_inequality_check_count": 160,
            "aggregate_local_bound_check_count": 80, "shifted_local_bound_check_count": 80,
            "finite_old_time_comparison_count": 52, "permutation_invariance_check_count": 80,
            "round100_comparison_count": 80, "round100_semantic_field_check_count": 3120})
        self.assertFalse(finite["finite_grid_replaces_general_local_value_proof"])
        self.assertFalse(finite["finite_rows_infer_recovery_or_clock_law"])

    def test_07_round100_and_common_time_compatibility(self):
        compatibility = self.audit["previous_independent_time_compatibility_audit"]
        self.assertEqual(compatibility["violation_count"], 0)
        self.assertEqual(compatibility["rows_sha256"], EXPECTED_COMPATIBILITY_ROWS)
        self.assertEqual(compatibility["counts"], {"old_query_count": 3, "semantic_field_check_count": 283})
        self.assertFalse(compatibility["old_schema_directly_accepted_by_new_parser"])
        self.assertFalse(compatibility["old_limsup_certificates_silently_reused"])
        self.assertTrue(compatibility["round100_semantics_preserved_and_strictly_extended"])
        old = subject.previous.sample_query()
        new = subject.from_previous_query(old)
        actual, checks = subject._compare_previous_result(new)
        expected = subject.previous.analyze_target(old)
        self.assertEqual(checks, 156)
        for left, right in zip(actual["stages"], expected["stages"]):
            self.assertEqual(left["total_gap"], right["total_gap"])
            self.assertEqual(left["composite_optimal_ray"], right["composite_optimal_ray"])
            self.assertEqual(left["value_relative_power"], right["value_relative_power"])
            self.assertEqual(left["time_relative"], right["time_relative"])

    def test_08_finite_prefix_external_examples_and_boundaries(self):
        prefixes = self.audit["finite_prefix_audit"]
        self.assertEqual(prefixes["violation_count"], 0)
        self.assertEqual(prefixes["rows_sha256"], EXPECTED_PREFIX_ROWS)
        self.assertEqual(prefixes["counts"], {"prefixed_query_count": 7, "semantic_invariance_check_count": 405})
        self.assertTrue(prefixes["finite_prefix_may_be_prepended_without_changing_tail_limits"])
        self.assertFalse(prefixes["finite_prefix_alone_proves_limit"])
        external = self.audit["external_examples"]
        self.assertEqual(external["violation_count"], 0)
        self.assertEqual(external["rows_sha256"], EXPECTED_EXTERNAL_ROWS)
        self.assertEqual(external["counts"], {"external_example_count": 7, "permutation_check_count": 7,
                                              "semantic_field_check_count": 105})
        self.assertFalse(external["finite_external_examples_replace_general_proof"])
        boundaries = self.audit["boundaries"]
        for key in ("fixed_finite_positive_integer_algebraic_tail_components_covered",
                    "each_component_reoptimized_at_its_own_time",
                    "aggregate_value_dominated_by_local_value_modulus_proved",
                    "local_value_modulus_dominated_by_total_gap_proved",
                    "local_value_controls_shifted_time_without_cost_bound_proved",
                    "bounded_cost_local_value_and_shifted_time_equivalence_proved",
                    "bounded_cost_T_to_U_to_Lambda_to_V_chain_proved",
                    "zero_cost_donor_separates_V_from_local_and_shifted_recovery_proved",
                    "positive_cost_stall_separates_local_and_shifted_recovery_from_T_proved",
                    "unbounded_cost_sharpness_proved"):
            self.assertTrue(boundaries[key], key)
        for key in ("shifted_time_modulus_replaces_extended_time_relative",
                    "V_with_positive_lower_C_to_T_under_arbitrary_independent_times",
                    "arbitrary_independent_time_exact_limsup_triples_classified",
                    "independent_time_joint_regions_projections_or_fibers_classified",
                    "arbitrary_independent_time_synchronization_performed",
                    "arbitrary_real_exact_inputs_accepted", "arbitrary_real_orders_covered",
                    "infinite_component_families_covered", "finite_stage_list_proves_recovery_limit",
                    "finite_grid_used_as_general_proof", "round066_formal_objects_created"):
            self.assertFalse(boundaries[key], key)

    def test_09_analytic_hashes_invalid_cases_and_construction_flags(self):
        self.assertTrue(all(row["rejected"] for row in self.audit["invalid_input_audit"]["rows"]))
        self.assertEqual(self.audit["invalid_input_audit"]["invalid_case_count"], 36)
        construction = self.audit["construction"]
        self.assertFalse(construction["reads_saved_round101_target"])
        self.assertFalse(construction["solver_used"])
        self.assertFalse(construction["numeric_root_finding_used"])
        self.assertFalse(construction["finite_samples_used_as_general_limit_proof"])
        self.assertFalse(construction["finite_stages_used_to_infer_recovery_or_clock_law"])
        for key in ("local_shifted_grid_audit_separately_named", "recovery_chain_audit_separately_named",
                    "sharp_separation_audit_separately_named", "finite_local_value_census_separately_named",
                    "previous_independent_time_compatibility_audit_separately_named",
                    "finite_prefix_audit_separately_named"):
            self.assertTrue(construction[key], key)
        self.assertEqual(construction["round100_claims_used_as_direct_predecessor"], ["B01-T240", "B01-T241"])
        self.assertEqual(construction["round089_global_envelope_comparison_used"], ["B01-T218", "B01-T219"])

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
        self.assertEqual(len(subject.canonical_bytes(subject.audit_payload(self.audit)) + b"\n"), 94257)
        self.assertEqual(sha(subject.canonical_bytes(subject.audit_payload(self.audit)) + b"\n"), EXPECTED_ORDINARY)
        self.assertEqual(sha(subject.canonical_bytes(self.audit) + b"\n"), EXPECTED_FULL_NEWLINE)
        print("FULL_AUDIT_EQUAL", independent.canonical_bytes(other) == subject.canonical_bytes(self.audit))

    def test_11_external_routes_unique_witness_and_read_only_replay(self):
        for query, expected_hash, expected_size in (
                (subject.sample_query(), EXPECTED_STANDARD_OUTPUT, 9336),
                (subject.donor_query(5), EXPECTED_DONOR_OUTPUT, 3033)):
            raw = subject.canonical_bytes(query)
            expected = subject.canonical_bytes(subject.analyze_input_bytes(raw)) + b"\n"
            with tempfile.TemporaryDirectory(prefix="round101-test-") as folder:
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
            self.skipTest("unique round-101 witness has not yet been created")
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

    def test_12_registry_round100_frozen_and_static_boundaries(self):
        for relative, expected in ROUND100.items():
            self.assertEqual(sha((ROOT / relative).read_bytes()), expected, relative)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        claims, snapshot = registry["claims"], registry["snapshot"]
        self.assertIn(snapshot["through_round"], (100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120))
        previous_test_sha = sha((ROOT / "测试/test_branch01_independent_time_envelope.py").read_bytes())
        if snapshot["through_round"] == 100:
            self.assertEqual(snapshot["claim_count"], len(claims), 241)
            self.assertEqual(len(snapshot), 574)
            self.assertNotIn("round101_direct_predecessor_round", snapshot)
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 99)
            self.assertEqual(previous_test_sha, ROUND100_ORIGINAL_TEST)
        elif snapshot["through_round"] == 101:
            self.assertEqual(snapshot["claim_count"], len(claims), 243)
            self.assertEqual(len(snapshot), 591)
            self.assertEqual(snapshot["round101_direct_predecessor_round"], 100)
            self.assertEqual([row["id"] for row in claims], [f"B01-T{i:03d}" for i in range(1, 244)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 100)
            self.assertIsNotNone(ROUND100_COMPATIBLE_TEST)
            self.assertEqual(previous_test_sha, ROUND100_COMPATIBLE_TEST)
            self.assertTrue(snapshot["bounded_cost_local_value_shifted_time_equivalence_proved"])
            self.assertTrue(snapshot["positive_cost_stall_separates_local_and_shifted_recovery_from_T"])
            self.assertFalse(snapshot["shifted_time_modulus_replaces_extended_time_relative"])
            self.assertFalse(snapshot["local_value_shifted_time_exact_limsup_triples_classified"])
            for claim_id in ("B01-T242", "B01-T243"):
                row = claims[int(claim_id[-3:]) - 1]
                self.assertEqual(row["id"], claim_id)
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{"path": "见证/运输/branch01-local-value-shifted-time.json",
                                                     "sha256": EXPECTED_WITNESS}])
        elif snapshot["through_round"] == 102:
            self.assertEqual(snapshot["claim_count"], len(claims), 245)
            self.assertEqual(len(snapshot), 607)
            self.assertEqual(snapshot["round102_direct_predecessor_round"], 101)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 246)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 101)
            self.assertTrue(snapshot["positive_gap_fixed_cost_exact_transfer_iff_zero_residual_proved"])
            self.assertTrue(snapshot["cost_independent_universal_exact_transfer_iff_common_time_proved"])
            self.assertFalse(snapshot["independent_time_synchronization_exact_limsup_triples_classified"])
            self.assertFalse(snapshot["further_independent_time_projection_tower_authorized"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-independent-time-synchronization.json",
                    "sha256": "a2a053d93055b2bacfa00ef616063f67155df4c1c0f29e62fcf8298be519276f",
                }])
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
        self.assertEqual(sha((WORK / "round100-postrecord-seal-summary.json").read_bytes()),
                         "3590cd38806050f64f4ea1c0d493cd030981e59f9e05238819641d96018fb784")
        self.assertEqual(sha((WORK / "round100-postrecord-postseal-readback.json").read_bytes()),
                         "d64ac5a62b76358b12f2b8e526b3e99260e381a1e39cc8e35593e7683dbb8e7b")
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha((ROOT / "README.md").read_bytes()), ROOT_README)
        self.assertEqual(sha((ROOT / "src/typeb/transport/branch01_unified_observation_gateway.py").read_bytes()),
                         "83cfff0fd5ec6a432bf51401df0d504530939cc5659a4a01e0d53e765f23e767")
        legacy = {
            "测试/test_第100轮.py": "836c309f6dc3a0e54d3ca2a8c0f4e15c6bd38c2b7d7ab1ba5233f43f30c1fefe",
            "思维过程/第100轮-2026-12-02.md": "ad6b95e14f9c2e3a58e28d1d30e879a0fe9d0dac58a1d8cd98c9ffe660bf988c",
            "测试/test_第101轮.py": "7b07aa527a548325e136697b3f964ccded7417c8e6273e885bce819aa025a994",
            "思维过程/第101轮-2026-12-03.md": "8ac710cb4dc551ca69dcb2245bcd121175bc3b871a501ad288efcd5e07f93130",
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
