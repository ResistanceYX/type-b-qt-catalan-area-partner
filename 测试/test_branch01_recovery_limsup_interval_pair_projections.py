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
from typeb.transport import branch01_recovery_limsup_interval_pair_projections as subject

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT.parent
INDEPENDENT_PATH = ROOT / "测试/只读分支01第098轮恢复上极限坐标对投影验证.py"
THEOREM = ROOT / "文档/分支01/定理/横超射线值的恢复上极限坐标对投影与投影塔.md"
RECORD = ROOT / "思维过程/分支01/第098轮-2026-12-15.md"
REGISTRY = ROOT / "分支01/主张登记.yaml"
EXPECTED_WITNESS = "9ebadd94d3f0fb4e73aa5af6371aa57e849041d7a5f80379cb9114e7aca8caa8"
EXPECTED_NAMED_ROWS = "182566d513f8123296d9f15d5e606ea64853d3c96ea94f0473efbfc064ac9303"
EXPECTED_BOUNDARY_ROWS = "fe4288daee7e2c8d7d1cf84a5685fef1f7d85086bb22da6ac13dd4ff0e95171f"
EXPECTED_FINITE_ROWS = "fcddd0a3e0ce30628f45bdd43303f6d5700fef88f1d8ac2d940ce8b063ee0566"
EXPECTED_COMPATIBILITY_ROWS = "d148390d674ff220a7ccccca81469908ac3ccded5562d119b036fdd1cd59a2b2"
EXPECTED_PREFIX_ROWS = "e0f67686c7d6f5894a0c9cd0663298145aec7772a96042e1046842ce9f0b91f1"
EXPECTED_EXTERNAL_ROWS = "c11bfbff8aff4a1c6c07373570887c103b32b8b2f9d229cea34c7a796a0e8df0"
ROOT_README = "d76be3c8d8ab5ff6331529b3b8325edec02be49ad568c1ace923d156459cb9e6"
ROUND097 = {
    "src/typeb/transport/branch01_recovery_limsup_interval_projections.py": "2573ed6828c0582b9a51902320004f25d47547c60bf1cd1cc09674df56fb9a1d",
    "测试/只读分支01第097轮恢复上极限区间投影验证.py": "d4e242628fcd6ef31b1f48f8be878ccd7d40d8c96df62cd134d955550d076270",
    "文档/分支01/定理/横超射线值的恢复上极限区间投影与符号端点.md": "098fbc981700f35c38a03ac646f023c3063ecc15a535f4de238ffce94f772354",
    "思维过程/分支01/第097轮-2026-12-15.md": "0286a035437bd5766dacbab8c0b991a8122e9fa5609ea4d188d2755597e93da8",
    "见证/运输/branch01-recovery-limsup-interval-projections.json": subject.PREVIOUS_WITNESS_SHA256,
}
ROUND097_ORIGINAL_TEST = "b461ab962ff3a7fa65688020c4b6dd16aad86fcc4fc07f79b9332e8891be9511"
ROUND097_COMPATIBLE_TEST = "45ffaba9b90d04a3b8ef13e90cf552eac24de81aebae5da80ba4f5f54d661381"
ENV = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONPATH": str(ROOT / "src")}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load_independent():
    spec = importlib.util.spec_from_file_location("round098_test_independent", INDEPENDENT_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class RecoveryLimsupIntervalPairProjectionTests(unittest.TestCase):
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
        return completed.stdout

    def test_01_theorem_record_and_construction_boundaries(self):
        theorem = THEOREM.read_text(encoding="utf-8")
        for marker in ("B01-T236", "B01-T237", "三个坐标对投影", "\\Phi_m", "双singleton",
                       "所有坐标对成员仍不推出原三元组联合成员", "不自动开始第099轮"):
            self.assertIn(marker, theorem)
        record = RECORD.read_text(encoding="utf-8")
        for marker in ("开始分支01第098轮", "不自动开始第099轮", "NO_GIT_METADATA",
                       "主端、独立端、专项和唯一见证尚未完成", "93312次成员比较"):
            self.assertIn(marker, record)
        main_source = Path(subject.__file__).read_text(encoding="utf-8")
        independent_source = INDEPENDENT_PATH.read_text(encoding="utf-8")
        ast.parse(main_source); ast.parse(independent_source)
        self.assertEqual(main_source.count('WITNESS.open("xb")'), 1)
        self.assertEqual(main_source.count("def write_witness"), 1)
        for forbidden in ("from typeb", "import typeb", "def write_witness", "--write-witness", '.open("xb")'):
            self.assertNotIn(forbidden, independent_source)
        for source in (main_source, independent_source):
            for forbidden in ("scipy", "numpy", "sympy", "nsolve", "root_scalar"):
                self.assertNotIn(forbidden, source)
        self.assertFalse((ROOT / ".git").exists())

    def test_02_strict_interval_normalization_and_invalid_inputs(self):
        result = subject.analyze_input_bytes(subject.canonical_bytes(subject.sample_query()))
        self.assertEqual(result["schema"], subject.OUTPUT_SCHEMA)
        self.assertEqual(result["claim_ids"], ["B01-T236", "B01-T237"])
        self.assertTrue(result["joint_membership"]["member"])
        self.assertTrue(result["semantics"]["complete_numeric_coordinate_pair_projections_under_arbitrary_interval_boxes_computed"])
        normalized = subject.normalize_certificates({"A": None, "V": "2/4",
            "T": {"lower": "3/2", "upper": "infinity"}})
        self.assertEqual(normalized["A"], {"lower": "0", "upper": "infinity"})
        self.assertEqual(normalized["V"], {"lower": "1/2", "upper": "1/2"})
        invalid = self.audit["invalid_input_audit"]
        self.assertEqual(invalid["invalid_case_count"], 35)
        self.assertEqual(invalid["violation_count"], 0)
        self.assertTrue(all(row["rejected"] for row in invalid["rows"]))
        old = subject.previous.sample_query()
        with self.assertRaises(ValueError):
            subject.analyze_target(old)
        self.assertEqual(subject.from_previous_query(old)["schema"], subject.INPUT_SCHEMA)
        self.assertEqual(subject.from_round096_query(subject.region096.sample_query())["schema"], subject.INPUT_SCHEMA)
        for value in (0.5, "-1", "sqrt(2)", True, {"lower": "2", "upper": "1"}, {"lower": "0"}):
            with self.assertRaises((ValueError, TypeError, KeyError)):
                subject.normalize_interval(value)

    def test_03_named_complete_coordinate_pair_projections(self):
        named = self.audit["named_pair_projection_audit"]
        self.assertEqual(named["violation_count"], 0)
        self.assertEqual(named["rows_sha256"], EXPECTED_NAMED_ROWS)
        for key, value in {"named_case_count": 18, "consistent_case_count": 15,
                           "named_pair_shape_check_count": 54, "pair_projection_count": 54,
                           "projected_pair_value_check_count": 2646, "projected_pair_value_member_count": 265,
                           "projected_pair_realization_count": 265,
                           "pair_to_single_implication_check_count": 530,
                           "named_closed_slice_check_count": 5}.items():
            self.assertEqual(named["counts"][key], value, key)
        rows = {row["name"]: row for row in named["rows"]}
        self.assertTrue(all(not rows["all_free"]["pairs"][key]["empty"] for key in subject.PAIR_KEYS))
        self.assertTrue(all(rows["zero_absolute_positive_modulus_contradiction"]["pairs"][key]["empty"]
                            for key in subject.PAIR_KEYS))
        self.assertFalse(named["named_examples_replace_general_proof"])
        self.assertTrue(named["projected_pair_realization_is_not_joint_candidate_realization"])

    def test_04_exact_modulus_cap_and_closed_boundaries(self):
        boundary = self.audit["pair_boundary_audit"]
        self.assertEqual(boundary["violation_count"], 0)
        self.assertEqual(boundary["rows_sha256"], EXPECTED_BOUNDARY_ROWS)
        for key, value in {"minimum_order_count": 4, "cap_identity_check_count": 12,
                           "cap_monotonicity_check_count": 12, "finite_cap_strictness_check_count": 4,
                           "pair_boundary_family_count": 12, "pair_boundary_membership_check_count": 72}.items():
            self.assertEqual(boundary["counts"][key], value, key)
        for order in subject.ORDERS:
            power = Fraction(2) ** (order + 1)
            self.assertEqual(subject.modulus_cap("2", "0", order), 0)
            self.assertEqual(subject.modulus_cap("2", "infinity", order), power)
            self.assertEqual(subject.modulus_cap("2", "1/3", order), power / 7)
        self.assertFalse(boundary["numeric_root_finding_used"])
        self.assertFalse(boundary["solver_used"])

    def test_05_finite_pair_audit_is_not_general_proof(self):
        finite = self.audit["finite_pair_projection_audit"]
        self.assertEqual(finite["violation_count"], 0)
        self.assertEqual(finite["rows_sha256"], EXPECTED_FINITE_ROWS)
        for key, value in {"observation_count": 864, "consistent_observation_count": 712,
                           "joint_cell_decision_count": 14688, "pair_projection_count": 2592,
                           "pair_value_check_count": 127008, "pair_value_member_count": 16005,
                           "refined_nonempty_count": 16005, "joint_consistency_check_count": 864,
                           "pair_to_single_implication_check_count": 32010}.items():
            self.assertEqual(finite["counts"][key], value, key)
        self.assertTrue(finite["finite_pair_grid_is_not_general_proof"])
        self.assertFalse(finite["finite_grid_empty_converse_asserted"])
        self.assertFalse(finite["numeric_root_finding_used"])
        self.assertFalse(finite["solver_used"])

    def test_06_round097_compatibility_and_explicit_adapters(self):
        compatibility = self.audit["previous_pair_compatibility_audit"]
        self.assertEqual(compatibility["violation_count"], 0)
        self.assertEqual(compatibility["rows_sha256"], EXPECTED_COMPATIBILITY_ROWS)
        self.assertEqual(compatibility["counts"]["round097_named_result_count"], 18)
        self.assertEqual(compatibility["counts"]["preserved_field_check_count"], 144)
        self.assertEqual(compatibility["counts"]["explicit_round097_query_adapter_check_count"], 1)
        self.assertEqual(compatibility["counts"]["explicit_round096_two_step_adapter_check_count"], 1)
        old = subject.previous.sample_query()
        baseline = subject.previous.analyze_target(old)
        result = subject.analyze_target(subject.from_previous_query(old))
        self.assertEqual(result["possible_value_projections"], baseline["possible_value_projections"])
        self.assertEqual(result["joint_feasible_region"], baseline["joint_feasible_region"])
        self.assertFalse(compatibility["old_query_schema_directly_accepted"])
        self.assertTrue(compatibility["adapter_is_explicit_not_relaxed_parser"])

    def test_07_all_pair_members_do_not_imply_joint_membership(self):
        result = subject.analyze_target(subject.noncartesian_pair_query())
        membership = result["joint_membership"]
        self.assertFalse(membership["globally_feasible"])
        self.assertTrue(membership["certificate_satisfied"])
        self.assertFalse(membership["member"])
        pairs = result["candidate_pair_projections"]["pairs"]
        coordinates = result["candidate_coordinate_projections"]["coordinates"]
        self.assertEqual({key: pairs[key]["member"] for key in subject.PAIR_KEYS},
                         {"AV": True, "AT": True, "VT": True})
        self.assertTrue(all(coordinates[name]["member"] for name in subject.PROPERTIES))
        expected_thirds = {"AV": ("T", "10"), "AT": ("V", "1"), "VT": ("A", "4")}
        for pair in subject.PAIRS:
            key = "".join(pair)
            realization = pairs[key]["realization"]
            third, value = expected_thirds[key]
            self.assertEqual(realization["selected_limsup"][third], value)
            self.assertEqual(realization["analytic_limsup"], realization["selected_limsup"])
            self.assertTrue(realization["double_singleton_coordinate_filter_used"])
            self.assertFalse(realization["joint_candidate_member_semantics_reused"])
        tower = self.audit["projection_tower_and_noncartesian_audit"]
        self.assertEqual(tower["violation_count"], 0)
        self.assertFalse(tower["all_pair_membership_implies_joint_membership"])
        self.assertTrue(tower["different_pair_realizations_need_not_share_a_third_coordinate"])

    def test_08_projection_tower_answers_and_phase_slices(self):
        sample = subject.analyze_target(subject.sample_query())
        self.assertTrue(sample["joint_membership"]["member"])
        self.assertEqual([sample["answers"][name]["answer"] for name in subject.PROPERTIES], ["no", "no", "no"])
        equality = subject.analyze_target(subject.make_query(certificates={
            "A": "2", "V": "4", "T": {"lower": "1", "upper": "infinity"}}))
        pairs = equality["possible_pair_projections"]
        self.assertTrue(subject.pair_projection_contains(pairs["AV"], {"A": "2", "V": "4"}))
        self.assertTrue(subject.pair_projection_contains(pairs["AT"], {"A": "2", "T": "infinity"}))
        self.assertFalse(subject.pair_projection_contains(pairs["AT"], {"A": "2", "T": "1000"}))
        self.assertTrue(subject.pair_projection_contains(pairs["VT"], {"V": "4", "T": "infinity"}))
        self.assertFalse(subject.pair_projection_contains(pairs["VT"], {"V": "4", "T": "1000"}))
        contradiction = subject.analyze_target(subject.make_query(certificates={"A": "0", "V": "1", "T": None}))
        self.assertTrue(all(row["empty"] for row in contradiction["possible_pair_projections"].values()))
        self.assertEqual([contradiction["answers"][name]["answer"] for name in subject.PROPERTIES],
                         ["not_applicable"] * 3)

    def test_09_finite_prefix_and_external_permutation_boundary(self):
        prefixes = self.audit["finite_prefix_invariance_audit"]
        self.assertEqual(prefixes["violation_count"], 0)
        self.assertEqual(prefixes["rows_sha256"], EXPECTED_PREFIX_ROWS)
        self.assertEqual(prefixes["counts"]["prefixed_observation_count"], 72)
        self.assertEqual(prefixes["counts"]["semantic_invariance_check_count"], 720)
        external = self.audit["external_examples"]
        self.assertEqual(external["violation_count"], 0)
        self.assertEqual(external["rows_sha256"], EXPECTED_EXTERNAL_ROWS)
        self.assertEqual(external["counts"]["external_example_count"], 9)
        self.assertEqual(external["counts"]["component_certificate_candidate_and_pair_permutation_check_count"], 36)
        self.assertFalse(external["all_pair_membership_implies_joint_membership"])
        query = subject.sample_query()
        baseline = subject.analyze_target(query)
        changed = dict(query)
        changed["stages"] = [subject.stage([("a", 1000), ("b", 2000)], 3)] + query["stages"]
        result = subject.analyze_target(changed)
        self.assertEqual(result["possible_pair_projections"], baseline["possible_pair_projections"])
        self.assertEqual(result["candidate_pair_projections"], baseline["candidate_pair_projections"])
        self.assertEqual(result["joint_feasible_region"], baseline["joint_feasible_region"])

    def test_10_independent_full_audit_byte_equality(self):
        independent = load_independent()
        other = independent.build_audit()
        self.assertEqual(independent.canonical_bytes(other), subject.canonical_bytes(self.audit))
        self.assertEqual(independent.canonical_bytes(independent.audit_payload(other)),
                         subject.canonical_bytes(subject.audit_payload(self.audit)))
        self.assertEqual(self.audit["status"], "PASS")
        self.assertEqual(self.audit["violation_count"], 0)
        self.assertEqual(len(subject.canonical_bytes(self.audit)), 809366)
        self.assertEqual(sha(subject.canonical_bytes(self.audit)), EXPECTED_WITNESS)
        print("FULL_AUDIT_EQUAL", independent.canonical_bytes(other) == subject.canonical_bytes(self.audit))

    def test_11_external_routes_unique_witness_and_read_only_replay(self):
        raw = subject.canonical_bytes(subject.sample_query())
        expected = subject.canonical_bytes(subject.analyze_input_bytes(raw)) + b"\n"
        with tempfile.TemporaryDirectory(prefix="round098-test-") as folder:
            path = Path(folder) / "input.json"
            path.write_bytes(raw)
            outputs = [self.run_cli(Path(subject.__file__), "--analyze", path),
                       self.run_cli(INDEPENDENT_PATH, "--analyze", path),
                       self.run_cli(Path(subject.__file__), "--analyze", "-", raw=raw),
                       self.run_cli(INDEPENDENT_PATH, "--analyze", "-", raw=raw)]
        self.assertEqual(len(set(outputs)), 1)
        self.assertEqual(outputs[0], expected)
        self.assertEqual(len(outputs[0]), 31309)
        self.assertEqual(sha(outputs[0][:-1]), "e1fb54273526481549822b1f2497675ad7c7966268de6f1876af4f564b363666")
        decoded = json.loads(outputs[0])
        self.assertEqual(decoded["finite_prefix"]["stage_count"], 4)
        self.assertTrue(decoded["joint_membership"]["member"])
        self.assertEqual(decoded["joint_feasible_region"]["cell_keys"], ["AFVFTF", "AIVFTF"])
        self.assertTrue(decoded["semantics"]["possible_pair_projections_are_exhaustive"])
        if not subject.WITNESS.exists():
            self.skipTest("unique round-098 witness has not yet been created")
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

    def test_12_registry_round097_frozen_and_static_boundaries(self):
        for relative, expected in ROUND097.items():
            self.assertEqual(sha((ROOT / relative).read_bytes()), expected, relative)
        registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))
        claims, snapshot = registry["claims"], registry["snapshot"]
        self.assertIn(snapshot["through_round"], (97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120))
        if snapshot["through_round"] == 97:
            self.assertEqual(snapshot["claim_count"], len(claims), 235)
            self.assertEqual(len(snapshot), 526)
            self.assertNotIn("round098_direct_predecessor_round", snapshot)
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 96)
            self.assertEqual(sha((ROOT / "测试/test_branch01_recovery_limsup_interval_projections.py").read_bytes()),
                             ROUND097_ORIGINAL_TEST)
        elif snapshot["through_round"] == 98:
            self.assertEqual(snapshot["claim_count"], len(claims), 237)
            self.assertEqual(len(snapshot), 542)
            self.assertEqual(snapshot["round098_direct_predecessor_round"], 97)
            self.assertEqual([row["id"] for row in claims], [f"B01-T{i:03d}" for i in range(1, 238)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 97)
            self.assertEqual(sha((ROOT / "测试/test_branch01_recovery_limsup_interval_projections.py").read_bytes()),
                             ROUND097_COMPATIBLE_TEST)
            self.assertTrue(snapshot["recovery_limsup_interval_pair_projection_formulas_complete"])
            self.assertFalse(snapshot["recovery_limsup_interval_all_pair_membership_implies_joint"])
            for claim_id in ("B01-T236", "B01-T237"):
                row = claims[int(claim_id[-3:]) - 1]
                self.assertEqual(row["id"], claim_id)
                self.assertFalse(row["reads_target_coefficients"]); self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{"path": "见证/运输/branch01-recovery-limsup-interval-pair-projections.json",
                                                     "sha256": EXPECTED_WITNESS}])
        elif snapshot["through_round"] == 99:
            self.assertEqual(snapshot["claim_count"], len(claims), 239)
            self.assertEqual(snapshot["round099_direct_predecessor_round"], 98)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 240)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 98)
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-recovery-limsup-realization-fibers.json",
                    "sha256": "6a2eece172e7f663aca764c488247161f00dd2540f2a2a2be888db249e2a3dc1",
                }])
        elif snapshot["through_round"] == 100:
            self.assertEqual(snapshot["claim_count"], len(claims), 241)
            self.assertEqual(snapshot["round100_direct_predecessor_round"], 99)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 242)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 99)
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-independent-time-envelope.json",
                    "sha256": "3597af436c7897698711cd26cc60d63502bd9f9d8ec0f536825da874886120f9",
                }])
        elif snapshot["through_round"] == 101:
            self.assertEqual(snapshot["claim_count"], len(claims), 243)
            self.assertEqual(len(snapshot), 591)
            self.assertEqual(snapshot["round101_direct_predecessor_round"], 100)
            self.assertEqual([row["id"] for row in claims],
                             [f"B01-T{i:03d}" for i in range(1, 244)])
            self.assertEqual(len({row["witnesses"][0]["path"] for row in claims}), 100)
            self.assertTrue(snapshot["bounded_cost_local_value_shifted_time_equivalence_proved"])
            self.assertTrue(snapshot["positive_cost_stall_separates_local_and_shifted_recovery_from_T"])
            self.assertFalse(snapshot["shifted_time_modulus_replaces_extended_time_relative"])
            self.assertFalse(snapshot["local_value_shifted_time_exact_limsup_triples_classified"])
            for row in claims[-2:]:
                self.assertFalse(row["reads_target_coefficients"])
                self.assertFalse(row["solver_used"])
                self.assertEqual(row["witnesses"], [{
                    "path": "见证/运输/branch01-local-value-shifted-time.json",
                    "sha256": "649c65a31aaf42fb1eb70ff829b86360664a857c083c8c567c75e47e971beed7",
                }])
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
        self.assertEqual(sha((WORK / "round097-seal-summary.json").read_bytes()),
                         "c734233f78438a205d227d063abde0d1f56a27df1d47b766128d1762dc26b1d7")
        self.assertEqual(sha((WORK / "round097-seal-summary02.json").read_bytes()),
                         "80692afca8875018d8e976b38207ee8745925a1b3eb0a82956cb85d4f50af8f0")
        self.assertEqual(sha((WORK / "round097-postseal-readback.json").read_bytes()),
                         "f9ed952e34f70abaade094b931e77552ea1d00919cf18b98946e017c46ab3748")
        self.assertFalse((ROOT / ".git").exists())
        self.assertEqual(sha((ROOT / "README.md").read_bytes()), ROOT_README)
        self.assertEqual(sha((ROOT / "src/typeb/transport/branch01_unified_observation_gateway.py").read_bytes()),
                         "83cfff0fd5ec6a432bf51401df0d504530939cc5659a4a01e0d53e765f23e767")
        expected_boundaries = {
            "closed_extended_interval_and_one_sided_certificates_covered": True,
            "complete_numeric_coordinate_pair_projections_under_interval_boxes_covered": True,
            "projected_rational_and_infinite_pairs_have_explicit_realizations": True,
            "all_real_pairs_in_projected_regions_covered_by_real_parameter_proof": True,
            "single_projections_are_images_of_pair_projections": True,
            "finite_prefix_alone_proves_exact_limsup": False,
            "finite_grid_proves_pair_projection_or_emptiness": False,
            "arbitrary_real_exact_interval_endpoints_accepted": False,
            "arbitrary_real_exact_pair_candidates_accepted": False,
            "open_interval_certificates_accepted": False,
            "joint_region_is_pair_or_single_cartesian_product": False,
            "all_pair_members_imply_original_joint_candidate_member": False,
            "arbitrary_real_orders_covered": False,
            "infinite_component_families_covered": False,
            "independent_component_times_synchronized": False,
            "round066_formal_objects_created": False,
        }
        self.assertEqual(self.audit["boundaries"], expected_boundaries)
        caches = list(ROOT.rglob("__pycache__")) + list(ROOT.rglob("*.pyc"))
        self.assertEqual(caches, [])
        future, formal66 = [], []
        for base in ("src", "测试", "文档", "思维过程", "见证"):
            for path in (ROOT / base).rglob("*"):
                if not path.is_file():
                    continue
                relative = str(path.relative_to(ROOT))
                branch01_future = ("100" in path.name or "round100" in path.name) and (
                    "branch01" in path.name.lower() or "分支01" in relative)
                if branch01_future:
                    future.append(path)
                if "066" in path.name or "round066" in path.name:
                    formal66.append(path)
        self.assertEqual(future, [])
        self.assertEqual(formal66, [])
        self.assertTrue((ROOT / "测试/test_第100轮.py").is_file())
        self.assertTrue((ROOT / "思维过程/第100轮-2026-12-02.md").is_file())


if __name__ == "__main__":
    unittest.main()
