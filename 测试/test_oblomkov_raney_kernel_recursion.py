#!/usr/bin/env python3
from __future__ import annotations

import collections
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import yaml

from typeb.transport import oblomkov_raney_kernel_recursion as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-kernel-recursion.json"
INDEPENDENT = ROOT / "测试" / "只读OblomkovRaney核递归验证.py"
MODULE = ROOT / "src/typeb/transport/oblomkov_raney_kernel_recursion.py"
PREVIOUS_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-two-particle-window.json"
PREVIOUS_MODULE = ROOT / "src/typeb/transport/oblomkov_raney_two_particle_window.py"
PREVIOUS_INDEPENDENT = ROOT / "测试" / "只读Oblomkov两块最小Raney窗口验证.py"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-window-defect.json"
OLDER_WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-three-raney.json"
OLDEST_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-block-operator.json"
EXPECTED_WITNESS_SHA256 = "a8b5303d933f9fcf8ae104f5b19d48864eb37f4ab310c6e1951dbe35fbffdb61"
EXPECTED_MODULE_SHA256 = "2fdbd6775e4696e83bd5ec496ea813a3e1552e28c0f69577222d6c4eddaaa3b4"
EXPECTED_INDEPENDENT_SHA256 = "77bbd5b1a1c6d0d20619393cc81e577c77056110ceb0a095296a1a0972ffc2b5"
EXPECTED_PREVIOUS_SHA256 = "269c3f2fafdc971d3497d92610087d6fbec7a63537e6c8aec99403ddc34974a9"
EXPECTED_PREVIOUS_MODULE_SHA256 = "acf2714cab1841b0efbc34c0ba001a6f48a3dcfad7df5aaf03e5e4be8ceed19a"
EXPECTED_PREVIOUS_INDEPENDENT_SHA256 = "3fae632804715567c3f09ef90ebd00e359ede060a99abddf1945366f7cf6cead"
EXPECTED_OLD_SHA256 = "3905b1b0ba1ee8981bac353d2e91f8956ea7857ff5684e7db2d03741cfb2dc27"
EXPECTED_OLDER_SHA256 = "31655baa9874b73c3651889498fe32c80d2d47e6416d4faa264e4e45305b5bcb"
EXPECTED_OLDEST_SHA256 = "7af2f6f18e23c461347c53b83ddff8efb84cc4aa0b755aae07bc310b57f95cb1"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def direct_defect(d: int, offsets, total: int, exterior) -> collections.Counter:
    alpha = collections.Counter()
    returned = collections.Counter()
    for inside in transport.factor_configurations(len(offsets), total):
        factors = transport.offset_factors(d, offsets, inside, exterior)
        left, right = transport.marked_polynomials(d, factors)
        word = transport.raney_rebuild(factors)
        assert transport.statistics(word)["U"] == transport.configuration_U(d, factors)
        alpha.update(left)
        returned.update(right)
    return transport.signed_difference(alpha, returned)


class Round236Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_hashes_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 84556)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(PREVIOUS_WITNESS), EXPECTED_PREVIOUS_SHA256)
        self.assertEqual(sha256(PREVIOUS_MODULE), EXPECTED_PREVIOUS_MODULE_SHA256)
        self.assertEqual(sha256(PREVIOUS_INDEPENDENT), EXPECTED_PREVIOUS_INDEPENDENT_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_SHA256)
        self.assertEqual(sha256(OLDER_WITNESS), EXPECTED_OLDER_SHA256)
        self.assertEqual(sha256(OLDEST_WITNESS), EXPECTED_OLDEST_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (236, 242))
        self.assertEqual(metadata["kernel_formula_proved_through_k"], 5)
        self.assertEqual(metadata["natural_window_identities_proved_through_k"], 5)
        self.assertEqual(metadata["marked_return_polynomial_equality_proved_through_total_semicount"], 5)
        self.assertTrue(metadata["three_particle_natural_window_identity_proved"])
        self.assertTrue(metadata["conditional_recursive_interface_theorem_proved"])
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "external_symbolic_package_used_in_certificate",
                    "old_formal_witnesses_modified", "github_uploaded",
                    "update_package_created", "full_repository_tests_run", "next_round_started",
                    "natural_area_partner_constructed", "original_problem_solved",
                    "general_marginal_theorem_proved", "U_depth_recurrence_proved",
                    "general_q_Raney_identities_proved", "general_recursive_interface_proved",
                    "arbitrary_k_kernel_formula_proved", "arbitrary_particle_window_law_proved",
                    "general_marked_return_polynomial_equality_proved",
                    "arbitrary_k_inclusion_minimality_proved",
                    "old_position_necessity_for_arbitrary_k_proved"):
            self.assertFalse(metadata[key])

    def test_02_five_stable_kernel_certificates_collapse_to_two_terms(self) -> None:
        expected = {1: (2, 2, 2), 2: (14, 12, 4), 3: (110, 88, 6),
                    4: (910, 700, 8), 5: (7752, 5814, 10)}
        self.assertEqual(len(self.result["kernel_certificates"]), 5)
        for row in self.result["kernel_certificates"]:
            k = row["k"]
            stable = row["stable_branch"]
            rows, residuals, bound = expected[k]
            self.assertEqual(stable["configuration_row_count"], rows)
            self.assertEqual(stable["raw_signed_residual_count"], residuals)
            self.assertEqual(stable["maximum_internal_coordinate_constant"], bound)
            self.assertEqual(stable["symbolic_direct_weight_match_count"], rows)
            self.assertEqual(stable["symbolic_direct_regression_depth"], 2 * k)
            self.assertEqual(stable["kernel_relative_constant"], -k * (k - 1))
            self.assertEqual(stable["compressed_form_count"], 2)
            forms = stable["compressed_forms"]
            self.assertEqual([form["coefficient"] for form in forms], [1, -1])
            self.assertEqual(forms[0]["external_coordinate_linear_form"], [])
            self.assertEqual(forms[1]["external_coordinate_linear_form"],
                             [["L", k + 2, 1], ["R", k + 1, 1]])
            self.assertEqual(forms, stable["expected_forms"])
            self.assertTrue(stable["arbitrary_exterior_linear_forms_retained"])
            self.assertFalse(stable["finite_exterior_enumeration_used"])
            self.assertFalse(stable["finite_interpolation_used"])
            self.assertTrue(row["arbitrary_depth_and_arbitrary_exterior_proved"])
            self.assertFalse(row["arbitrary_k_generalization_proved"])

    def test_03_all_low_depth_branches_and_nonexistent_boundary_domains(self) -> None:
        expected = {
            1: [(2, 2)], 2: [(9, 10), (14, 12), (14, 12)],
            3: [(28, 40), (75, 70), (110, 88), (110, 88), (110, 88)],
            4: [(90, 150), (275, 308), (637, 546), (910, 700),
                (910, 700), (910, 700), (910, 700)],
            5: [(297, 550), (1001, 1274), (2548, 2520), (5508, 4488),
                (7752, 5814), (7752, 5814), (7752, 5814), (7752, 5814), (7752, 5814)],
        }
        count = 0
        for row in self.result["kernel_certificates"]:
            k = row["k"]
            low = row["low_depth_branches"]
            self.assertEqual([entry["d"] for entry in low], list(range(1, 2 * k)))
            self.assertEqual([(entry["configuration_row_count"],
                               entry["raw_signed_residual_count"]) for entry in low], expected[k])
            for entry in low:
                count += 1
                d = entry["d"]
                self.assertEqual(entry["direct_word_weight_and_residual_match_count"],
                                 entry["configuration_row_count"])
                self.assertEqual(entry["compressed_form_count"], 0 if d < k else 2)
                self.assertEqual(entry["zero_kernel_when_both_new_boundaries_are_absent"], d < k)
                self.assertEqual(entry["existing_new_boundaries"],
                                 {"L": d >= k + 1, "T": d >= k})
                if d < k:
                    self.assertEqual(entry["boundary_chi_vector"], [])
                elif d == k:
                    self.assertEqual(entry["boundary_chi_vector"], [["R", k + 1, 1]])
                else:
                    self.assertEqual(entry["boundary_chi_vector"],
                                     [["L", k + 2, 1], ["R", k + 1, 1]])
                self.assertEqual(entry["compressed_forms"], entry["expected_forms"])
                self.assertTrue(entry["arbitrary_exterior_linear_forms_retained"])
                self.assertFalse(entry["finite_exterior_enumeration_used"])
        self.assertEqual(count, 25)
        self.assertEqual(self.result["evidence_summary"]["low_depth_certificate_count"], 25)
        vector = transport.reachable_external_targets(1, (-1, 0), ("10", ""), 1)
        self.assertFalse(any(entry[0] == "L" for entry in vector))

    def test_04_direct_old_window_defects_match_actual_coordinate_sums(self) -> None:
        defect = direct_defect(4, (-2, -1, 0, 1), 2, {2: "10"})
        self.assertEqual(defect, collections.Counter({16 * 0 + 4 ** 2 + 6 * 4 - 6: 1,
                                                       4 ** 2 + 6 * 4 - 5: -1}))
        left = direct_defect(7, (-3, -2, -1, 0, 1, 2), 3, {-4: "10"})
        right = direct_defect(7, (-3, -2, -1, 0, 1, 2), 3, {3: "10"})
        self.assertEqual(left, collections.Counter({92: 1, 93: -1}))
        self.assertEqual(right, collections.Counter({93: 1, 94: -1}))
        self.assertNotEqual(left, right)
        self.assertIn("完整余深度三定理不能直接处理非空外部",
                      (ROOT / "文档/定理/OblomkovRaney核缺陷与五层递归.md").read_text())

    def test_05_extension_induction_and_conditional_scope(self) -> None:
        recursion = self.result["natural_recursion_certificate"]
        self.assertEqual(recursion["proved_natural_identity_orders"], [1, 2, 3, 4, 5])
        self.assertEqual(recursion["extended_window_identities_through_total_semicount"], 5)
        for row in recursion["induction_rows"]:
            k = row["k"]
            splits = row["boundary_mass_splits"]
            self.assertEqual(len(splits), k + 1)
            self.assertIn("kernel formula", splits[0]["method"])
            for split in splits[1:]:
                old_mass = split["old_window_total_semicount"]
                self.assertLess(old_mass, k)
                self.assertEqual(split["lower_natural_window"], f"Omega_{old_mass}")
                self.assertEqual(split["contained_in_old_window"], f"Omega_{k - 1}")
        self.assertTrue(recursion["conditional_general_marked_return_equality"])
        self.assertFalse(recursion["unconditional_general_marked_return_equality_proved"])
        self.assertFalse(recursion["equality_with_Q_m_d_plus_Q_m_d_plus_1_follows"])
        self.assertFalse(recursion["four_branch_recurrence_follows"])
        self.assertFalse(recursion["arbitrary_k_natural_identity_proved"])

    def test_06_six_cycles_two_cross_repairs_and_orbit_slopes(self) -> None:
        structure = self.result["two_particle_structure_certificate"]
        self.assertEqual(structure["central_cycle_pair_count"], 6)
        self.assertEqual(structure["cross_repair_pair_count"], 2)
        self.assertEqual(len(structure["eight_pair_weight_rows"]), 8)
        self.assertTrue(all(row["exact_weight_identity"]
                            for row in structure["eight_pair_weight_rows"]))
        self.assertEqual([(row["D"], row["positive_state_r"], row["positive_component_s"])
                          for row in structure["central_primitive_cycle_rows"]],
                         [("1010", 2, 1), ("1010", 2, 1), ("110010", 2, 1),
                          ("101010", 2, 1), ("101010", 3, 1), ("101010", 3, 2)])
        for row in structure["central_primitive_cycle_rows"]:
            self.assertTrue(row["primitive_cycle_word_and_weight_law_checked"])
            self.assertTrue(row["exact_pair_generated"])
        self.assertTrue(structure["cross_repair_targets_are_swapped"])
        for row in structure["cross_repair_rows"]:
            self.assertFalse(row["natural_cycle_weight_matches"])
            self.assertTrue(row["cross_repair_weight_matches"])
            self.assertNotEqual(row["source_exponent_c_l_q"], row["natural_target_exponent_c_l_q"])
            self.assertEqual(row["source_exponent_c_l_q"], row["actual_target_exponent_c_l_q"])
        slopes = structure["orbit_slope_diagnostics"]
        self.assertEqual([row["H_is_constant"] for row in slopes], [True, True, False, False])
        self.assertEqual(slopes[2]["successive_H_constant_jumps"], [1])
        self.assertEqual(slopes[3]["successive_H_constant_jumps"], [-1])
        self.assertFalse(structure["arbitrary_particle_pairing_theorem_claimed"])

    def test_07_four_end_ordinary_and_optimized_readonly_replay(self) -> None:
        env = dict(os.environ, PYTHONPATH="src", PYTHONDONTWRITEBYTECODE="1")
        outputs = []
        for optimized in (False, True):
            prefix = [sys.executable] + (["-O"] if optimized else [])
            outputs.append(subprocess.check_output(
                prefix + ["-m", "typeb.transport.oblomkov_raney_kernel_recursion"],
                cwd=ROOT, env=env))
            outputs.append(subprocess.check_output(
                prefix + [str(INDEPENDENT)], cwd=ROOT, env=env))
        self.assertEqual(outputs, [self.raw] * 4)

    def test_08_overwrite_tamper_source_and_document_boundaries(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "witness.json"
            transport.write_new(self.result, target)
            self.assertEqual(target.read_bytes(), self.raw)
            with self.assertRaises(transport.VerificationError):
                transport.write_new(self.result, target)
            changed = json.loads(self.raw)
            changed["metadata"]["arbitrary_k_kernel_formula_proved"] = True
            target.write_bytes(transport.canonical_bytes(changed))
            with mock.patch.object(transport, "build_analysis", return_value=self.rebuilt):
                with self.assertRaises(transport.VerificationError):
                    transport.verify_witness(target)
        main_source = MODULE.read_text()
        independent_source = INDEPENDENT.read_text()
        for forbidden in ("load_targets", "milp", "sympy", "--force"):
            self.assertNotIn(forbidden, main_source)
        self.assertNotIn("from typeb", independent_source)
        self.assertNotIn("import typeb", independent_source)
        document = (ROOT / "文档/定理/OblomkovRaney核缺陷与五层递归.md").read_text()
        for phrase in ("定理242.1", "定理242.2", "定理242.3", "定理242.4", "定理242.5",
                       "六对中心本原循环＋两对交叉修复", "任意 \\(k\\) 核公式仍只是候选",
                       "不自动开始第237轮", "不集中执行全仓测试", "外部目标线性形式"):
            self.assertIn(phrase, document)

    def test_09_scope_does_not_overclaim_arbitrary_k_or_target_formula(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["stable_certificate_rows"], [2, 14, 110, 910, 7752])
        self.assertEqual(summary["stable_raw_signed_residuals"], [2, 12, 88, 700, 5814])
        self.assertEqual(summary["stable_compressed_form_counts"], [2, 2, 2, 2, 2])
        self.assertTrue(summary["arbitrary_k_kernel_remains_conjectural"])
        self.assertTrue(summary["general_q_Raney_candidates_remain_unproved"])
        self.assertTrue(summary["finite_computation_is_not_arbitrary_k_proof"])
        self.assertFalse(summary["arbitrary_exterior_enumeration_used_in_any_kernel_certificate"])
        boundary = self.result["scope_boundary"]
        self.assertIn("only for 1<=k<=5", boundary)
        self.assertIn("still-unproved all-k kernel formula", boundary)
        self.assertIn("would not by itself identify", boundary)
        self.assertIn("round 237", boundary)

    def test_10_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 236)
        self.assertEqual(len(registry["claims"]), 187)
        self.assertEqual([row["id"] for row in registry["claims"][-5:]],
                         ["T469", "T470", "T471", "T472", "T473"])
        for claim in registry["claims"][-5:]:
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        for identifier in ("T466", "T467", "T468"):
            previous = next(row for row in registry["claims"] if row["id"] == identifier)
            self.assertEqual(previous["witnesses"][0]["sha256"], EXPECTED_PREVIOUS_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计487条", readme)
        self.assertIn("第236轮", readme)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("OblomkovRaney核缺陷与五层递归.md", index)
        reproduction = (ROOT / "文档/复现02.md").read_text(encoding="utf-8")
        self.assertIn("第236轮聚焦验收记录", reproduction)
        overview = (ROOT / "成果02.md").read_text(encoding="utf-8")
        self.assertIn("T469—T473", overview)


if __name__ == "__main__":
    unittest.main()
