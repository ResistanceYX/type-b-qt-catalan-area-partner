#!/usr/bin/env python3
from __future__ import annotations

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

from typeb.transport import oblomkov_raney_two_particle_window as transport

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-two-particle-window.json"
INDEPENDENT = ROOT / "测试" / "只读Oblomkov两块最小Raney窗口验证.py"
MODULE = ROOT / "src/typeb/transport/oblomkov_raney_two_particle_window.py"
PREVIOUS_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-window-defect.json"
OLD_WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-three-raney.json"
OLDER_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-block-operator.json"
EXPECTED_WITNESS_SHA256 = "269c3f2fafdc971d3497d92610087d6fbec7a63537e6c8aec99403ddc34974a9"
EXPECTED_MODULE_SHA256 = "acf2714cab1841b0efbc34c0ba001a6f48a3dcfad7df5aaf03e5e4be8ceed19a"
EXPECTED_INDEPENDENT_SHA256 = "3fae632804715567c3f09ef90ebd00e359ede060a99abddf1945366f7cf6cead"
EXPECTED_PREVIOUS_SHA256 = "3905b1b0ba1ee8981bac353d2e91f8956ea7857ff5684e7db2d03741cfb2dc27"
EXPECTED_OLD_SHA256 = "31655baa9874b73c3651889498fe32c80d2d47e6416d4faa264e4e45305b5bcb"
EXPECTED_OLDER_SHA256 = "7af2f6f18e23c461347c53b83ddff8efb84cc4aa0b755aae07bc310b57f95cb1"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Round235Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = WITNESS.read_bytes()
        cls.result = json.loads(cls.raw)
        cls.rebuilt = transport.build_analysis()

    def test_01_unique_witness_hashes_metadata_and_complete_rebuild(self) -> None:
        self.assertEqual(self.raw, transport.canonical_bytes(self.result))
        self.assertEqual(self.rebuilt, self.result)
        self.assertEqual(len(self.raw), 202572)
        self.assertEqual(sha256(WITNESS), EXPECTED_WITNESS_SHA256)
        self.assertEqual(sha256(MODULE), EXPECTED_MODULE_SHA256)
        self.assertEqual(sha256(INDEPENDENT), EXPECTED_INDEPENDENT_SHA256)
        self.assertEqual(sha256(PREVIOUS_WITNESS), EXPECTED_PREVIOUS_SHA256)
        self.assertEqual(sha256(OLD_WITNESS), EXPECTED_OLD_SHA256)
        self.assertEqual(sha256(OLDER_WITNESS), EXPECTED_OLDER_SHA256)
        metadata = self.result["metadata"]
        self.assertEqual((metadata["round"], metadata["section"]), (235, 241))
        self.assertTrue(metadata["two_particle_six_window_identity_proved"])
        self.assertTrue(metadata["inclusion_minimal_universal_two_particle_window_characterized"])
        for key in ("construction_reads_target_coefficients", "target_file_read",
                    "saved_target_compared", "solver_used",
                    "external_symbolic_package_used_in_certificate",
                    "old_formal_witnesses_modified", "github_uploaded",
                    "update_package_created", "full_repository_tests_run", "next_round_started",
                    "natural_area_partner_constructed", "original_problem_solved",
                    "general_marginal_theorem_proved", "U_depth_recurrence_proved",
                    "general_q_Raney_identities_proved",
                    "every_universal_window_contains_the_six_window_proved",
                    "minimum_cardinality_over_arbitrary_window_shapes_proved",
                    "arbitrary_particle_window_law_proved", "general_recursive_interface_proved"):
            self.assertFalse(metadata[key])

    def test_02_closed_configuration_census_and_eight_pair_weights(self) -> None:
        certificate = transport.symbolic_pairing_certificate()
        self.assertEqual(certificate["configuration_count"], 27)
        self.assertEqual(certificate["individually_cancelling_configuration_count"], 14)
        self.assertEqual(certificate["active_configuration_count"], 13)
        self.assertEqual(certificate["matched_signed_term_count"], 16)
        self.assertEqual(certificate["pair_count"], 8)
        self.assertEqual(certificate["maximum_internal_coordinate_constant"], 4)
        self.assertTrue(certificate["active_signed_terms_match_pair_specs"])
        self.assertTrue(certificate["symbolic_defect_is_zero"])
        configurations = list(transport.factor_configurations(6, 2))
        inactive = [config for config in configurations if not config[2] and not config[3]]
        active = [config for config in configurations if config[2] or config[3]]
        self.assertEqual((len(configurations), len(inactive), len(active)), (27, 14, 13))
        self.assertEqual(set(active), set(transport.CONFIG.values()))
        expected = [
            ("left_boundary", [-5, 4, 1], [-6, 4, 1], 0, 1),
            ("right_boundary", [-4, 4, 1], [-5, 4, 1], 0, 1),
            ("primitive_R_to_PC", [-3, 4, 1], [-4, 4, 1], 0, 1),
            ("P_and_S_exchange", [-2, 4, 1], [-3, 4, 1], 0, 1),
            ("primitive_C_to_RS", [-1, 4, 1], [-2, 4, 1], 0, 1),
            ("split_R_first", [0, 4, 1], [-1, 4, 1], 0, 1),
            ("split_R_second", [1, 4, 1], [-1, 4, 1], 0, 2),
            ("split_C_second", [1, 4, 1], [0, 4, 1], 1, 2),
        ]
        self.assertEqual(len(certificate["rows"]), len(expected))
        for row, wanted in zip(certificate["rows"], expected):
            name, left, right, alpha, beta = wanted
            self.assertEqual((row["pair"], row["left_U_c_l_q"], row["right_U_c_l_q"],
                              row["alpha"], row["beta"]), wanted)
            left_c, left_l, left_q = left
            right_c, right_l, right_q = right
            self.assertEqual((left_l, left_q), (right_l, right_q))
            self.assertEqual(left_c - right_c, beta - alpha)
            self.assertTrue(row["symbolic_weight_identity"])

    def test_03_exterior_coordinate_barrier_and_finite_replay_scope(self) -> None:
        certificate = self.result["symbolic_eight_pair_certificate"]
        self.assertTrue(certificate["arbitrary_exterior_cross_difference_vanishes"])
        for row in certificate["rows"]:
            self.assertLessEqual(row["left_max_differing_constant"], 4)
            self.assertLessEqual(row["right_max_differing_constant"], 3)
            self.assertEqual(row["left_external_minimum_constant"], 5)
            self.assertEqual(row["right_external_minimum_constant"], 4)
        replay = self.result["arbitrary_exterior_finite_replay"]
        self.assertEqual(replay["depths"], [3, 4, 5, 6])
        self.assertEqual(replay["maximum_exterior_semicount"], 3)
        self.assertEqual(replay["certificate_count"], 348)
        self.assertEqual(len(replay["certificates"]), 348)
        self.assertTrue(replay["all_identities_hold"])
        self.assertTrue(replay["finite_replay_not_arbitrary_exterior_proof"])
        for row in replay["certificates"]:
            self.assertEqual(row["configuration_count"], 27)
            self.assertEqual(row["matched_pair_count"], 8)
            self.assertEqual(row["defect"], [])
        for d, exterior in ((6, {-4: "1100", 3: "1010"}),
                            (8, {-8: "1010", 8: "1100"})):
            row = transport.direct_pairing_certificate(d, exterior)
            self.assertEqual(row["defect"], [])
            self.assertEqual(row["matched_signed_term_count"], 16)

    def test_04_direct_sufficiency_bases_and_low_depths(self) -> None:
        base = self.result["depth_three_direct_pairing_base"]
        self.assertEqual(base["d"], 3)
        self.assertEqual(base["configuration_count"], 27)
        self.assertEqual(base["individually_cancelling_configuration_count"], 14)
        self.assertEqual(base["active_configuration_count"], 13)
        self.assertEqual(base["matched_signed_term_count"], 16)
        self.assertEqual(base["defect"], [])
        low = self.result["low_depth_full_window_bases"]
        self.assertEqual([row["d"] for row in low], [1, 2])
        self.assertEqual([len(row["omission_certificates"]) for row in low], [3, 5])
        for row in low:
            self.assertTrue(row["identity_holds"])
            self.assertEqual(row["alpha_marked"], row["return_marked"])
            for omitted in row["omission_certificates"]:
                self.assertTrue(omitted["nonzero"])
                self.assertTrue(omitted["defect"])
        regressions = self.result["symbolic_pair_regressions"]
        self.assertEqual([row["d"] for row in regressions], list(range(4, 10)))
        for row in regressions:
            self.assertTrue(row["eight_pair_identities_hold"])
            self.assertEqual(row["empty_exterior_defect"], [])

    def test_05_six_symbolic_necessity_formulas_and_coordinate_bounds(self) -> None:
        certificates = self.result["two_particle_necessity"]["symbolic_certificates_d_ge_5"]
        self.assertEqual([row["omitted_offset"] for row in certificates], list(transport.OFFSETS))
        for row in certificates:
            self.assertEqual(row["row_count"], 20)
            self.assertLessEqual(row["maximum_coordinate_constant"], 5)
            self.assertTrue(row["nonzero"])
            self.assertEqual(row["actual_relative_defect"], row["expected_relative_defect"])
            self.assertTrue(row["actual_relative_defect"])
            self.assertFalse(row["finite_interpolation_used"])
        center = certificates[3]
        self.assertEqual(center["omitted_offset"], 0)
        self.assertEqual(center["base"], "d^2+4d")
        self.assertEqual(center["actual_relative_defect"],
                         [[-5, -1], [-4, -1], [-3, -1], [-2, -1], [-1, -1],
                          [0, -1], [1, -1]])
        self.assertNotIn([2, -1], center["actual_relative_defect"])
        self.assertEqual(self.result["evidence_summary"]["necessity_symbolic_rows"], 120)

    def test_06_necessity_direct_bases_and_symbolic_regressions(self) -> None:
        necessity = self.result["two_particle_necessity"]
        bases = necessity["direct_bases_d_3_4"]
        self.assertEqual(len(bases), 12)
        self.assertEqual({row["d"] for row in bases}, {3, 4})
        for row in bases:
            self.assertEqual(row["configuration_count"], 20)
            self.assertTrue(row["exact_match"])
            self.assertTrue(row["nonzero"])
            linear, expected = transport.NECESSITY_EXPECTED[row["omitted_offset"]]
            base = row["d"] ** 2 + linear * row["d"]
            self.assertEqual(row["actual_defect"], [[base + offset, coefficient]
                                                    for offset, coefficient in expected])
        regressions = necessity["symbolic_regressions"]
        self.assertEqual([row["d"] for row in regressions], list(range(5, 10)))
        for row in regressions:
            self.assertEqual(len(row["six_cases"]), 6)
            self.assertTrue(row["all_120_symbolic_weights_match_direct_coordinates"])
            self.assertTrue(row["finite_regression_not_proof_premise"])
        self.assertTrue(necessity["all_six_omissions_nonzero"])

    def test_07_four_end_ordinary_and_optimized_readonly_replay(self) -> None:
        env = dict(os.environ, PYTHONPATH="src", PYTHONDONTWRITEBYTECODE="1")
        outputs = []
        for optimized in (False, True):
            prefix = [sys.executable] + (["-O"] if optimized else [])
            outputs.append(subprocess.check_output(
                prefix + ["-m", "typeb.transport.oblomkov_raney_two_particle_window"],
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
            changed["metadata"]["arbitrary_particle_window_law_proved"] = True
            target.write_bytes(transport.canonical_bytes(changed))
            with mock.patch.object(transport, "build_analysis", return_value=self.rebuilt):
                with self.assertRaises(transport.VerificationError):
                    transport.verify_witness(target)
        main_source = MODULE.read_text()
        independent_source = INDEPENDENT.read_text()
        for forbidden in ("load_targets", "milp", "sympy"):
            self.assertNotIn(forbidden, main_source)
        self.assertNotIn("from typeb", independent_source)
        self.assertNotIn("import typeb", independent_source)
        document = (ROOT / "文档/定理/Oblomkov两块最小Raney窗口.md").read_text()
        for phrase in ("定理241.1", "定理241.2", "定理241.3", "27／14／13／16／8",
                       "13种活跃配置", "包含最小性", "全局最小基数", "更高粒子数只保留为猜想",
                       "不集中执行全仓测试", "不自动开始第236轮"):
            self.assertIn(phrase, document)

    def test_09_scope_does_not_overclaim_higher_particles_or_arbitrary_shapes(self) -> None:
        summary = self.result["evidence_summary"]
        self.assertEqual(summary["six_window_inside_configurations"], 27)
        self.assertEqual(summary["individually_cancelling_configurations"], 14)
        self.assertEqual(summary["active_configurations"], 13)
        self.assertEqual(summary["matched_terms"], 16)
        self.assertEqual(summary["matched_pairs"], 8)
        self.assertTrue(summary["higher_particle_window_law_remains_conjectural"])
        self.assertTrue(summary["arbitrary_shape_minimum_cardinality_remains_open"])
        self.assertTrue(summary["general_q_Raney_candidates_remain_unproved"])
        self.assertFalse(summary["arbitrary_order_theorems_depend_on_finite_replay"])
        boundary = self.result["scope_boundary"]
        self.assertIn("do not prove that every universal window contains", boundary)
        self.assertIn("minimum cardinality among arbitrary window shapes", boundary)
        self.assertIn("three-particle or arbitrary-particle window law", boundary)

    def test_10_registry_navigation_and_old_claim_preservation(self) -> None:
        registry = yaml.safe_load((ROOT / "主张登记02.yaml").read_text(encoding="utf-8"))
        self.assertEqual(registry["snapshot"]["through_round"], 236)
        self.assertEqual(len(registry["claims"]), 187)
        self.assertEqual([row["id"] for row in registry["claims"][-5:]],
                         ["T469", "T470", "T471", "T472", "T473"])
        for identifier in ("T466", "T467", "T468"):
            claim = next(row for row in registry["claims"] if row["id"] == identifier)
            self.assertFalse(claim["reads_target_coefficients"])
            self.assertEqual(claim["witnesses"][0]["sha256"], EXPECTED_WITNESS_SHA256)
        previous = next(row for row in registry["claims"] if row["id"] == "T463")
        old = next(row for row in registry["claims"] if row["id"] == "T462")
        older = next(row for row in registry["claims"] if row["id"] == "T456")
        self.assertEqual(previous["witnesses"][0]["sha256"], EXPECTED_PREVIOUS_SHA256)
        self.assertEqual(old["witnesses"][0]["sha256"], EXPECTED_OLD_SHA256)
        self.assertEqual(older["witnesses"][0]["sha256"], EXPECTED_OLDER_SHA256)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("两卷合计487条", readme)
        self.assertIn("第235轮", readme)
        index = (ROOT / "文档/定理/README02.md").read_text(encoding="utf-8")
        self.assertIn("Oblomkov两块最小Raney窗口.md", index)
        reproduction = (ROOT / "文档/复现02.md").read_text(encoding="utf-8")
        self.assertIn("第235轮聚焦验收记录", reproduction)


if __name__ == "__main__":
    unittest.main()
