#!/usr/bin/env python3
"""第 62 轮：两条显式最长链、首次逐路径亏量与主链正实现。"""

from __future__ import annotations

import ast
import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.chains import principal_chains as pc
from typeb.core import research
from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import double_corner_coefficient as dcc
from typeb.rowmotion import explicit_chain_statistics as ecs
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import half_poset_extension as hpe

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/explicit-chain-statistics.json"
COMMITTED_HASH = "e60e0e2965bf3a32ff3eaed2c58a2200ab2bfcba4e06dde057112cb7dae54755"
MODULE = ROOT / "src/typeb/rowmotion/explicit_chain_statistics.py"


class RoundSixtyTwoTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = ecs.build_analysis(9)

    def test_H_prefix_words_area_cells_and_deleted_rows(self):
        for certificate in self.analysis["H_prefix_certificates"]:
            n = certificate["n"]
            delta = list(gsp.staircase(n))
            for area, row in enumerate(certificate["rows"]):
                expected_word = ("NE" * n if area == 0 else
                                 "NE" * (n - 1 - area) + "NNE"
                                 + "NE" * (area - 1) + "E")
                expected_partition = list(delta)
                for deleted_row in range(n - area, n):
                    expected_partition[deleted_row - 1] -= 1
                expected_cells = {(i, i + 1)
                                  for i in range(n - 1 - area, n - 1)}
                self.assertEqual(row["word"], expected_word)
                self.assertEqual(row["partition"], expected_partition)
                self.assertEqual(row["deleted_rows_one_based"],
                                 list(range(n - area, n)))
                self.assertEqual(sum(row["partition"]), n * n - area)
                self.assertEqual(research.path_cells(expected_word), expected_cells)
                self.assertEqual(gsp.root_filter_partition(n, expected_word),
                                 tuple(expected_partition))
            self.assertEqual(certificate["chain_vertices"], n * n + 1)
            self.assertFalse(certificate["arbitrary_target_decomposition_forced_to_use_this_prefix"])
        for n in (3, 4, 9, 30):
            H = hpe.half_poset_chain(n)
            self.assertEqual(H[:n], [row["word"] for row in
                                     self.analysis["H_prefix_certificates"][n - 3]["rows"]])

    def test_H_first_failure_is_exact_and_has_deficit_two(self):
        for certificate in self.analysis["H_prefix_certificates"]:
            n = certificate["n"]
            N = n * n
            self.assertEqual(certificate["first_failure_area"], n - 1)
            self.assertEqual(certificate["candidate_statistic_at_first_failure"], N - n - 1)
            self.assertEqual(certificate["chain_required_statistic_at_first_failure"], N - n + 1)
            self.assertEqual(certificate["exponent_deficit_at_first_failure"], 2)
            for area, row in enumerate(certificate["rows"]):
                even_deleted = sum(deleted % 2 == 0
                                   for deleted in row["deleted_rows_one_based"])
                self.assertEqual(row["alternating_sum"], n - area + 2 * even_deleted)
                self.assertEqual(row["even_position_sum"],
                                 n * (n - 1) // 2 - even_deleted)
                for rule in ecs.RULES:
                    value = row["rules"][rule]
                    self.assertEqual(value["defect_r_minus_c"], int(area == n - 1))
                    self.assertEqual(value["statistic"],
                                     N - area - 2 * int(area == n - 1))
                    self.assertEqual(value["matches_longest_string_at_this_vertex"],
                                     area < n - 1)
        three = self.analysis["H_prefix_certificates"][0]
        self.assertEqual(three["first_failure_partition"], [4, 2, 1])
        self.assertEqual(three["candidate_statistic_at_first_failure"], 5)
        self.assertEqual(three["chain_required_statistic_at_first_failure"], 7)

    def test_principal_shape_partition_and_area_formulas(self):
        for n in range(3, 31):
            chain = pc.principal_chain(n)
            self.assertEqual(len(chain), n * n + 1)
            for area, word in enumerate(chain):
                if area == n * n:
                    self.assertEqual(word, "N" * (2 * n))
                    continue
                shape = pc.principal_shape(word)
                self.assertIsNotNone(shape)
                e, p, q = shape
                self.assertEqual(p + q, 2 * n - 2 * e + 1)
                self.assertEqual((n - e) ** 2 + p - 1, area)
                expected_word = "NE" * (e - 1) + "N" * p + "E" + "N" * q
                expected_partition = gsp.staircase(n)[:e - 1] + (q + 1,)
                self.assertEqual(word, expected_word)
                self.assertEqual(sum(expected_partition), n * n - area)
                if e >= 2 or p == 1:
                    self.assertEqual(expected_partition[0], 2 * n - 1)
                else:
                    self.assertEqual(e, 1)
                    self.assertEqual(len(expected_partition), 1)
                    self.assertEqual(sum(expected_partition[1::2]), 0)
                if n <= 12:
                    self.assertEqual(gsp.root_filter_partition(n, word), expected_partition)
                    for rule in ecs.RULES:
                        partition = expected_partition
                        even_sum = sum(partition[1::2])
                        self.assertEqual(bco.correction(n, partition, rule), even_sum)
                        self.assertEqual(bco.corrected_statistic(n, partition, rule),
                                         n * n - area)

    def test_principal_chain_is_a_positive_realization_not_a_global_repair(self):
        regression = self.analysis["P_chain_regression"]
        self.assertEqual(regression["shape_word_and_area_orders_checked"], [3, 30])
        self.assertEqual(regression["all_root_coordinates_orders_checked"], [3, 12])
        self.assertEqual(sum(row["vertices_checked"] for row in regression["orders"]), 9478)
        self.assertTrue(all(row["both_rules_have_zero_defect_at_every_vertex"]
                            for row in regression["orders"]))
        for certificate in self.analysis["P_chain_certificates"]:
            n = certificate["n"]
            self.assertEqual(certificate["chain_vertices"], n * n + 1)
            self.assertTrue(certificate["both_named_rules_realize_the_complete_longest_string"])
            self.assertFalse(certificate["complete_target_path_decomposition_claimed"])
            self.assertTrue(certificate["global_candidate_polynomials_are_not_thereby_proved_correct"])
            for row in certificate["rows"]:
                for rule in ecs.RULES:
                    self.assertEqual(row["rules"][rule]["defect_r_minus_c"], 0)
                    self.assertEqual(row["rules"][rule]["statistic"], n * n - row["area"])
        for n in (3, 4, 9):
            three = bco.marginal_certificate(n, "simple")
            self.assertEqual(three["coefficient_at_N_minus_1"], n - 1)
            self.assertEqual(three["required_target_coefficient_at_area_1_exponent_N_minus_1"], 1)
        self.assertEqual(dcc.expected_second_coefficient(4), 3)
        self.assertTrue(self.analysis["metadata"]["global_candidate_exclusions_T061_T063_unchanged"])
        self.assertFalse(self.analysis["summary"]["global_candidate_polynomials_rehabilitated"])

    def test_chain_choice_negative_control(self):
        for control in self.analysis["chain_choice_controls"]:
            n = control["n"]
            self.assertNotEqual(control["H_area_one_word"], control["P_area_one_word"])
            self.assertNotEqual(control["H_area_one_partition"], control["P_area_one_partition"])
            self.assertNotEqual(control["H_partition_at_area_n_minus_1"],
                                control["P_partition_at_area_n_minus_1"])
            self.assertTrue(control["both_candidates_succeed_on_P_at_that_area"])
            self.assertTrue(control["both_candidates_fail_on_H_at_that_area"])
            self.assertFalse(control["length_and_saturation_uniquely_select_H"])
            self.assertFalse(control["H_failure_excludes_all_chain_realizations"])
            self.assertFalse(control["P_realization_repairs_the_global_candidate_polynomial"])
        three = self.analysis["chain_choice_controls"][0]
        self.assertEqual(three["H_area_one_partition"], [5, 2, 1])
        self.assertEqual(three["P_area_one_partition"], [5, 3])
        self.assertEqual(three["H_partition_at_area_n_minus_1"], [4, 2, 1])
        self.assertEqual(three["P_partition_at_area_n_minus_1"], [5, 2])

    def test_conditional_defect_constraint_and_evidence_scope(self):
        metadata = self.analysis["metadata"]
        self.assertTrue(metadata["H_prefix_partition_formula_proved"])
        self.assertTrue(metadata["H_first_failure_formula_proved"])
        self.assertTrue(metadata["P_complete_longest_string_realization_proved"])
        self.assertFalse(metadata["H_prefix_forced_in_arbitrary_target_decomposition"])
        self.assertFalse(metadata["other_nonlocal_statistics_excluded"])
        self.assertFalse(metadata["uses_C002"])
        self.assertFalse(metadata["uses_Gaussian_second_exponent_marginal"])
        formula = self.analysis["general_formulas"]["conditional_H_defect_constraint"]
        self.assertIn("d=0", formula)
        self.assertIn("if", formula)
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        self.assertFalse(metadata["original_problem_solved"])

    def test_invalid_inputs_and_explicit_checks_survive_as_code(self):
        invalid_calls = [
            lambda: ecs.prefix_partition(2, 0),
            lambda: ecs.prefix_word(3, -1),
            lambda: ecs.prefix_word(3, 3),
            lambda: ecs.prefix_area_cells(3, 4),
            lambda: ecs.principal_partition(3, 0, 0),
            lambda: ecs.principal_partition(3, 2, 3),
            lambda: ecs.principal_word(3, 1, -1),
            lambda: ecs.principal_area(3, 2, 1, 1),
            lambda: ecs.principal_regression(31),
            lambda: ecs.build_analysis(10),
        ]
        for call in invalid_calls:
            with self.assertRaises(ecs.VerificationError):
                call()
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        source = MODULE.read_text(encoding="utf-8")
        self.assertNotIn("load_targets", source)
        self.assertNotIn("polynomials.json", source)

    def test_deterministic_witness_tampering_hash_and_target_separation(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertFalse(metadata["solver_used_by_build_or_verify"])
        self.assertFalse(self.analysis["summary"]["target_audit_in_this_witness"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "chains.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            summary = ecs.verify_witness(path)
            self.assertEqual(summary["H_exponent_deficit"], 2)
            changed = copy.deepcopy(self.analysis)
            changed["H_prefix_certificates"][0]["exponent_deficit_at_first_failure"] = 99
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(ecs.VerificationError):
                ecs.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = ecs.verify_witness(WITNESS)
        self.assertTrue(summary["P_longest_string_realized_by_both_candidates"])
        self.assertTrue(summary["H_low_prefix_is_not_forced_by_length_or_saturation"])
        self.assertFalse(summary["original_problem_solved"])

    def test_optimized_mode_and_overwrite_refusal(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/explicit_chain_statistics.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/explicit_chain_statistics.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")


if __name__ == "__main__":
    unittest.main()
