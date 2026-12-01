#!/usr/bin/env python3
"""第 58 轮：高位尾部饱和链、Sylvester 递推与实际路径逆构造。"""

from __future__ import annotations

import ast
import collections
import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import high_area_alternating as haa
from typeb.rowmotion import high_area_tail_chains as hatc


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/high-area-tail-chains.json"
COMMITTED_HASH = "bfab55955b1c94609af9217871ee920c61b6e586daa95acf855b136502d5485f"
MODULE = ROOT / "src/typeb/rowmotion/high_area_tail_chains.py"


class RoundFiftyEightTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = hatc.build_analysis(12, 9)

    def test_tail_decomposition_parameters_and_representative_chains(self):
        expected = {
            (): [(), (1,), (2,), (3,)],
            (1,): [(2, 1), (3, 1), (4, 1), (5, 1)],
            (2,): [(3, 2), (4, 2), (5, 2), (6, 2)],
            (2, 1): [(3, 2, 1), (4, 2, 1), (5, 2, 1), (6, 2, 1)],
            (3, 1): [(4, 3, 1), (5, 3, 1), (6, 3, 1), (7, 3, 1)],
        }
        for tail, sequence in expected.items():
            self.assertEqual([hatc.tail_member(tail, k) for k in range(4)], sequence)
            for k, partition in enumerate(sequence):
                self.assertEqual(hatc.tail_decompose(partition), (tail, k))
        self.assertEqual(hatc.tail_parameters(()), (0, 0, 0, 0))
        self.assertEqual(hatc.tail_parameters((1,)), (1, 1, 3, 2))
        self.assertEqual(hatc.tail_parameters((2,)), (2, 1, 5, 3))
        self.assertEqual(hatc.tail_parameters((2, 1)), (2, 2, 6, 4))
        self.assertEqual(hatc.tail_parameters((3, 1)), (3, 2, 8, 5))
        seen = set()
        for size in range(13):
            for partition in elo.strict_partitions(size):
                tail, k = hatc.tail_decompose(partition)
                self.assertEqual(hatc.tail_member(tail, k), partition)
                r, u, v, kappa = hatc.tail_parameters(tail)
                self.assertEqual((sum(partition), haa.alternating_sum(partition)),
                                 (v + k, u + k))
                self.assertEqual(r, sum(partition[1::2]))
                self.assertEqual(kappa, r + u)
                self.assertNotIn(partition, seen)
                seen.add(partition)

    def test_sylvester_largest_part_recursion_and_shifted_saturation(self):
        recursion = self.analysis["tail_recursion"]
        self.assertEqual(recursion["maximum_partition_size"], 12)
        self.assertEqual(recursion["strict_odd_sylvester_pairs_checked"], 70)
        self.assertEqual(recursion["fixed_active_labels_checked"], 15)
        self.assertTrue(recursion["adding_one_to_odd_partition_increases_only_largest_image_part"])
        self.assertTrue(recursion["all_tail_steps_saturated"])
        self.assertTrue(recursion["chain_count_formula_matches"])
        self.assertFalse(recursion["target_file_read"])
        for size in range(11):
            odd = [p for p in research.partitions(size) if all(part % 2 for part in p)]
            for theta in odd:
                lam, k = haa.active_pair_from_odd(theta)
                image = haa.sylvester_image(theta)
                tail, tail_k = hatc.tail_decompose(image)
                self.assertEqual(tail_k, k)
                for j in range(k + 1):
                    mapped = haa.sylvester_image(haa.odd_from_active_pair(lam, j))
                    self.assertEqual(mapped, hatc.tail_member(tail, j))
        self.assertEqual(hatc.shifted_step((), (1,)), (0, 0))
        self.assertEqual(hatc.shifted_step((3, 2, 1), (4, 2, 1)), (0, 3))
        with self.assertRaises(hatc.VerificationError):
            hatc.shifted_step((2, 1), (4, 1))

    def test_disjoint_chain_cover_entry_differences_and_high_polynomial(self):
        chains = hatc.strict_tail_chains(16)
        flattened = [tuple(member["partition"]) for chain in chains
                     for member in chain["members"]]
        expected = [p for size in range(16) for p in elo.strict_partitions(size)]
        self.assertEqual(len(chains), 27)
        self.assertEqual(len(flattened), 137)
        self.assertEqual(len(flattened), len(set(flattened)))
        self.assertEqual(set(flattened), set(expected))
        self.assertEqual(sum(len(chain["members"]) - 1 for chain in chains), 110)
        entry_counts = [0] * 16
        terms = collections.Counter()
        for chain in chains:
            entry_counts[chain["entry_depth_v"]] += 1
            self.assertEqual([m["k"] for m in chain["members"]],
                             list(range(len(chain["members"]))))
            for member in chain["members"]:
                terms[(member["depth"], member["alternating_sum"])] += 1
        self.assertEqual(entry_counts,
                         [1, 0, 0, 1, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 5])
        self.assertEqual(terms, haa.strict_terms(16))
        self.assertEqual(terms, haa.active_string_terms(16))

    def test_inverse_root_filter_path_construction(self):
        for n in range(5, 8):
            north_counts = set()
            for depth in range(2 * n):
                for partition in elo.strict_partitions(depth):
                    word = hatc.path_from_partition(n, partition)
                    self.assertEqual(len(word), 2 * n)
                    self.assertEqual(elo.root_filter_partition(n, word), partition)
                    self.assertEqual(research.area(word), n * n - depth)
                    ideal = research.path_cells(word)
                    self.assertEqual(hatc.word_from_ideal(n, ideal), word)
                    north_counts.add(word.count("N"))
            self.assertGreater(len(north_counts), 1)
        self.assertEqual(hatc.path_from_partition(5, ()), "N" * 10)
        self.assertEqual(hatc.path_from_partition(5, (1,)), "N" * 9 + "E")

    def test_actual_path_cover_and_every_saturated_edge(self):
        regression = self.analysis["path_regression"]
        self.assertEqual(regression["paths_checked"], 66098)
        self.assertEqual(regression["high_area_paths_checked"], 520)
        self.assertEqual(regression["chain_segments_checked"], 103)
        self.assertEqual(regression["saturated_edges_checked"], 417)
        self.assertEqual([row["high_area_paths_checked"] for row in regression["orders"]],
                         [33, 55, 88, 137, 207])
        self.assertEqual([row["chain_segments_checked"] for row in regression["orders"]],
                         [8, 12, 18, 27, 38])
        self.assertEqual([row["saturated_edges_checked"] for row in regression["orders"]],
                         [25, 43, 70, 110, 169])
        for row in regression["orders"]:
            self.assertEqual(row["expected_chain_segments_p_distinct_2n_minus_1"],
                             row["chain_segments_checked"])
            self.assertTrue(row["all_high_paths_covered_exactly_once"])
            self.assertTrue(row["partition_path_partition_roundtrip"])
            self.assertTrue(row["all_edges_are_actual_one_cell_saturated_covers"])
            self.assertTrue(row["terms_equal_alternating_sum"])
            for chain in row["chains"]:
                words = [member["word"] for member in chain["members"]]
                for left, right in zip(words, words[1:]):
                    self.assertEqual(research.area(left) - research.area(right), 1)
                    left_ideal = research.path_cells(left)
                    right_ideal = research.path_cells(right)
                    self.assertTrue(right_ideal < left_ideal)
                    self.assertEqual(len(left_ideal - right_ideal), 1)
        self.assertFalse(regression["low_area_extension_constructed"])
        self.assertFalse(regression["complete_path_decomposition"])

    def test_invalid_inputs_and_explicit_checks_survive_as_code(self):
        invalid_calls = [
            lambda: hatc.tail_member((), -1),
            lambda: hatc.tail_member((), True),
            lambda: hatc.tail_member((2, 2), 0),
            lambda: hatc.tail_decompose((3, 3)),
            lambda: hatc.tail_parameters((2, 2)),
            lambda: hatc.path_from_partition(5, (10,)),
            lambda: hatc.path_from_partition(4, ()),
            lambda: hatc.word_from_ideal(5, set()),
        ]
        for call in invalid_calls:
            with self.assertRaises((hatc.VerificationError, haa.VerificationError)):
                call()
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))

    def test_deterministic_witness_tampering_hash_and_evidence_scope(self):
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertFalse(metadata["solver_used_by_build_or_verify"])
        self.assertTrue(metadata["general_disjoint_saturated_tail_chain_decomposition_proved"])
        self.assertTrue(metadata["general_inverse_high_root_filter_path_construction_proved"])
        self.assertTrue(metadata["realizes_round57_alternating_sum_high_polynomial"])
        self.assertFalse(metadata["general_target_high_area_identity_proved"])
        self.assertFalse(metadata["complete_string_chain_extension_proved"])
        self.assertFalse(metadata["original_problem_solved"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tail-chains.json"
            path.write_text(json.dumps(self.analysis, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(hatc.verify_witness(path)["orders_checked"], [5, 9])
            changed = copy.deepcopy(self.analysis)
            changed["path_regression"]["orders"][0]["chains"][0]["members"][0]["word"] = "E" * 10
            path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                            encoding="utf-8")
            with self.assertRaises(hatc.VerificationError):
                hatc.verify_witness(path)
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = hatc.verify_witness(WITNESS)
        self.assertEqual(summary["high_area_paths_checked"], 520)
        self.assertEqual(summary["chain_segments_checked"], 103)
        self.assertEqual(summary["saturated_edges_checked"], 417)
        self.assertFalse(summary["general_target_high_area_identity_proved"])
        self.assertFalse(summary["low_area_extension_constructed"])

    def test_optimized_mode_and_overwrite_refusal(self):
        optimized = subprocess.run(
            [sys.executable, "-O", "src/typeb/rowmotion/high_area_tail_chains.py",
             "--verify", str(WITNESS)],
            cwd=ROOT, text=True, capture_output=True, check=False,
        )
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "existing.json"
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(
                [sys.executable, "src/typeb/rowmotion/high_area_tail_chains.py",
                 "--output", str(output)],
                cwd=ROOT, text=True, capture_output=True, check=False,
            )
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")


if __name__ == "__main__":
    unittest.main()
