#!/usr/bin/env python3
"""第 67 轮：尺寸亏量弦边、首部分链分段与跨链换接边界。"""

from __future__ import annotations

import ast
import collections
import copy
import hashlib
import json
import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/defect-preserving-rewiring.json"
COMMITTED_HASH = "b4c97f04461a29719ebf5367f34fe89dcfe92b8b9965f436cba5f1a05de770d8"
MODULE = ROOT / "src/typeb/rowmotion/defect_preserving_rewiring.py"


def independent_fitted(n):
    if n == 0:
        return [()]
    delta = tuple(range(2 * n - 1, 0, -2))
    out = []

    def visit(row, previous, prefix):
        out.append(prefix)
        if row == n:
            return
        upper = min(delta[row], previous - 1)
        for part in range(upper, 0, -1):
            visit(row + 1, part, prefix + (part,))

    visit(0, 2 * n, ())
    return out


def independent_shifted(partition):
    return frozenset((row, row + offset)
                     for row, part in enumerate(partition) for offset in range(part))


def independent_parameters(n, partition):
    r = sum(partition[1::2])
    w = 2 * n - 1 - (partition[0] if partition else 0)
    return r, w, min(r, w)


def independent_kind(parent, child):
    changed = [i for i in range(len(child))
               if i >= len(parent) or parent[i] != child[i]]
    if len(changed) != 1:
        raise ValueError((parent, child))
    i = changed[0]
    return "first_part" if i == 0 else ("odd_position" if i % 2 == 0 else "even_position")


def independent_chain(n, tail):
    if not tail:
        return [()] + [(first,) for first in range(1, 2 * n)]
    return [(first,) + tail for first in range(tail[0] + 1, 2 * n)]


def independent_path_partition(n, word):
    triangular = research.root_poset_cells(n)
    ideal = research.path_cells(word)
    transformed = frozenset((i, 2 * n - 1 - j)
                            for i, j in triangular - ideal)
    lengths = []
    row = 0
    while any(left == row for left, _ in transformed):
        cells = sorted(right for left, right in transformed if left == row)
        if cells != list(range(row, row + len(cells))):
            raise ValueError((n, word, "noncontiguous row"))
        lengths.append(len(cells))
        row += 1
    partition = tuple(lengths)
    if independent_shifted(partition) != transformed:
        raise ValueError((n, word, partition))
    return partition


class RoundSixtySevenTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = dpr.build_analysis(4)
        cls.formal = json.loads(WITNESS.read_text(encoding="utf-8"))

    def test_independent_one_cell_cover_generation(self):
        for n in range(1, 6):
            fitted = independent_fitted(n)
            rows = [(partition, independent_shifted(partition)) for partition in fitted]
            for parent, parent_cells in rows:
                expected = [child for child, child_cells in rows
                            if parent_cells < child_cells and
                            len(child_cells - parent_cells) == 1]
                actual = dpr.one_cell_covers(n, parent)
                self.assertEqual(set(actual), set(expected), (n, parent))
                self.assertEqual(len(actual), len(set(actual)))
                for child in actual:
                    self.assertEqual(independent_kind(parent, child),
                                     dpr.cover_kind(n, parent, child)["kind"])

    def test_actual_path_saturation_on_independent_cross_edges(self):
        for n in range(1, 5):
            labels = {}
            for word in research.enumerate_paths(n):
                partition = independent_path_partition(n, word)
                self.assertNotIn(partition, labels)
                labels[partition] = word
            cross_edges = 0
            for parent, word in labels.items():
                for child in dpr.one_cell_covers(n, parent):
                    other = labels[child]
                    before = research.path_cells(word)
                    after = research.path_cells(other)
                    self.assertLess(after, before)
                    self.assertEqual(len(before - after), 1)
                    self.assertEqual(research.area(word) - research.area(other), 1)
                    location = dpr.cover_kind(n, parent, child)
                    if location["crosses_round66_chains"]:
                        cross_edges += 1
                        self.assertNotEqual(parent[1:] if len(parent) > 1 else (),
                                            child[1:] if len(child) > 1 else ())
            if n == 1:
                self.assertEqual(cross_edges, 0)
            else:
                self.assertGreater(cross_edges, 0)

    def test_general_string_criterion_including_negative_defect(self):
        one = dpr.string_defect_certificate(1, [(), (1,)], [0, 0])
        self.assertTrue(one["target_string_compatible"])
        self.assertEqual(one["actual_area_statistic_terms"], [[1, 0], [0, 1]])
        members = [(), (1,), (2,)]
        negative = dpr.string_defect_certificate(2, members, [-1, -1, -1])
        self.assertTrue(negative["target_string_compatible"])
        self.assertEqual(negative["required_constant_defect"], -1)
        self.assertEqual(negative["actual_area_statistic_terms"],
                         [[4, 2], [3, 3], [2, 4]])
        self.assertEqual(negative["target_form_terms"],
                         [[4, 2], [3, 3], [2, 4]])
        for defects in ([0, 0, 0], [0, 0, -1], [-1, -1, 0]):
            row = dpr.string_defect_certificate(2, members, list(defects))
            self.assertFalse(row["target_string_compatible"])
            self.assertNotEqual(row["actual_area_statistic_terms"],
                                row["target_form_terms"])
        half = dpr.string_defect_certificate(2, [(2, 1), (3, 1)], [0, 0])
        self.assertEqual(half["required_defect_numerator_v_plus_e_minus_N"], 3)
        self.assertIsNone(half["required_constant_defect"])
        self.assertFalse(half["target_string_compatible"])

    def test_simple_transition_classification_and_examples(self):
        examples = {
            ("first_part", True): (1, (), (1,), 1),
            ("first_part", False): (2, (2, 1), (3, 1), 3),
            ("odd_position", True): (3, (5, 3), (5, 3, 1), 1),
            ("even_position", True): (2, (3,), (3, 1), 1),
            ("even_position", False): (2, (2,), (2, 1), -1),
        }
        for (kind, same), (n, parent, child, jump) in examples.items():
            row = dpr.simple_transition(n, parent, child)
            self.assertEqual((row["kind"], row["same_defect"]), (kind, same))
            self.assertEqual(row["statistic_delta"], jump)
        for n in range(1, 6):
            for parent in independent_fitted(n):
                r, w, d = independent_parameters(n, parent)
                for child in dpr.one_cell_covers(n, parent):
                    rr, ww, dd = independent_parameters(n, child)
                    kind = independent_kind(parent, child)
                    if kind == "first_part":
                        expected = w > r
                        delta = 0 if expected else -1
                        self.assertEqual((rr, ww), (r, w - 1))
                    elif kind == "odd_position":
                        expected = True
                        delta = 0
                        self.assertEqual((rr, ww), (r, w))
                    else:
                        expected = r >= w
                        delta = 0 if expected else 1
                        self.assertEqual((rr, ww), (r + 1, w))
                    self.assertEqual(dd == d, expected, (n, parent, child))
                    self.assertEqual(dd - d, delta)
                    row = dpr.simple_transition(n, parent, child)
                    self.assertEqual(row["same_defect"], expected)
                    self.assertEqual(row["defect_delta"], delta)

    def test_first_chain_defect_sequence_and_edge_counts(self):
        aggregate_same = aggregate_bad = 0
        for n in range(1, 9):
            for tail in independent_fitted(n - 1):
                members = independent_chain(n, tail)
                L = len(members)
                R = sum(tail[::2])
                defects = []
                for k, member in enumerate(members):
                    r, w, d = independent_parameters(n, member)
                    self.assertEqual(r, R)
                    self.assertEqual(w, L - 1 - k)
                    self.assertEqual(d, min(R, L - 1 - k))
                    defects.append(d)
                same = sum(defects[k] == defects[k + 1] for k in range(L - 1))
                bad = L - 1 - same
                self.assertEqual(same, max(L - R - 1, 0), (n, tail))
                self.assertEqual(bad, min(R, L - 1), (n, tail))
                aggregate_same += same
                aggregate_bad += bad
                if n <= 4:
                    profile = dpr.chain_profile(n, tail)
                    self.assertEqual(profile["simple_compatible_first_edges"], same)
                    self.assertEqual(profile["simple_incompatible_first_edges"], bad)
        self.assertEqual((aggregate_same, aggregate_bad), (389, 12480))


    def test_high_post_defect_split_independently(self):
        totals = [0, 0, 0]
        for n in range(1, 9):
            for tail in independent_fitted(n - 1):
                members = independent_chain(n, tail)
                high = [member for member in members if sum(member) < 2 * n]
                if not high:
                    continue
                R = sum(tail[::2])
                size = sum(tail)
                self.assertLessEqual(R, size)
                self.assertEqual(len(members) - len(high), size)
                self.assertEqual(sum(high[-1]), 2 * n - 1)
                for member in high:
                    self.assertEqual(independent_parameters(n, member)[2], R)
                post = members[len(high):]
                defects = [independent_parameters(n, member)[2] for member in post]
                expected = [R] * (size - R) + list(range(R - 1, -1, -1))
                self.assertEqual(defects, expected, (n, tail))
                totals[0] += len(post)
                totals[1] += size - R
                totals[2] += R
                if n <= 4:
                    row = dpr.chain_profile(n, tail)
                    self.assertEqual(row["post_high_vertices_retaining_high_defect"],
                                     size - R)
                    self.assertEqual(row["post_high_vertices_in_lower_distinct_defects"], R)
        self.assertEqual(totals, [324, 76, 248])
        profile = dpr.chain_profile(5, (2, 1))
        self.assertEqual(profile["high_segment_length"], 4)
        self.assertEqual(profile["post_high_vertices"], 3)
        self.assertEqual(profile["post_high_vertices_retaining_high_defect"], 1)
        self.assertEqual(profile["post_high_vertices_in_lower_distinct_defects"], 2)

    def test_whole_chain_raw_and_simple_criteria(self):
        raw_counts = []
        for n in range(1, 9):
            count = 0
            for tail in independent_fitted(n - 1):
                members = independent_chain(n, tail)
                R = sum(tail[::2])
                u = 0 if not tail else tail[0] + 1 - (
                    sum(tail[::2]) - sum(tail[1::2]))
                end_area = n * n - sum(members[-1])
                raw_compatible = u == end_area
                raw = dpr.string_defect_certificate(n, members, [R] * len(members))
                self.assertEqual(raw["target_string_compatible"], raw_compatible)
                simple_defects = [independent_parameters(n, member)[2]
                                  for member in members]
                simple = dpr.string_defect_certificate(n, members, simple_defects)
                self.assertEqual(simple["target_string_compatible"],
                                 n == 1 and not tail)
                if tail:
                    self.assertGreater(simple_defects[0], 0)
                    self.assertEqual(simple_defects[-1], 0)
                elif n >= 2:
                    self.assertEqual(len(set(simple_defects)), 1)
                    self.assertNotEqual(u, end_area)
                count += raw_compatible
            raw_counts.append(count)
        self.assertEqual(raw_counts, [1, 0, 1, 2, 7, 12, 52, 92])
        special = dpr.chain_profile(3, (3,))
        self.assertTrue(special["raw_whole_chain_target_string_compatible"])
        self.assertEqual((special["entry_alpha_u"], special["end_area"]), (1, 1))
        self.assertFalse(special["simple_whole_chain_target_string_compatible"])

    def test_formal_aggregate_counts_and_scope(self):
        rows = self.formal["cover_regression"]["orders"]
        self.assertEqual([row["one_cell_covers_checked"] for row in rows],
                         [1, 6, 30, 140, 630, 2772, 12012, 51480])
        self.assertEqual([row["same_simple_defect_covers"] for row in rows],
                         [1, 4, 19, 95, 455, 2106, 9504, 42025])
        self.assertEqual([row["simple_compatible_first_edges"] for row in rows],
                         [1, 3, 7, 15, 30, 56, 101, 176])
        self.assertEqual([row["simple_incompatible_first_edges"] for row in rows],
                         [0, 1, 7, 35, 152, 616, 2407, 9262])
        self.assertEqual([row["high_post_vertices_retaining_high_defect"]
                          for row in rows], [0, 0, 0, 1, 4, 9, 20, 42])
        self.assertEqual([row["high_post_vertices_in_lower_distinct_defects"]
                          for row in rows], [0, 1, 3, 8, 18, 35, 65, 118])
        summary = self.formal["summary"]
        self.assertEqual(summary["fitted_partitions_checked"], 17576)
        self.assertEqual(summary["first_part_chains_checked"], 4707)
        self.assertEqual(summary["one_cell_covers_checked"], 67071)
        self.assertEqual(summary["same_simple_defect_covers"], 54209)
        self.assertEqual(summary["raw_whole_chain_target_string_count_finite_total"], 167)
        for row in rows:
            n = row["n"]
            self.assertEqual(row["fitted_partitions_checked"], math.comb(2 * n, n))
            self.assertEqual(row["chains_checked"], math.comb(2 * n - 2, n - 1))
            self.assertTrue(row["finite_counts_are_not_general_multiplicity_formulas"])

    def test_committed_hash_deterministic_verification_and_tampering(self):
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = dpr.verify_witness(WITNESS)
        self.assertEqual(summary["orders_checked"], [1, 8])
        self.assertEqual(summary["simple_compatible_first_edges"], 389)
        self.assertEqual(summary["simple_incompatible_first_edges"], 12480)
        self.assertFalse(summary["complete_target_string_decomposition"])
        # Keep one full order-eight reconstruction above; replay all four
        # tampering classes on the smaller deterministic order-four witness.
        raw = copy.deepcopy(self.analysis)
        mutations = [
            lambda value: value["cover_regression"]["orders"][2]
                         ["chain_profiles"][0].update(length_L=1),
            lambda value: value["cover_regression"]["orders"][3]
                         ["cover_counts"]["first_part"].update(same_defect=0),
            lambda value: value["cover_regression"]["orders"][2]
                         .update(high_post_vertices_retaining_high_defect=99),
            lambda value: value["metadata"].update(C002_proved=True),
        ]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            for mutate in mutations:
                changed = copy.deepcopy(raw)
                mutate(changed)
                path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                                encoding="utf-8")
                with self.assertRaises(dpr.VerificationError):
                    dpr.verify_witness(path)

    def test_build_and_verifier_are_target_and_solver_isolated(self):
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        source = MODULE.read_text(encoding="utf-8")
        for forbidden in ("data/polynomials.json", "load_targets(",
                          "linprog(", "milp("):
            self.assertNotIn(forbidden, source)
        for function_name in ("build_analysis", "verify_witness"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and
                            node.name == function_name)
            called = {node.func.id if isinstance(node.func, ast.Name) else node.func.attr
                      for node in ast.walk(function)
                      if isinstance(node, ast.Call) and
                      isinstance(node.func, (ast.Name, ast.Attribute))}
            self.assertNotIn("load_targets", called)
            self.assertNotIn("target_audit", called)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "isolated.json"
            with mock.patch.object(research, "load_targets",
                                   side_effect=AssertionError("main build read a target")):
                isolated = dpr.build_analysis(3)
                path.write_text(json.dumps(isolated, ensure_ascii=False, indent=2) + "\n",
                                encoding="utf-8")
                dpr.verify_witness(path)
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertFalse(metadata["solver_used_by_build_or_verify"])
        self.assertFalse(metadata["actual_cross_chain_rewiring_constructed"])
        self.assertFalse(metadata["complete_target_string_decomposition_constructed"])
        self.assertFalse(metadata["simple_candidate_global_exclusion_withdrawn"])
        self.assertFalse(metadata["C002_proved"])
        self.assertFalse(metadata["C002_disproved"])
        self.assertFalse(metadata["original_problem_solved"])

    def test_invalid_inputs_and_explicit_checks(self):
        invalid_calls = [
            lambda: dpr.validate_order(0),
            lambda: dpr.validate_order(True),
            lambda: dpr.defect_parameters(3, [3, 1]),
            lambda: dpr.defect_parameters(3, (3, 3)),
            lambda: dpr.defect_parameters(3, (7,)),
            lambda: dpr.one_cell_covers(0, ()),
            lambda: dpr.one_cell_covers(3, [3, 1]),
            lambda: dpr.cover_kind(2, (), (2,)),
            lambda: dpr.cover_kind(2, (), (4,)),
            lambda: dpr.simple_transition(2, (), (2,)),
            lambda: dpr.string_defect_certificate(2, [], []),
            lambda: dpr.string_defect_certificate(2, [(), (1,)], [0]),
            lambda: dpr.string_defect_certificate(2, [(), (1,)], [True, 0]),
            lambda: dpr.string_defect_certificate(2, [(), (2,)], [0, 0]),
            lambda: dpr.chain_profile(1, (1,)),
            lambda: dpr.chain_profile(3, (2, 2)),
            lambda: dpr.cover_regression(0),
            lambda: dpr.cover_regression(9),
            lambda: dpr.build_analysis(0),
            lambda: dpr.build_analysis(9),
        ]
        for call in invalid_calls:
            with self.assertRaises(ValueError):
                call()

    def test_cli_determinism_optimized_mode_and_overwrite_refusal(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "round67.json"
            command = [sys.executable,
                       "src/typeb/rowmotion/defect_preserving_rewiring.py",
                       "--max-n", "3", "--output", str(output)]
            env = dict(__import__("os").environ)
            env["PYTHONPATH"] = "src"
            first = subprocess.run(command, cwd=ROOT, env=env, text=True,
                                   capture_output=True, check=False)
            self.assertEqual(first.returncode, 0, first.stderr)
            initial = output.read_bytes()
            second = subprocess.run(command + ["--force"], cwd=ROOT, env=env,
                                    text=True, capture_output=True, check=False)
            self.assertEqual(second.returncode, 0, second.stderr)
            self.assertEqual(output.read_bytes(), initial)
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(command, cwd=ROOT, env=env, text=True,
                                     capture_output=True, check=False)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")
        env = dict(__import__("os").environ)
        env["PYTHONPATH"] = "src"
        optimized = subprocess.run(
            [sys.executable, "-O",
             "src/typeb/rowmotion/defect_preserving_rewiring.py",
             "--verify", str(WITNESS)], cwd=ROOT, env=env, text=True,
            capture_output=True, check=False)
        self.assertNotEqual(optimized.returncode, 0)


if __name__ == "__main__":
    unittest.main()
