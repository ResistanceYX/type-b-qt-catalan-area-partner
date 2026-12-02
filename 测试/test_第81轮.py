#!/usr/bin/env python3
"""Independent focused tests for Round 81; no target coefficients or solvers."""

from __future__ import annotations

import ast
import copy
import functools
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from typeb.rowmotion import fourth_layer_linear_cost as lc
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/fourth-layer-linear-cost.json"
MODULE = ROOT / "src/typeb/rowmotion/fourth_layer_linear_cost.py"
HASH = "7728cdcf8921211c900c902b21dde7c7b1dd80032a5be2dabe268934063274f1"
BYTES = 425355
LABELS = ((3, 1), (2, 2), (2, 1, 1))
EXPECTED = {
    (3, 1): {(6, 4, 1), (5, 4, 2), (5, 3, 2, 1)},
    (2, 2): {(5, 4, 1), (4, 3, 2, 1)},
    (2, 1, 1): {(5, 4, 1), (4, 3, 2, 1)},
}


def fitted(n, p):
    return (type(p) is tuple and 1 <= len(p) <= n and
            all(type(x) is int and x > 0 for x in p) and
            all(p[i] > p[i + 1] for i in range(len(p) - 1)) and
            all(x <= 2 * n - 1 - 2 * i for i, x in enumerate(p)))


def defect(n, p):
    return min(sum(p[1::2]), 2 * n - 1 - p[0])


def act(n, p, a):
    if not fitted(n, p) or type(a) is not int or not 1 <= a <= len(p) + 1:
        raise ValueError((n, p, a))
    row = list(p)
    if a == len(row) + 1:
        row.append(1)
    else:
        row[a - 1] += 1
    result = tuple(row)
    if not fitted(n, result):
        raise ValueError((n, p, a, result))
    return result


def children(n, p):
    result = []
    for action in range(1, len(p) + 2):
        try:
            result.append(act(n, p, action))
        except ValueError:
            pass
    return result


def partitions(size, bounds, prefix=()):
    if size == 0:
        if prefix:
            yield prefix
        return
    if not bounds:
        return
    upper = min(size, bounds[0], prefix[-1] - 1 if prefix else size)
    for value in range(upper, 0, -1):
        yield from partitions(size - value, bounds[1:], prefix + (value,))


def independent_paths(n):
    """Direct closed forms, deliberately not calling the module constructor."""
    X = 2 * n - 5
    B = [(x, 3, 2, 1) for x in range(4, X + 1)]
    second = ([(5, 4, 1), (6, 4, 1), (6, 5, 1)] +
              [(x, 5, 1) for x in range(7, X + 1)])
    fourth = ([(5, 4, 2), (6, 4, 2), (6, 4, 2, 1)] +
              [(x, 4, 2, 1) for x in range(7, X + 1)])
    return {(3, 1): fourth, (2, 2): second, (2, 1, 1): B}


@functools.lru_cache(maxsize=None)
def frozen_family(n):
    frozen = set().union(*(set(c) for c in tri.augmented_chains(n)))
    for label in third.LABELS:
        frozen.update(third.third_layer_chain(n, label))
    for r in range(4, n - 2):
        frozen.update(op.one_part_chain(n, r))
    return frozen


def independent_one_part_chain(n, r):
    p = (r + 3, r, r - 3)
    actions = [3, 3] + [1] * (2 * n - 2 * r - 4)
    actions += [a for k in range(4, r + 2) for a in range(4, k + 1)]
    actions += [a for k in range(r + 2, n) for a in range(2, k + 1)]
    actions += list(range(2, n))
    actions += [a for j in range(n, r + 2, -1)
                for a in ([2, j] + list(range(3, j - 1)))]
    actions += list(range(2, r + 2))
    triangular = [a for k in range(1, r + 1) for a in [k] * (r - k + 1)]
    actions += triangular[:r * (r + 1) // 2 - r + 1]
    result = [p]
    for action in actions:
        p = act(n, p, action)
        result.append(p)
    return result


class Round81Tests(unittest.TestCase):
    def test_01_entry_assignment_and_common_trunk_arithmetic(self):
        for n in range(7, 61):
            X, K, L = 2 * n - 5, 2 * n - 12, 2 * n - 11
            self.assertEqual((K, L), (X - 7, X - 6))
            self.assertGreaterEqual(K, 2)
            self.assertEqual(sum((7, 3, 2, 1)), 13)
            self.assertEqual(defect(n, (7, 3, 2, 1)), 4)
            self.assertGreater(n * n - 11, 13)
            for x in range(4, 7):
                self.assertLess(x + K, X)
            for c in range(K + 1):
                self.assertGreaterEqual(X - c, 7)
            trunk = lc.common_trunk_certificate(n)
            self.assertEqual(trunk["common_vertex"], [7, 3, 2, 1])
            self.assertEqual(trunk["cost_budget_K"], K)
            self.assertTrue(trunk["at_most_one_disjoint_prefix_has_cost_at_most_K"])
            for row in trunk["entries"]:
                label = tuple(row["label"])
                self.assertEqual({tuple(p) for p in row["available_cost_zero_entries"]},
                                 EXPECTED[label])
            paths = independent_paths(n)
            self.assertEqual(paths[(3, 1)][0], (5, 4, 2))
            self.assertEqual(paths[(2, 2)][0], (5, 4, 1))
            self.assertEqual(paths[(2, 1, 1)][0], (4, 3, 2, 1))

    def test_02_independent_closed_paths_edges_costs_and_lengths(self):
        for n in range(7, 41):
            X, L = 2 * n - 5, 2 * n - 11
            paths = independent_paths(n)
            official = lc.transport_paths(n)
            for label, path in paths.items():
                self.assertEqual(tuple(path), official[label], (n, label))
                self.assertTrue(all(fitted(n, p) for p in path))
                self.assertEqual(len(path), 2 * n - 8)
                self.assertEqual([sum(p) for p in path],
                                 list(range(sum(path[0]), sum(path[-1]) + 1)))
                for parent, child in zip(path, path[1:]):
                    difference = [b - a for a, b in
                                  zip(parent + (0,) * (n - len(parent)),
                                      child + (0,) * (n - len(child)))]
                    self.assertEqual(sorted(difference, reverse=True),
                                     [1] + [0] * (n - 1))
                    self.assertIn(child, children(n, parent))
                defects = [defect(n, p) for p in path]
                self.assertTrue(set(defects) <= {4, 5})
                expected = 0 if label == (2, 1, 1) else L
                self.assertEqual(sum(d != 4 for d in defects), expected)
                self.assertEqual(path[-1][0], X)
                self.assertEqual(defects[-1], 4)
            self.assertEqual(sum(lc.path_cost(n, tuple(paths[label]))
                               for label in LABELS), 4 * n - 22)

    def test_03_pairwise_disjointness_terminals_and_sharp_network_value(self):
        for n in range(7, 61):
            X = 2 * n - 5
            paths = independent_paths(n)
            expected = {(3, 1): (X, 4, 2, 1), (2, 2): (X, 5, 1),
                        (2, 1, 1): (X, 3, 2, 1)}
            for i, label in enumerate(LABELS):
                self.assertEqual(paths[label][-1], expected[label])
                for other in LABELS[:i]:
                    self.assertFalse(set(paths[label]) & set(paths[other]),
                                     (n, label, other))
            cert = lc.transport_certificate(n)
            self.assertTrue(cert["pairwise_vertex_disjoint"])
            self.assertEqual(cert["costs_in_label_order"], [2 * n - 11, 2 * n - 11, 0])
            self.assertEqual(cert["sharp_entry_to_first_return_total_cost"], 4 * n - 22)
            self.assertFalse(cert["complete_prefixes_constructed"])
            self.assertEqual(cert["complete_stable_chains_constructed"], 0)

    def test_04_complete_frozen_family_collision_regression(self):
        for n in range(7, 17):
            frozen = frozen_family(n)
            paths = independent_paths(n)
            for label, path in paths.items():
                collisions = set(path) & frozen
                self.assertFalse(collisions, (n, label, collisions))
            cert = lc.transport_certificate(n, detailed=True)
            self.assertTrue(cert["complete_frozen_set_checked"])
            self.assertTrue(cert["frozen_avoidance"]
                            ["all_three_segments_avoid_complete_frozen_family"])

    def test_05_symbolic_early_owner_shapes_and_suffix_separation(self):
        for n in range(7, 41):
            maximum = 2 * n + 2
            paths = independent_paths(n)
            new = set().union(*(set(p) for p in paths.values()))
            for d in (4, 5):
                early = [p for p in tri.canonical_interior(n, d) if sum(p) <= maximum]
                self.assertTrue(early)
                self.assertFalse(new & set(early))
                for p in early:
                    if len(p) > 2:
                        self.assertEqual((n, d, p), (7, 5, (8, 7, 1)))
            for r in (4, 5):
                if r > n - 3:
                    continue
                chain = independent_one_part_chain(n, r)
                self.assertEqual(chain, op.one_part_chain(n, r))
                early = [p for p in chain if sum(p) <= maximum]
                self.assertFalse(new & set(early), (n, r))
                self.assertTrue(all(len(p) == 3 for p in early))
            canonical_suffix = min(n * n - d * (d + 1) // 2 + 1
                                   for d in range(1, n))
            one_part_suffix = min(n * n - r * (r + 1) // 2
                                  for r in range(4, n - 2))
            self.assertGreater(min(canonical_suffix, one_part_suffix, n * n - 6),
                               maximum)
            cert = lc.early_frozen_avoidance_certificate(n)
            self.assertTrue(cert["modified_suffixes_start_above_new_segments"])
            self.assertTrue(cert["low_layers_excluded_by_old_defect_at_most_three"])
            self.assertTrue(cert["layers_at_least_six_excluded_by_old_defect"])

    def test_06_negative_regressions_for_illegal_and_colliding_shortcuts(self):
        for n in range(7, 21):
            X = 2 * n - 5
            with self.assertRaises(ValueError):
                act(n, (6, 4, 1), 4)  # (6,4,1,1) is not strict.
            self.assertEqual(act(n, (6, 4, 2), 4), (6, 4, 2, 1))
            naive = ([(5, 4, 2), (6, 4, 2), (6, 5, 2)] +
                     [(x, 5, 2) for x in range(7, X + 1)])
            self.assertEqual(sum(defect(n, p) != 4 for p in naive), 2 * n - 11)
            if n == 7:
                self.assertFalse(set(naive) & frozen_family(n))
            else:
                self.assertIn((8, 5, 2), naive)
                self.assertIn((8, 5, 2), independent_one_part_chain(n, 5))
                self.assertIn((8, 5, 2), frozen_family(n))
            replacement = independent_paths(n)[(3, 1)]
            self.assertNotIn((8, 5, 2), replacement)

    def test_07_displayed_optimum_has_a_real_continuation_obstruction(self):
        for n in range(7, 41):
            X = 2 * n - 5
            paths = independent_paths(n)
            B, Q = paths[(2, 1, 1)][-1], paths[(3, 1)][-1]
            first = (X + 1, 3, 2, 1)
            self.assertEqual(children(n, B), [first, Q])
            self.assertIn(first, third.third_layer_chain(n, (3,)))
            self.assertIn(Q, paths[(3, 1)])
            self.assertEqual(sum(Q), sum(B) + 1)
            cert = lc.continuation_obstruction_certificate(n)
            self.assertFalse(cert["displayed_triple_can_jointly_extend_without_rewiring"])
            self.assertFalse(cert["other_optimal_triples_or_rewiring_excluded"])

    def test_08_linear_lower_bound_and_no_double_counting(self):
        self.assertEqual(11 * 5 - (1 + 4 + 3 + 2 + 2) - 1, 42)
        for n in range(7, 101):
            lower = lc.lower_bound_certificate(n)
            B_plus = max(42, 51 - n)
            self.assertEqual(lower["B_4_plus"], B_plus)
            self.assertEqual(lower["other_two_prefix_costs_at_least"], 2 * n - 11)
            self.assertEqual(lower["minimum_additional_prefix_cost_sum"], 4 * n - 22)
            self.assertEqual(lower["frozen_fourth_layer_lower_bound"], 4 * n + 20)
            self.assertEqual(lower["gap_over_B_4_plus"], 4 * n + 20 - B_plus)
            self.assertEqual(lower["improvement_over_round_80_lower_bound"], 4 * n - 28)
            self.assertTrue(lower["entry_to_first_return_minimum_is_sharp"])
            self.assertFalse(lower["complete_prefix_minimum_is_sharp"])
            self.assertFalse(lower["exact_frozen_minimum_claimed"])
            self.assertGreater(n * n - 11, 13)
        self.assertEqual([4 * n + 20 for n in (7, 8, 9)], [48, 52, 56])
        self.assertEqual([4 * n + 20 - max(42, 51 - n) for n in (7, 8, 9)],
                         [4, 9, 14])

    def test_09_detailed_formula_replay_and_scope_boundaries(self):
        result = lc.build_analysis(max_n=8, formula_max_n=10)
        self.assertEqual(result["summary"]["detailed_order_count"], 2)
        self.assertEqual(result["summary"]["formula_order_count"], 4)
        self.assertEqual(result["summary"]["new_actual_stable_chains"], 0)
        for detail, formula in zip(result["detailed_orders"], result["formula_orders"]):
            self.assertEqual(detail["trunk"], formula["trunk"])
            self.assertEqual(detail["lower_bound"], formula["lower_bound"])
            self.assertTrue(detail["transport"]["complete_frozen_set_checked"])
            self.assertFalse(formula["transport"]["complete_frozen_set_checked"])
            self.assertTrue(formula["transport"]["frozen_avoidance"]
                            ["all_three_segments_avoid_complete_frozen_family"])
        metadata = result["metadata"]
        self.assertTrue(metadata["entry_to_first_return_minimum_proved_sharp"])
        for key in ("displayed_optimal_triple_directly_extendable",
                    "whole_fourth_layer_constructed",
                    "exact_frozen_fourth_layer_minimum_proved",
                    "general_B_4_plus_proved_sharp_or_nonsharp",
                    "C002_proved", "C002_disproved", "natural_area_partner_found",
                    "complete_target_string_decomposition", "original_problem_solved"):
            self.assertFalse(metadata[key])

    def test_10_official_witness_hash_size_readonly_and_tamper_rejections(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), HASH)
        original = json.loads(raw)
        self.assertEqual(original["metadata"]["round"], 81)
        self.assertEqual(original["generation"]["detailed_orders"], [7, 12])
        self.assertEqual(original["generation"]["formula_orders"], [7, 60])
        self.assertFalse(original["generation"]["reads_saved_target"])
        self.assertFalse(original["generation"]["calls_solver"])
        self.assertEqual(original["summary"]["frozen_fourth_layer_lower_bound_formula"],
                         "4n+20")
        self.assertEqual(original["summary"]["minimum_additional_prefix_cost_sum_formula"],
                         "4n-22")
        self.assertEqual(original["summary"]["new_actual_stable_chains"], 0)
        summary = lc.verify_witness(WITNESS)
        self.assertEqual(summary["maximum_formula_order"], 60)
        mutations = [
            ("metadata", "round", 80),
            ("metadata", "whole_fourth_layer_constructed", True),
            ("metadata", "displayed_optimal_triple_directly_extendable", True),
            ("summary", "frozen_fourth_layer_lower_bound_formula", "48"),
            ("summary", "new_actual_stable_chains", 3),
            ("generation", "calls_solver", True),
            ("definitions", "common_trunk", "none"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for i, (section, key, value) in enumerate(mutations):
                changed = copy.deepcopy(original)
                changed[section][key] = value
                target = Path(tmp) / f"tamper-{i}.json"
                target.write_text(json.dumps(changed), encoding="utf-8")
                with mock.patch.object(lc, "build_analysis", return_value=original):
                    with self.assertRaises(lc.VerificationError):
                        lc.verify_witness(target)
            changed = copy.deepcopy(original)
            changed["detailed_orders"][0]["transport"]["paths"]["[3, 1]"]["cost"] = 4
            target = Path(tmp) / "tamper-path.json"
            target.write_text(json.dumps(changed), encoding="utf-8")
            with mock.patch.object(lc, "build_analysis", return_value=original):
                with self.assertRaises(lc.VerificationError):
                    lc.verify_witness(target)

    def test_11_invalid_inputs_no_assert_target_isolation_and_cli_behavior(self):
        for n in (6, 0, -1, True, 7.0):
            with self.assertRaises(lc.VerificationError):
                lc.validate_order(n)
            with self.assertRaises(lc.VerificationError):
                lc.parameters(n)
            with self.assertRaises(lc.VerificationError):
                lc.common_trunk_vertex(n)
            with self.assertRaises(lc.VerificationError):
                lc.transport_paths(n)
        for args in ((6, 12), (17, 17), (12, 101), (7.0, 8)):
            with self.assertRaises(lc.VerificationError):
                lc.build_analysis(*args)
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        source = MODULE.read_text(encoding="utf-8")
        for forbidden in ("cat(B", "read_target", "subprocess", "scipy", "z3"):
            self.assertNotIn(forbidden, source)

        env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
        with tempfile.TemporaryDirectory() as tmp:
            left, right = Path(tmp) / "left.json", Path(tmp) / "right.json"
            command = [sys.executable, str(MODULE), "--max-n", "7",
                       "--formula-max-n", "8"]
            first = subprocess.run(command + ["--output", str(left)], env=env,
                                   capture_output=True, text=True, timeout=120)
            second = subprocess.run(command + ["--output", str(right)], env=env,
                                    capture_output=True, text=True, timeout=120)
            self.assertEqual(first.returncode, 0, first.stderr)
            self.assertEqual(second.returncode, 0, second.stderr)
            self.assertEqual(left.read_bytes(), right.read_bytes())
            refuse = subprocess.run(command + ["--output", str(left)], env=env,
                                    capture_output=True, text=True, timeout=120)
            self.assertNotEqual(refuse.returncode, 0)
            optimized = subprocess.run([sys.executable, "-O", str(MODULE),
                                        "--max-n", "7", "--formula-max-n", "7"],
                                       env=env, capture_output=True, text=True, timeout=120)
            self.assertNotEqual(optimized.returncode, 0)
            verified = subprocess.run([sys.executable, str(MODULE), "--verify", str(left)],
                                      env=env, capture_output=True, text=True, timeout=120)
            self.assertEqual(verified.returncode, 0, verified.stderr)
            both = subprocess.run([sys.executable, str(MODULE), "--verify", str(left),
                                   "--output", str(right)], env=env,
                                  capture_output=True, text=True, timeout=120)
            self.assertNotEqual(both.returncode, 0)

    def test_12_official_witness_deterministic_bytes_and_summary(self):
        env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "rebuilt.json"
            command = [sys.executable, str(MODULE), "--output", str(output)]
            completed = subprocess.run(command, env=env, capture_output=True,
                                       text=True, timeout=180)
            self.assertEqual(completed.returncode, 0, completed.stderr)
            self.assertEqual(output.read_bytes(), WITNESS.read_bytes())
            report = json.loads(completed.stdout)
            self.assertEqual(report["sha256"], HASH)
            self.assertEqual(report["bytes"], BYTES)
            verified = subprocess.run([sys.executable, str(MODULE), "--verify", str(WITNESS)],
                                      env=env, capture_output=True, text=True, timeout=180)
            self.assertEqual(verified.returncode, 0, verified.stderr)
            self.assertEqual(json.loads(verified.stdout)["maximum_detailed_order"], 12)


if __name__ == "__main__":
    unittest.main(verbosity=2)
