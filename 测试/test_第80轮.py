#!/usr/bin/env python3
"""Independent focused tests for Round 80; no target coefficients or solvers."""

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

from typeb.rowmotion import fourth_layer_two_cost_funnel as tf
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/fourth-layer-two-cost-funnel.json"
MODULE = ROOT / "src/typeb/rowmotion/fourth_layer_two_cost_funnel.py"
HASH = "b8be2bafeb9f51cfa85055758af55f0638785a6cc748e619aa43bda849b5fcbb"
BYTES = 461521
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


def independent_layers(n, label):
    """Full cost-at-most-two forward graph using only independent local code."""
    frozen = frozen_family(n)
    size = 8 + label[0]
    bounds = tuple(2 * n - 1 - 2 * i for i in range(n))
    current = {(p, int(defect(n, p) != 4)) for p in partitions(size, bounds)
               if p not in frozen and int(defect(n, p) != 4) <= 2}
    layers = {size: current}
    while size < 2 * n + 3:
        following = set()
        for p, cost in current:
            for q in children(n, p):
                new_cost = cost + int(defect(n, q) != 4)
                if q not in frozen and new_cost <= 2:
                    following.add((q, new_cost))
        current = following
        size += 1
        layers[size] = current
    return layers


class Round80Tests(unittest.TestCase):
    def test_01_complete_entry_census_and_low_defect_freezing(self):
        for n in range(7, 21):
            frozen = frozen_family(n)
            bounds = tuple(2 * n - 1 - 2 * i for i in range(n))
            for label in LABELS:
                size = 8 + label[0]
                entries = tuple(partitions(size, bounds))
                available = {p for p in entries if p not in frozen}
                self.assertEqual(available, EXPECTED[label], (n, label, available))
                self.assertTrue(all(defect(n, p) == 4 for p in available))
                self.assertFalse([p for p in entries if defect(n, p) != 4 and p not in frozen])
                recorded = tf.low.entry_census(n, label)
                self.assertEqual({tuple(p) for p in recorded["available_cost_zero_entries"]},
                                 EXPECTED[label])

    def test_02_all_two_cost_edges_and_reverse_parent_checks(self):
        for n in range(7, 17):
            for label in LABELS:
                layers = independent_layers(n, label)
                self.assertTrue(all(layers[size] for size in
                                    range(8 + label[0], 2 * n + 4)))
                for size in range(8 + label[0], 2 * n + 3):
                    parents = {p for p, cost in layers[size]}
                    for q, cost in layers[size + 1]:
                        previous_cost = cost - int(defect(n, q) != 4)
                        possible = [p for p in parents if q in children(n, p) and
                                    (p, previous_cost) in layers[size]]
                        self.assertTrue(possible, (n, label, size, q, cost))
                official = tf.two_cost_layers(n, label)
                replay = {row["size"]: {(tuple(s["vertex"]), s["cost"])
                                        for s in row["states"]}
                          for row in official}
                self.assertEqual(replay, layers)

    def test_03_common_second_funnel_and_all_three_costs(self):
        for n in range(7, 17):
            R = (2 * n - 5, 5, 2, 1)
            final = []
            for label in LABELS:
                states = independent_layers(n, label)[2 * n + 3]
                self.assertEqual(states, {(R, 0), (R, 1), (R, 2)})
                final.append(states)
                self.assertNotIn(R, frozen_family(n))
            self.assertEqual(final[0], final[1])
            self.assertEqual(final[1], final[2])
            self.assertEqual((n - 1) ** 2 - 15, n * n - 2 * n - 14)
            self.assertGreater(n * n - 11, 2 * n + 3)
            self.assertEqual(defect(n, R), 4)

    def test_04_independent_wall_and_explicit_frozen_occupants(self):
        for n in range(7, 31):
            X = 2 * n - 5
            Q, R = (X, 4, 2, 1), (X, 5, 2, 1)
            old = {sum(p): p for p in tri.canonical_chain(n, 4)}
            new_chain = independent_one_part_chain(n, 4)
            self.assertEqual(new_chain, op.one_part_chain(n, 4))
            new = {sum(p): p for p in new_chain}
            three = {sum(p): p for p in third.third_layer_chain(n, (3,))}
            self.assertEqual(old[11], (7, 4))
            self.assertEqual(tuple(new[s] for s in (12, 13, 14)),
                             ((7, 4, 1), (7, 4, 2), (7, 4, 3)))
            self.assertEqual(old[2 * n + 2], (X, 7))
            self.assertEqual(old[2 * n + 3], (X, 8))
            self.assertEqual(new[2 * n + 2], (X, 4, 3))
            self.assertEqual(new[2 * n + 3], (X, 4, 3, 1))
            self.assertEqual(three[2 * n + 2], (X + 1, 3, 2, 1))
            self.assertEqual(three[2 * n + 3], (X + 1, 4, 2, 1))
            self.assertEqual(children(n, (X, 3, 2, 1)),
                             [(X + 1, 3, 2, 1), Q])
            self.assertEqual(children(n, Q),
                             [(X + 1, 4, 2, 1), R, (X, 4, 3, 1)])

    def test_05_grid_wall_excludes_every_cost_two_grid_excursion(self):
        for n in range(7, 31):
            X = 2 * n - 5
            self.assertGreaterEqual(X, 9)
            self.assertGreaterEqual(X - 2, 7)
            # Early first charge: even the third vertex cannot return at X.
            for x in range(5, 7):
                self.assertLess(x + 2, X)
            # Late first charge requires a zero-cost grid prefix through x=7.
            for x in (X - 2, X - 1):
                self.assertGreaterEqual(x, 7)
                if x > 7:
                    for y in range(4):
                        p = (7, 4) if y == 0 else (7, 4, y)
                        self.assertIn(p, frozen_family(n))
            cert = tf.grid_wall_certificate(n)
            self.assertTrue(cert["all_grid_paths_of_cost_at_most_two_excluded"])
            self.assertEqual(cert["maximum_first_row_after_two_further_actions"], 8)

    def test_06_all_B_excursions_and_closed_return_classification(self):
        for n in range(7, 21):
            X = 2 * n - 5
            Q, R, S = (X, 4, 2, 1), (X, 5, 2, 1), (X, 4, 3, 1)
            for x in range(4, X):
                p = (x, 3, 2, 1)
                self.assertEqual(defect(n, p), 4)
                for a in range(1, len(p) + 2):
                    try:
                        middle = act(n, p, a)
                    except ValueError:
                        continue
                    if defect(n, middle) == 4:
                        continue
                    self.assertEqual((a, middle), (2, (x, 4, 2, 1)))
                    # A direct defect-four return after one charged vertex.
                    for b in range(1, len(middle) + 2):
                        try:
                            direct = act(n, middle, b)
                        except ValueError:
                            continue
                        if defect(n, direct) == 4:
                            self.assertEqual((x, b, direct), (X - 1, 1, Q))
                    # Or a second charged vertex followed by immediate return.
                    for b in range(1, len(middle) + 2):
                        try:
                            second = act(n, middle, b)
                        except ValueError:
                            continue
                        if defect(n, second) == 4:
                            continue
                        for c in range(1, len(second) + 2):
                            try:
                                q = act(n, second, c)
                            except ValueError:
                                continue
                            if defect(n, q) != 4:
                                continue
                            self.assertEqual(c, 1)
                            if second == (x + 1, 4, 2, 1):
                                self.assertEqual((x, q), (X - 2, Q))
                            elif second == (x, 5, 2, 1):
                                self.assertEqual((x, q), (X - 1, R))
                            else:
                                self.assertEqual(second, (x, 4, 3, 1))
                                self.assertEqual((x, q), (X - 1, S))
            cert = tf.excursion_certificate(n)
            self.assertEqual(cert["excursions"]["two_cost_to_Q"]["actions"], [2, 1, 1])
            self.assertEqual(cert["excursions"]["two_cost_direct_to_R"]["actions"], [2, 2, 1])
            self.assertTrue(cert["excursions"]
                            ["two_cost_blocked_third_row_return"]["terminal_frozen"])

    def test_07_only_unfrozen_exits_and_complete_family_collision_check(self):
        for n in range(7, 17):
            X = 2 * n - 5
            frozen = frozen_family(n)
            B, Q, R, S = ((X, 3, 2, 1), (X, 4, 2, 1),
                          (X, 5, 2, 1), (X, 4, 3, 1))
            self.assertEqual([q for q in children(n, B) if q not in frozen], [Q])
            self.assertEqual([q for q in children(n, Q) if q not in frozen], [R])
            self.assertIn(S, frozen)
            self.assertIn((X + 1, 3, 2, 1), third.third_layer_chain(n, (3,)))
            self.assertIn((X + 1, 4, 2, 1), third.third_layer_chain(n, (3,)))
            self.assertNotIn(R, frozen)

    def test_08_arithmetic_bound_and_no_double_counting(self):
        self.assertEqual(11 * 5 - (1 + 4 + 3 + 2 + 2) - 1, 42)
        for n in range(7, 61):
            lower = tf.lower_bound_certificate(n)
            B_plus = max(42, 51 - n)
            self.assertEqual(lower["B_4_plus"], B_plus)
            self.assertEqual(lower["frozen_fourth_layer_lower_bound"], 48)
            self.assertEqual(lower["gap_over_B_4_plus"], 48 - B_plus)
            self.assertEqual(lower["minimum_additional_prefix_cost_sum"], 6)
            self.assertEqual(lower["improvement_over_round_79_lower_bound"], 2)
            self.assertEqual(lower["improvement_over_round_78_lower_bound"], 4)
            self.assertGreater(n * n - 11, 2 * n + 3)
        self.assertEqual([48 - max(42, 51 - n) for n in (7, 8, 9)], [4, 5, 6])
        for costs in ((0, 3, 3), (1, 3, 4), (2, 3, 3), (3, 3, 3)):
            self.assertLessEqual(sum(c <= 2 for c in costs), 1)
            self.assertGreaterEqual(sum(costs), 6)

    def test_09_detailed_formula_replay_and_scope_boundaries(self):
        result = tf.build_analysis(max_n=12, formula_max_n=20)
        self.assertEqual(result["summary"]["detailed_order_count"], 6)
        self.assertEqual(result["summary"]["formula_order_count"], 14)
        self.assertEqual(result["summary"]["new_actual_stable_chains"], 0)
        for detail, formula in zip(result["detailed_orders"], result["formula_orders"]):
            self.assertEqual(detail["entries"], formula["entries"])
            self.assertEqual(detail["excursions"], formula["excursions"])
            self.assertEqual(detail["grid_wall"], formula["grid_wall"])
            self.assertEqual(detail["lower_bound"], formula["lower_bound"])
            self.assertTrue(detail["R_avoids_complete_frozen_family"])
        metadata = result["metadata"]
        for key in ("whole_fourth_layer_constructed",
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
        self.assertEqual(original["metadata"]["round"], 80)
        self.assertEqual(original["generation"]["detailed_orders"], [7, 12])
        self.assertEqual(original["generation"]["formula_orders"], [7, 60])
        self.assertEqual(original["generation"]["finite_graph_cost_budget"], 2)
        self.assertFalse(original["generation"]["reads_saved_target"])
        self.assertFalse(original["generation"]["calls_solver"])
        self.assertEqual(original["summary"]["frozen_fourth_layer_lower_bound"], 48)
        self.assertEqual(original["summary"]
                         ["gap_over_B_4_plus_at_orders_7_8_and_at_least_9"], [4, 5, 6])
        self.assertEqual(original["summary"]["new_actual_stable_chains"], 0)
        summary = tf.verify_witness(WITNESS)
        self.assertEqual(summary["maximum_formula_order"], 60)
        mutations = [
            ("metadata", "round", 79),
            ("metadata", "whole_fourth_layer_constructed", True),
            ("summary", "frozen_fourth_layer_lower_bound", 46),
            ("summary", "new_actual_stable_chains", 1),
            ("generation", "calls_solver", True),
            ("definitions", "second_funnel", "none"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for i, (section, key, value) in enumerate(mutations):
                changed = copy.deepcopy(original)
                changed[section][key] = value
                target = Path(tmp) / f"tamper-{i}.json"
                target.write_text(json.dumps(changed), encoding="utf-8")
                with mock.patch.object(tf, "build_analysis", return_value=original):
                    with self.assertRaises(tf.VerificationError):
                        tf.verify_witness(target)
            changed = copy.deepcopy(original)
            changed["detailed_orders"][0]["two_cost_graphs"]["[3, 1]"][-1]["states"] = []
            target = Path(tmp) / "tamper-funnel.json"
            target.write_text(json.dumps(changed), encoding="utf-8")
            with mock.patch.object(tf, "build_analysis", return_value=original):
                with self.assertRaises(tf.VerificationError):
                    tf.verify_witness(target)

    def test_11_invalid_inputs_no_assert_target_isolation_and_cli_behavior(self):
        for n in (6, 0, -1, True, 7.0):
            with self.assertRaises(tf.VerificationError):
                tf.validate_order(n)
            with self.assertRaises(tf.VerificationError):
                tf.second_funnel_vertex(n)
        for label in ((4,), [3, 1], None, (3, 1, 0)):
            with self.assertRaises(tf.VerificationError):
                tf.two_cost_layers(7, label)
        for args in ((6, 12), (17, 17), (12, 101), (7.0, 8)):
            with self.assertRaises(tf.VerificationError):
                tf.build_analysis(*args)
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
                                       text=True, timeout=120)
            self.assertEqual(completed.returncode, 0, completed.stderr)
            self.assertEqual(output.read_bytes(), WITNESS.read_bytes())
            report = json.loads(completed.stdout)
            self.assertEqual(report["sha256"], HASH)
            self.assertEqual(report["bytes"], BYTES)
            verified = subprocess.run([sys.executable, str(MODULE), "--verify", str(WITNESS)],
                                      env=env, capture_output=True, text=True, timeout=120)
            self.assertEqual(verified.returncode, 0, verified.stderr)
            self.assertEqual(json.loads(verified.stdout)["maximum_detailed_order"], 12)


if __name__ == "__main__":
    unittest.main(verbosity=2)
