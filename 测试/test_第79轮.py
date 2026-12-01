#!/usr/bin/env python3
"""Independent focused tests for Round 79; no target coefficients or solvers."""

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

from typeb.rowmotion import fourth_layer_low_cost_funnel as lf
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/fourth-layer-low-cost-funnel.json"
MODULE = ROOT / "src/typeb/rowmotion/fourth_layer_low_cost_funnel.py"
HASH = "b0ea9d80da2f502da68b82a42db86705fc34d79c5a0dce7c2572b95f16db7aa3"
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
    """Forward enumeration using only independent fitted/action/defect code."""
    frozen = frozen_family(n)
    size = 8 + label[0]
    bounds = tuple(2 * n - 1 - 2 * i for i in range(n))
    current = {(p, int(defect(n, p) != 4)) for p in partitions(size, bounds)
               if p not in frozen and int(defect(n, p) != 4) <= 1}
    layers = {size: current}
    while size < 2 * n + 2:
        following = set()
        for p, cost in current:
            for action in range(1, len(p) + 2):
                try:
                    q = act(n, p, action)
                except ValueError:
                    continue
                new_cost = cost + int(defect(n, q) != 4)
                if q not in frozen and new_cost <= 1:
                    following.add((q, new_cost))
        current = following
        size += 1
        layers[size] = current
    return layers


class Round79Tests(unittest.TestCase):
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
                # Every possible cost-one entry is already frozen.
                self.assertFalse([p for p in entries if defect(n, p) != 4 and p not in frozen])
                recorded = lf.entry_census(n, label)
                self.assertEqual({tuple(p) for p in recorded["available_cost_zero_entries"]},
                                 EXPECTED[label])
                self.assertTrue(recorded["every_other_entry_is_frozen"])

    def test_02_incomplete_paths_are_not_silently_dropped(self):
        for n in range(7, 17):
            for label in LABELS:
                layers = independent_layers(n, label)
                self.assertTrue(all(layers[size] for size in range(8 + label[0], 2 * n + 3)))
                # Every retained edge is checked again in the reverse direction.
                for size in range(8 + label[0], 2 * n + 2):
                    parents = {p for p, cost in layers[size]}
                    for q, cost in layers[size + 1]:
                        possible = []
                        for p in parents:
                            for action in range(1, len(p) + 2):
                                try:
                                    if act(n, p, action) == q:
                                        possible.append((p, action))
                                except ValueError:
                                    pass
                        self.assertTrue(possible, (n, label, size, q))

    def test_03_common_single_vertex_funnel_and_both_costs(self):
        for n in range(7, 17):
            final = []
            for label in LABELS:
                layers = independent_layers(n, label)
                states = layers[2 * n + 2]
                self.assertEqual(states, {((2 * n - 5, 4, 2, 1), 0),
                                          ((2 * n - 5, 4, 2, 1), 1)})
                final.append(states)
                self.assertNotIn((2 * n - 5, 4, 2, 1), frozen_family(n))
            self.assertEqual(final[0], final[1])
            self.assertEqual(final[1], final[2])
            self.assertGreater(n * n - 11, 2 * n + 2)

    def test_04_independent_wall_and_same_size_occupants(self):
        for n in range(7, 31):
            X = 2 * n - 5
            old = {sum(p): p for p in tri.canonical_chain(n, 4)}
            new_chain = independent_one_part_chain(n, 4)
            self.assertEqual(new_chain, op.one_part_chain(n, 4))
            new = {sum(p): p for p in new_chain}
            self.assertEqual(old[11], (7, 4))
            self.assertEqual(tuple(new[s] for s in (12, 13, 14)),
                             ((7, 4, 1), (7, 4, 2), (7, 4, 3)))
            self.assertEqual(old[2 * n + 2], (X, 7))
            self.assertEqual(new[2 * n + 2], (X, 4, 3))
            self.assertEqual(defect(n, (X, 4, 2, 1)), 4)

    def test_05_all_local_detours_and_closed_return_actions(self):
        for n in range(7, 21):
            X = 2 * n - 5
            # All old-defect-four channel states, including unreachable grid states
            # to the right of the wall, receive the same local two-step test.
            states = [(x, 4) for x in range(5, X)]
            states += [(x, 4, y) for x in range(5, X) for y in range(1, 4) if x > 4 > y]
            states += [(x, 3, 2, 1) for x in range(4, X)]
            for p in states:
                self.assertEqual(defect(n, p), 4)
                for a in range(1, len(p) + 2):
                    try:
                        middle = act(n, p, a)
                    except ValueError:
                        continue
                    if defect(n, middle) == 4:
                        continue
                    for b in range(1, len(middle) + 2):
                        try:
                            q = act(n, middle, b)
                        except ValueError:
                            continue
                        if defect(n, q) != 4:
                            continue
                        self.assertEqual(p[0], X - 1, (n, p, middle, q))
                        self.assertEqual(q[0], X, (n, p, middle, q))
                        if len(p) == 4:
                            self.assertEqual(p, (X - 1, 3, 2, 1))
                            self.assertEqual(middle, (X - 1, 4, 2, 1))
                            self.assertEqual(q, (X, 4, 2, 1))
                        else:
                            # Grid detours exist locally but lie beyond the x=7 wall.
                            self.assertGreater(p[0], 7)
            certificate = lf.detour_certificate(n)
            self.assertEqual(certificate["funnel"], [X, 4, 2, 1])
            self.assertEqual(certificate["charged_detour"], [X - 1, 4, 2, 1])

    def test_06_arithmetic_bound_and_no_double_counting(self):
        self.assertEqual(11 * 5 - (1 + 4 + 3 + 2 + 2) - 1, 42)
        for n in range(7, 61):
            lower = lf.lower_bound_certificate(n)
            B_plus = max(42, 51 - n)
            self.assertEqual(lower["B_4_plus"], B_plus)
            self.assertEqual(lower["frozen_fourth_layer_lower_bound"], 46)
            self.assertEqual(lower["gap_over_B_4_plus"], 46 - B_plus)
            self.assertEqual(lower["minimum_additional_prefix_cost_sum"], 4)
            self.assertEqual(lower["improvement_over_round_78_lower_bound"], 2)
            self.assertLess(n * n - 11, n * n - 10)
            self.assertGreater(n * n - 11, 2 * n + 2)
        self.assertEqual([46 - max(42, 51 - n) for n in (7, 8, 9)], [2, 3, 4])
        # Sorted costs: at most one is <=1, hence the second and third are >=2.
        for costs in ((0, 2, 2), (1, 2, 3), (2, 2, 2)):
            self.assertLessEqual(sum(c <= 1 for c in costs), 1)
            self.assertGreaterEqual(sum(costs), 4)

    def test_07_detailed_formula_replay_and_scope_boundaries(self):
        result = lf.build_analysis(max_n=12, formula_max_n=20)
        self.assertEqual(result["summary"]["detailed_order_count"], 6)
        self.assertEqual(result["summary"]["formula_order_count"], 14)
        self.assertEqual(result["summary"]["new_actual_stable_chains"], 0)
        for detail, formula in zip(result["detailed_orders"], result["formula_orders"]):
            self.assertEqual(detail["entries"], formula["entries"])
            self.assertEqual(detail["detour"], formula["detour"])
            self.assertEqual(detail["lower_bound"], formula["lower_bound"])
            self.assertTrue(detail["funnel_avoids_complete_frozen_family"])
        metadata = result["metadata"]
        for key in ("whole_fourth_layer_constructed",
                    "exact_frozen_fourth_layer_minimum_proved",
                    "general_B_4_plus_proved_sharp_or_nonsharp",
                    "C002_proved", "C002_disproved", "natural_area_partner_found",
                    "complete_target_string_decomposition", "original_problem_solved"):
            self.assertFalse(metadata[key])

    def test_08_official_witness_hash_size_and_content(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), 326076)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), HASH)
        data = json.loads(raw)
        self.assertEqual(data["metadata"]["round"], 79)
        self.assertEqual(data["generation"]["detailed_orders"], [7, 12])
        self.assertEqual(data["generation"]["formula_orders"], [7, 60])
        self.assertEqual(data["generation"]["finite_graph_cost_budget"], 1)
        self.assertFalse(data["generation"]["reads_saved_target"])
        self.assertFalse(data["generation"]["calls_solver"])
        self.assertEqual(data["summary"]["frozen_fourth_layer_lower_bound"], 46)
        self.assertEqual(data["summary"]["gap_over_B_4_plus_at_orders_7_8_and_at_least_9"],
                         [2, 3, 4])
        self.assertEqual(data["summary"]["new_actual_stable_chains"], 0)

    def test_09_readonly_reconstruction_and_seven_tamper_rejections(self):
        summary = lf.verify_witness(WITNESS)
        self.assertEqual(summary["maximum_formula_order"], 60)
        original = json.loads(WITNESS.read_text(encoding="utf-8"))
        mutations = [
            ("metadata", "round", 78),
            ("metadata", "whole_fourth_layer_constructed", True),
            ("summary", "frozen_fourth_layer_lower_bound", 44),
            ("summary", "new_actual_stable_chains", 1),
            ("generation", "calls_solver", True),
            ("definitions", "funnel", "none"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for i, (section, key, value) in enumerate(mutations):
                changed = copy.deepcopy(original)
                changed[section][key] = value
                target = Path(tmp) / f"tamper-{i}.json"
                target.write_text(json.dumps(changed), encoding="utf-8")
                with mock.patch.object(lf, "build_analysis", return_value=original):
                    with self.assertRaises(lf.VerificationError):
                        lf.verify_witness(target)
            changed = copy.deepcopy(original)
            changed["detailed_orders"][0]["low_cost_graphs"]["[3, 1]"][-1]["states"] = []
            target = Path(tmp) / "tamper-funnel.json"
            target.write_text(json.dumps(changed), encoding="utf-8")
            with mock.patch.object(lf, "build_analysis", return_value=original):
                with self.assertRaises(lf.VerificationError):
                    lf.verify_witness(target)

    def test_10_invalid_inputs_no_assert_and_target_solver_isolation(self):
        for n in (6, 0, -1, True, 7.0):
            with self.assertRaises(lf.VerificationError):
                lf.validate_order(n)
        for label in ((4,), [3, 1], None, (3, 1, 0)):
            with self.assertRaises(lf.VerificationError):
                lf.entry_census(7, label)
        for args in ((6, 12), (17, 17), (12, 101), (7.0, 8)):
            with self.assertRaises(lf.VerificationError):
                lf.build_analysis(*args)
        for n in (6, 7.0, True):
            with self.assertRaises(lf.VerificationError):
                lf.funnel_vertex(n)
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        source = MODULE.read_text(encoding="utf-8")
        for forbidden in ("cat(B", "read_target", "subprocess", "scipy", "z3"):
            self.assertNotIn(forbidden, source)

    def test_11_cli_determinism_overwrite_verify_and_optimized_refusal(self):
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
            self.assertEqual(report["bytes"], 326076)
            verified = subprocess.run([sys.executable, str(MODULE), "--verify", str(WITNESS)],
                                      env=env, capture_output=True, text=True, timeout=120)
            self.assertEqual(verified.returncode, 0, verified.stderr)
            self.assertEqual(json.loads(verified.stdout)["maximum_detailed_order"], 12)


if __name__ == "__main__":
    unittest.main(verbosity=2)
