#!/usr/bin/env python3
"""Independent focused tests for Round 82; no target coefficients or solvers."""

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

from typeb.rowmotion import fourth_layer_continuation_sharpness as cs
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/fourth-layer-continuation-sharpness.json"
MODULE = ROOT / "src/typeb/rowmotion/fourth_layer_continuation_sharpness.py"
HASH = "ad07cd82d8d48e6b05bf908b42825fcfa6fdc3b3e265b01bdc1af1941a39e117"
BYTES = 490430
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


def independent_paths(n):
    """Direct closed forms, deliberately not calling the module constructor."""
    X = 2 * n - 5
    zero = ([(x, 3, 2, 1) for x in range(4, X + 1)] +
            [(X, 4, 2, 1), (X, 5, 2, 1)])
    second = ([(5, 4, 1), (6, 4, 1), (6, 5, 1)] +
              [(x, 5, 1) for x in range(7, X + 1)] +
              [(X, 6, 1), (X, 7, 1)])
    if n == 7:
        detour = ([(5, 4, 2), (6, 4, 2), (6, 5, 2)] +
                  [(x, 5, 2) for x in range(7, X + 1)] + [(X, 6, 2)])
    else:
        detour = ([(5, 4, 2), (6, 4, 2), (6, 5, 2), (7, 5, 2), (7, 6, 2)] +
                  [(x, 6, 2) for x in range(8, X + 1)])
    return {(3, 1): detour, (2, 2): second, (2, 1, 1): zero}


def independent_candidates(n):
    X = 2 * n - 5
    result = {}
    for y in (1, 2, 3):
        result[f"second_y{y}"] = ([(6, 4, y), (6, 5, y)] +
                                  [(x, 5, y) for x in range(7, X + 1)])
        if y >= 2:
            result[f"fourth_y{y}"] = ([(6, 4, y), (6, 4, y, 1)] +
                                      [(x, 4, y, 1) for x in range(7, X + 1)])
    return result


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


def all_low_cost_paths(n, label, budget):
    """Independent finite enumeration through 2n+3, retaining every path."""
    frozen = frozen_family(n)
    size = 8 + label[0]
    states = {(p, 0): [(p,)] for p in EXPECTED[label] if p not in frozen}
    end = 2 * n + 3
    while size < end:
        following = {}
        for (p, cost), paths in states.items():
            for q in children(n, p):
                if q in frozen:
                    continue
                new_cost = cost + int(defect(n, q) != 4)
                if new_cost > budget:
                    continue
                following.setdefault((q, new_cost), []).extend(path + (q,) for path in paths)
        states = following
        size += 1
    X = 2 * n - 5
    return [path for paths in states.values() for path in paths
            if any(p[0] == X and defect(n, p) == 4 for p in path)]


def has_disjoint_triple_at_total(n, total):
    L = 2 * n - 11
    data = {label: all_low_cost_paths(n, label, L) for label in LABELS}
    for zero_label in LABELS:
        others = [label for label in LABELS if label != zero_label]
        zeros = [path for path in data[zero_label]
                 if sum(defect(n, p) != 4 for p in path) == 0]
        for zero in zeros:
            zero_set = set(zero)
            left = [path for path in data[others[0]]
                    if sum(defect(n, p) != 4 for p in path) <= total]
            right = [path for path in data[others[1]]
                     if sum(defect(n, p) != 4 for p in path) <= total]
            for a in left:
                ca = sum(defect(n, p) != 4 for p in a)
                if zero_set & set(a):
                    continue
                for b in right:
                    cb = sum(defect(n, p) != 4 for p in b)
                    if ca + cb != total:
                        continue
                    if not zero_set & set(b) and not set(a) & set(b):
                        return True
    return False


class Round82Tests(unittest.TestCase):
    def test_01_entry_assignment_parameters_and_terminals(self):
        for n in range(7, 61):
            X, L = 2 * n - 5, 2 * n - 11
            par = cs.parameters(n)
            self.assertEqual((par["X"], par["L"], par["end_size"]), (X, L, 2 * n + 3))
            self.assertEqual(par["minimum_total_cost"], 2 * L + int(n >= 8))
            for label in LABELS:
                entry = cs.low.entry_census(n, label)
                self.assertEqual({tuple(p) for p in entry["available_cost_zero_entries"]},
                                 EXPECTED[label])
            paths = independent_paths(n)
            self.assertEqual(paths[(3, 1)][0], (5, 4, 2))
            self.assertEqual(paths[(2, 2)][0], (5, 4, 1))
            self.assertEqual(paths[(2, 1, 1)][0], (4, 3, 2, 1))
            self.assertEqual([paths[label][-1] for label in LABELS],
                             [(X, 6, 2), (X, 7, 1), (X, 5, 2, 1)])

    def test_02_independent_closed_paths_edges_costs_and_first_returns(self):
        for n in range(7, 41):
            X, L = 2 * n - 5, 2 * n - 11
            paths = independent_paths(n)
            official = cs.continuation_paths(n)
            for label, path in paths.items():
                self.assertEqual(tuple(path), official[label], (n, label))
                self.assertTrue(all(fitted(n, p) for p in path))
                self.assertEqual([sum(p) for p in path],
                                 list(range(sum(path[0]), 2 * n + 4)))
                for parent, child in zip(path, path[1:]):
                    difference = [b - a for a, b in
                                  zip(parent + (0,) * (n - len(parent)),
                                      child + (0,) * (n - len(child)))]
                    self.assertEqual(sorted(difference, reverse=True), [1] + [0] * (n - 1))
                    self.assertIn(child, children(n, parent))
                defects = [defect(n, p) for p in path]
                self.assertTrue(set(defects) <= {4, 5, 6})
                expected = 0 if label == (2, 1, 1) else L + int(label == (3, 1) and n >= 8)
                self.assertEqual(sum(d != 4 for d in defects), expected)
                hits = [i for i, p in enumerate(path) if p[0] == X and defects[i] == 4]
                self.assertTrue(hits)
                self.assertLessEqual(sum(path[hits[0]]), 2 * n + 3)
                self.assertEqual(defects[-1], 4)
            self.assertEqual(sum(cs.path_cost(n, tuple(paths[label])) for label in LABELS),
                             2 * L + int(n >= 8))

    def test_03_pairwise_disjointness_and_piecewise_sharp_value(self):
        for n in range(7, 61):
            paths = independent_paths(n)
            for i, label in enumerate(LABELS):
                for other in LABELS[:i]:
                    self.assertFalse(set(paths[label]) & set(paths[other]), (n, label, other))
            cert = cs.transport_certificate(n)
            self.assertTrue(cert["pairwise_vertex_disjoint"])
            self.assertTrue(cert["all_first_returns_occur_by_end_size"])
            self.assertTrue(cert["sharp_through_size_2n_plus_3"])
            self.assertEqual(cert["total_cost"], 4 * n - 22 + int(n >= 8))
            self.assertFalse(cert["complete_prefixes_constructed"])
            self.assertEqual(cert["complete_stable_chains_constructed"], 0)

    def test_04_complete_frozen_family_collision_regression(self):
        for n in range(7, 17):
            frozen = frozen_family(n)
            for label, path in independent_paths(n).items():
                collisions = set(path) & frozen
                self.assertFalse(collisions, (n, label, collisions))
            cert = cs.transport_certificate(n, detailed=True)
            self.assertTrue(cert["complete_frozen_set_checked"])
            self.assertTrue(cert["frozen_avoidance"]["all_three_segments_avoid_complete_frozen_family"])

    def test_05_symbolic_early_owner_shapes_and_suffix_separation(self):
        for n in range(7, 41):
            maximum = 2 * n + 3
            paths = independent_paths(n)
            new = set().union(*(set(p) for p in paths.values()))
            for d in range(4, min(6, n - 2) + 1):
                early = [p for p in tri.canonical_interior(n, d) if sum(p) <= maximum]
                self.assertTrue(early)
                self.assertFalse(new & set(early))
                for p in early:
                    if len(p) > 2:
                        self.assertIn((n, d, p), {
                            (7, 5, (8, 7, 1)), (7, 5, (8, 7, 2)),
                            (8, 6, (9, 8, 1)), (8, 6, (9, 8, 2))})
            for r in range(4, n - 2):
                chain = independent_one_part_chain(n, r)
                self.assertEqual(chain, op.one_part_chain(n, r))
                early = [p for p in chain if sum(p) <= maximum]
                self.assertFalse(new & set(early), (n, r))
                self.assertTrue(all(len(p) >= 3 and p[1] == r and p[2] >= r - 3 for p in early))
            canonical_suffix = min(n * n - d * (d + 1) // 2 + 1 for d in range(1, n))
            one_part_suffix = min(n * n - r * (r + 1) // 2 for r in range(4, n - 2))
            self.assertGreater(min(canonical_suffix, one_part_suffix, n * n - 6), maximum)
            cert = cs.early_frozen_avoidance_certificate(n)
            self.assertTrue(cert["modified_suffixes_start_above_new_segments"])
            self.assertTrue(cert["canonical_layers_at_least_seven_excluded_by_old_defect"])

    def test_06_five_first_return_channels_and_negative_regressions(self):
        for n in range(7, 41):
            X, L = 2 * n - 5, 2 * n - 11
            independent = independent_candidates(n)
            official = cs.first_return_candidates(n)
            self.assertEqual(set(independent), set(official))
            for name, path in independent.items():
                self.assertEqual([list(p) for p in path], official[name]["vertices"])
                self.assertEqual(sum(defect(n, p) != 4 for p in path), L)
                self.assertTrue(all(q in children(n, p) for p, q in zip(path, path[1:])))
            with self.assertRaises(ValueError):
                act(n, (6, 4, 1), 4)
            self.assertEqual(act(n, (6, 4, 2), 4), (6, 4, 2, 1))
            direct = independent["second_y2"]
            if n == 7:
                self.assertFalse(set(direct) & frozen_family(n))
            else:
                self.assertIn((8, 5, 2), direct)
                self.assertIn((8, 5, 2), independent_one_part_chain(n, 5))
                self.assertIn((8, 5, 3), independent["second_y3"])
                self.assertIn((8, 5, 3), independent_one_part_chain(n, 5))
            self.assertIn((X, 4, 3, 1), independent_one_part_chain(n, 4))
            if n >= 8:
                self.assertIn((7, 6, 2), independent_paths(n)[(3, 1)])
            else:
                self.assertNotIn((7, 6, 2), independent_paths(n)[(3, 1)])

    def test_07_zero_path_forcing_and_general_2L_exclusion_certificate(self):
        for n in range(7, 61):
            X = 2 * n - 5
            B, Q, R = (X, 3, 2, 1), (X, 4, 2, 1), (X, 5, 2, 1)
            self.assertEqual(children(n, B), [(X + 1, 3, 2, 1), Q])
            self.assertIn((X + 1, 3, 2, 1), third.third_layer_chain(n, (3,)))
            zero = independent_paths(n)[(2, 1, 1)]
            self.assertEqual(zero[-3:], [B, Q, R])
            cert = cs.continuation_obstruction_certificate(n)
            self.assertTrue(cert["cost_L_equality_forces_only_row_one_after_first_charge"])
            self.assertTrue(cert["same_channel_paths_share_first_charge_parent"])
            self.assertEqual(cert["order_at_least_eight_total_2L_impossible"], n >= 8)
            if n >= 8:
                self.assertEqual(cert["surviving_channels_at_this_order"], ["second_y1", "fourth_y2"])
            else:
                self.assertIn("second_y2", cert["surviving_channels_at_this_order"])

    def test_08_exhaustive_order_seven_and_eight_low_cost_triples(self):
        self.assertTrue(has_disjoint_triple_at_total(7, 6))
        self.assertFalse(has_disjoint_triple_at_total(8, 10))
        self.assertFalse(has_disjoint_triple_at_total(8, 9))
        paths = independent_paths(8)
        self.assertEqual(sum(sum(defect(8, p) != 4 for p in paths[label]) for label in LABELS), 11)

    def test_09_piecewise_lower_bound_detailed_formula_replay_and_scope(self):
        self.assertEqual(11 * 5 - (1 + 4 + 3 + 2 + 2) - 1, 42)
        for n in range(7, 101):
            lower = cs.lower_bound_certificate(n)
            correction = int(n >= 8)
            B_plus = max(42, 51 - n)
            self.assertEqual(lower["B_4_plus"], B_plus)
            self.assertEqual(lower["continuation_correction"], correction)
            self.assertEqual(lower["minimum_additional_prefix_cost_sum"], 4 * n - 22 + correction)
            self.assertEqual(lower["frozen_fourth_layer_lower_bound"], 4 * n + 20 + correction)
            self.assertEqual(lower["gap_over_B_4_plus"], 4 * n + 20 + correction - B_plus)
            self.assertEqual(lower["improvement_over_round_81_lower_bound"], correction)
            self.assertTrue(lower["truncated_network_minimum_is_sharp"])
            self.assertFalse(lower["complete_prefix_minimum_is_sharp"])
            self.assertFalse(lower["exact_frozen_minimum_claimed"])
            self.assertGreater(n * n - 11, 2 * n + 3)
        self.assertEqual([42 + 4 * n - 22 + int(n >= 8) for n in (7, 8, 9)], [48, 53, 57])
        result = cs.build_analysis(max_n=8, formula_max_n=10)
        self.assertEqual(result["summary"]["detailed_order_count"], 2)
        self.assertEqual(result["summary"]["formula_order_count"], 4)
        for detail, formula in zip(result["detailed_orders"], result["formula_orders"]):
            self.assertEqual(detail["lower_bound"], formula["lower_bound"])
            self.assertTrue(detail["transport"]["complete_frozen_set_checked"])
            self.assertFalse(formula["transport"]["complete_frozen_set_checked"])
        metadata = result["metadata"]
        self.assertTrue(metadata["truncated_network_minimum_proved_sharp"])
        for key in ("whole_fourth_layer_constructed", "exact_frozen_fourth_layer_minimum_proved",
                    "general_B_4_plus_proved_sharp_or_nonsharp", "C002_proved", "C002_disproved",
                    "natural_area_partner_found", "complete_target_string_decomposition",
                    "original_problem_solved"):
            self.assertFalse(metadata[key])

    def test_10_official_witness_hash_size_readonly_and_tamper_rejections(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), HASH)
        original = json.loads(raw)
        self.assertEqual(original["metadata"]["round"], 82)
        self.assertEqual(original["generation"]["detailed_orders"], [7, 12])
        self.assertEqual(original["generation"]["formula_orders"], [7, 60])
        self.assertFalse(original["generation"]["reads_saved_target"])
        self.assertFalse(original["generation"]["calls_solver"])
        self.assertEqual(original["summary"]["order_seven_minimum_total_cost"], 6)
        self.assertEqual(original["summary"]["order_at_least_eight_minimum_total_cost_formula"], "4n-21")
        self.assertEqual(original["summary"]["new_actual_stable_chains"], 0)
        summary = cs.verify_witness(WITNESS)
        self.assertEqual(summary["maximum_formula_order"], 60)
        mutations = [
            ("metadata", "round", 81),
            ("metadata", "whole_fourth_layer_constructed", True),
            ("metadata", "truncated_network_minimum_proved_sharp", False),
            ("summary", "order_at_least_eight_frozen_lower_bound_formula", "4n+20"),
            ("summary", "order_seven_minimum_total_cost", 7),
            ("summary", "new_actual_stable_chains", 3),
            ("generation", "calls_solver", True),
            ("definitions", "first_return", "none"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for i, (section, key, value) in enumerate(mutations):
                changed = copy.deepcopy(original)
                changed[section][key] = value
                target = Path(tmp) / f"tamper-{i}.json"
                target.write_text(json.dumps(changed), encoding="utf-8")
                with mock.patch.object(cs, "build_analysis", return_value=original):
                    with self.assertRaises(cs.VerificationError):
                        cs.verify_witness(target)

    def test_11_invalid_inputs_no_assert_target_isolation_and_cli_behavior(self):
        for n in (6, 0, -1, True, 7.0):
            with self.assertRaises(cs.VerificationError):
                cs.validate_order(n)
            with self.assertRaises(cs.VerificationError):
                cs.parameters(n)
            with self.assertRaises(cs.VerificationError):
                cs.continuation_paths(n)
            with self.assertRaises(cs.VerificationError):
                cs.first_return_candidates(n)
        for args in ((6, 12), (17, 17), (12, 101), (7.0, 8)):
            with self.assertRaises(cs.VerificationError):
                cs.build_analysis(*args)
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        source = MODULE.read_text(encoding="utf-8")
        for forbidden in ("cat(B", "read_target", "subprocess", "scipy", "z3"):
            self.assertNotIn(forbidden, source)

        env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
        with tempfile.TemporaryDirectory() as tmp:
            left, right = Path(tmp) / "left.json", Path(tmp) / "right.json"
            command = [sys.executable, str(MODULE), "--max-n", "7", "--formula-max-n", "8"]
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
                                       text=True, timeout=240)
            self.assertEqual(completed.returncode, 0, completed.stderr)
            self.assertEqual(output.read_bytes(), WITNESS.read_bytes())
            report = json.loads(completed.stdout)
            self.assertEqual(report["sha256"], HASH)
            self.assertEqual(report["bytes"], BYTES)
            verified = subprocess.run([sys.executable, str(MODULE), "--verify", str(WITNESS)],
                                      env=env, capture_output=True, text=True, timeout=240)
            self.assertEqual(verified.returncode, 0, verified.stderr)
            self.assertEqual(json.loads(verified.stdout)["maximum_detailed_order"], 12)


if __name__ == "__main__":
    unittest.main(verbosity=2)
