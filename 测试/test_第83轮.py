#!/usr/bin/env python3
"""Independent focused tests for Round 83; no target coefficients or solvers."""

from __future__ import annotations

import ast
import copy
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import fourth_layer_complete_prefix as cp
from typeb.rowmotion import fourth_layer_continuation_sharpness as cs
from typeb.rowmotion import fourth_layer_entry_barrier as barrier
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/fourth-layer-complete-prefix.json"
MODULE = ROOT / "src/typeb/rowmotion/fourth_layer_complete_prefix.py"
HASH = "b1a30607ded92cbc3ea368ceac6a3fea05b7e6204190d3b9e6dae694f82cb9f2"
BYTES = 3802747
C, A, Z = LABELS = ((3, 1), (2, 2), (2, 1, 1))
EIGHT = cp.ORDER_EIGHT_SUFFIX_ACTIONS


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


def rep(a, k):
    return [a] * k


def independent_A(n):
    result = (rep(2, 2*n-14) + rep(3, 2*n-9) + [4, 2] +
              rep(4, 2*n-10) + [5, 3] + rep(5, 2*n-11) +
              [6, 4] + rep(6, 2*n-12) + rep(7, 2*n-14) +
              [8, 5] + rep(8, 2*n-16))
    for j in range(9, n + 1):
        result += rep(j, 2*n+1-2*j)
    return result


def independent_Z(n):
    result = ([3, 3] + rep(2, 2*n-11) + rep(3, 2*n-13) +
              rep(4, 2*n-11) + [5, 3, 3] + rep(5, 2*n-12) +
              [6, 4, 4] + rep(6, 2*n-13) + [7, 5] +
              rep(7, 2*n-14) + [6] + rep(8, 2*n-15))
    for j in range(9, n + 1):
        result += rep(j, 2*n+1-2*j)
    return result


def independent_C(n):
    result = [4, 3, 4, 5, 3, 4, 5, 3, 4, 5]
    for j in range(6, n - 1):
        result += [2, j, j] + list(range(3, j + 1))
    j = n - 1
    result += [2, j, 3, j] + list(range(4, j))
    final = [2, 3, n, 4, 5, 6] + [2, 7, 3, 4, 5, 6] + [2, 3, 4, 5]
    if n == 9:
        result += final
    elif n == 10:
        result += [9] + list(range(2, 8)) + final
    else:
        result += [n-1] + list(range(2, n-1))
        for m in range(n-3, 8, -1):
            result += list(range(2, m+1))
        result += list(range(2, 8)) + final
    return result


def independent_actions(n, label):
    if n == 8:
        return list(EIGHT[label])
    return {C: independent_C, A: independent_A, Z: independent_Z}[label](n)


def independent_suffixes(n):
    starts = {C: (2*n-5, 6, 2), A: (2*n-5, 7, 1), Z: (2*n-5, 5, 2, 1)}
    result = {}
    for label in LABELS:
        path = [starts[label]]
        for action in independent_actions(n, label):
            path.append(act(n, path[-1], action))
        result[label] = path
    return result


def independent_H(n, r):
    row = list(dtt.extremal_partition(n, 4)) if r == 4 else list(dtt.extremal_partition(n, r))
    row[0] += r - 4
    H = tuple(row)
    row[r+1] -= 1
    Hp = tuple(x for x in row if x)
    return H, Hp


def frozen_family(n):
    return barrier._frozen_family(n)


def signature(p):
    return p[::2], p[-1]


class Round83Tests(unittest.TestCase):
    def test_01_parameters_terminal_census_and_piecewise_formula(self):
        for n in range(7, 101):
            par = cp.parameters(n)
            M = 2*(2*n-11) + int(n >= 8)
            correction = max(0, 9-n)
            self.assertEqual((par["N"], par["X"], par["L"]),
                             (n*n, 2*n-5, 2*n-11))
            self.assertEqual(par["truncated_minimum"], M)
            self.assertEqual(par["terminal_correction"], correction)
            self.assertEqual(par["complete_prefix_lower_bound"], M+correction)
            self.assertEqual(par["complete_prefix_minimum_is_sharp"], n >= 8)
            census = cp.terminal_occupancy_certificate(n)
            self.assertEqual(census["post_extremal_old_defect_four_count"], n-4)
            self.assertEqual(census["unfrozen_old_defect_four_terminal_count"], n-6)
            self.assertEqual(census["required_non_old_defect_four_terminals"], correction)
            self.assertEqual(census["terminal_size"], n*n-11)
        with self.assertRaises(cp.VerificationError):
            cp.complete_prefixes(7)

    def test_02_independent_actions_edges_terminals_and_defects(self):
        for n in range(8, 61):
            official = cp.suffix_paths(n)
            for label, path in independent_suffixes(n).items():
                self.assertEqual(independent_actions(n, label), list(cp.suffix_actions(n, label)))
                self.assertEqual(tuple(path), official[label])
                self.assertEqual(len(path), n*n-2*n-13)
                self.assertEqual([sum(p) for p in path], list(range(2*n+3, n*n-10)))
                self.assertTrue(all(fitted(n, p) for p in path))
                defects = [defect(n, p) for p in path]
                if n >= 9:
                    self.assertEqual(set(defects), {4})
                elif label == A:
                    self.assertEqual([d for d in defects if d != 4], [3])
                    self.assertEqual(defects[-1], 3)
                else:
                    self.assertEqual(set(defects), {4})
                self.assertEqual(path[-1], cp.expected_terminal(n, label))

    def test_03_named_block_replay_and_action_length(self):
        for n in range(8, 61):
            for label in LABELS:
                blocks = cp.suffix_action_blocks(n, label)
                self.assertEqual([a for _, word in blocks for a in word],
                                 independent_actions(n, label))
                cert = cp.block_certificate(n, label)
                self.assertEqual(cert["action_count"], n*n-2*n-14)
                self.assertEqual(cert["terminal"], list(cp.expected_terminal(n, label)))
                self.assertEqual(cert["block_count"], len(blocks))
                for row, (_, word) in zip(cert["blocks"], blocks):
                    self.assertEqual(row["actions"], list(word))
                    self.assertEqual(row["end_size"]-row["start_size"], len(word))

    def test_04_pairwise_full_odd_rows_last_row_and_eight_direct(self):
        for n in range(8, 61):
            paths = independent_suffixes(n)
            by = {label: {sum(p): p for p in path} for label, path in paths.items()}
            for left, right in itertools.combinations(LABELS, 2):
                common = range(2*n+3, n*n-10)
                for size in common:
                    p, q = by[left][size], by[right][size]
                    self.assertNotEqual(p, q, (n, left, right, size))
                    if n >= 9:
                        self.assertNotEqual(signature(p), signature(q),
                                            (n, left, right, size))
            cert = cp.pairwise_disjointness_certificate(n)
            self.assertTrue(cert["pairwise_suffixes_disjoint"])
            self.assertFalse(cert["short_first_four_rows_signature_used"])
            self.assertEqual(cert["direct_full_vertex_comparison"] if "direct_full_vertex_comparison" in cert else n == 8,
                             n == 8)
        # The failed short signature is not confused with an actual collision.
        nine = independent_suffixes(9)
        self.assertEqual(nine[C][-1][:4], nine[A][-1][:4])
        self.assertNotEqual(nine[C][-1], nine[A][-1])
        self.assertNotEqual(signature(nine[C][-1]), signature(nine[A][-1]))

    def test_05_higher_boundary_sizes_uniqueness_and_four_transfers(self):
        for n in range(9, 61):
            by = {label: {sum(p): p for p in path}
                  for label, path in independent_suffixes(n).items()}
            for r in range(5, n-2):
                H, Hp = independent_H(n, r)
                self.assertEqual(sum(H), n*n-r*(r+1)//2+r-4)
                self.assertEqual(sum(Hp), sum(H)-1)
                self.assertEqual((defect(n, H), defect(n, Hp)), (4, 4))
                self.assertEqual((len(H), len(Hp)), (n, n))
                if n <= 16:
                    canonical_hits = [p for p in tri.canonical_boundary(n, r)
                                      if defect(n, p) == 4]
                    one_part_hits = [p for p in op.one_part_chain(n, r)
                                     if defect(n, p) == 4]
                    self.assertEqual(canonical_hits, [H])
                    self.assertEqual(one_part_hits, [Hp])
                for label in LABELS:
                    for name, q in (("H", H), ("Hp", Hp)):
                        p = by[label][sum(q)]
                        if label != C or r >= 7:
                            self.assertLess(len(p), n, (n, r, name, label, p))
                        elif name == "H":
                            expected = tuple(q[i]+(1 if i == 1 else -1 if i == 7 else 0)
                                             for i in range(n))
                            self.assertEqual(p, expected)
                        elif r == 5:
                            expected = tuple(q[i]+(1 if i == 6 else -1 if i == 7 else 0)
                                             for i in range(n))
                            self.assertEqual(p, expected)
                        else:
                            expected = tuple(q[i]+(1 if i == 1 else -1 if i == 6 else 0)
                                             for i in range(n))
                            self.assertEqual(p, expected)
            cert = cp.higher_boundary_certificate(n)
            self.assertEqual(cert["comparison_count"], 6*(n-7))
            self.assertEqual(cert["explicit_one_cell_transfer_comparisons"], 4)
            self.assertEqual(cert["row_count_exclusions"], 6*(n-7)-4)

    def test_06_complete_prefix_costs_disjointness_and_direct_obstruction(self):
        for n in range(8, 61):
            independent = independent_suffixes(n)
            paths = cp.complete_prefixes(n)
            for label in LABELS:
                early = cs.continuation_paths(n)[label]
                joined = tuple(early) + tuple(independent[label][1:])
                self.assertEqual(joined, paths[label])
                cost = sum(defect(n, p) != 4 for p in joined)
                L = 2*n-11
                expected = 0 if label == Z else 6 if n == 8 else L+int(label == C)
                self.assertEqual(cost, expected)
            for left, right in itertools.combinations(LABELS, 2):
                self.assertFalse(set(paths[left]) & set(paths[right]))
            total = sum(sum(defect(n, p) != 4 for p in path) for path in paths.values())
            self.assertEqual(total, 12 if n == 8 else 4*n-21)
            terminal = cp.expected_terminal(n, Z)
            hit = act(n, terminal, 1)
            self.assertIn(hit, third.third_layer_chain(n, (3,)))
            obstruction = cp.direct_charged_suffix_obstruction(n)
            self.assertFalse(obstruction["direct_all_charged_suffix_from_this_terminal_possible"])
            self.assertFalse(obstruction["other_zero_cost_beginnings_or_rearrangements_excluded"])

    def test_07_complete_frozen_family_regression(self):
        for n in range(8, 13):
            frozen = frozen_family(n)
            paths = cp.complete_prefixes(n)
            for label, path in paths.items():
                self.assertFalse(set(path) & frozen, (n, label))
            cert = cp.transport_certificate(n, detailed=True)
            self.assertTrue(cert["frozen_avoidance"]["complete_frozen_set_checked"])
            self.assertTrue(cert["frozen_avoidance"]["all_complete_prefixes_avoid_frozen_family"])
            self.assertEqual(cert["complete_stable_chains_constructed"], 0)

    def test_08_lower_bound_sharpness_scope_and_metadata(self):
        for n in range(7, 101):
            row = cp.lower_bound_certificate(n)
            expected = 8 if n == 7 else 12 if n == 8 else 4*n-21
            frozen = 50 if n == 7 else 54 if n == 8 else 4*n+21
            self.assertEqual(row["complete_prefix_lower_bound"], expected)
            self.assertEqual(row["frozen_fourth_layer_lower_bound"], frozen)
            self.assertEqual(row["B_4_plus"], max(42, 51-n))
            self.assertEqual(row["gap_over_B_4_plus"], frozen-max(42, 51-n))
            self.assertEqual(row["complete_prefix_minimum_is_sharp"], n >= 8)
            self.assertFalse(row["order_seven_sharpness_claimed"])
            self.assertFalse(row["exact_frozen_minimum_claimed"])
            self.assertEqual(row["improvement_over_round_82_frozen_lower_bound"],
                             2 if n == 7 else 1 if n == 8 else 0)
        result = cp.build_analysis(max_n=8, formula_max_n=10)
        self.assertEqual(result["summary"]["new_complete_prefixes"], 3)
        self.assertEqual(result["summary"]["new_actual_stable_chains"], 0)
        self.assertFalse(result["metadata"]["order_seven_minimum_proved_sharp"])
        self.assertTrue(result["metadata"]["order_eight_and_above_minimum_proved_sharp"])
        for key in ("whole_fourth_layer_constructed", "exact_frozen_fourth_layer_minimum_proved",
                    "general_B_4_plus_proved_sharp_or_nonsharp", "C002_proved", "C002_disproved",
                    "natural_area_partner_found", "complete_target_string_decomposition",
                    "original_problem_solved"):
            self.assertFalse(result["metadata"][key])

    def test_09_official_witness_hash_size_readonly_and_tamper_rejections(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), HASH)
        original = json.loads(raw)
        self.assertEqual(original["metadata"]["round"], 83)
        self.assertEqual(original["generation"]["detailed_orders"], [7, 12])
        self.assertEqual(original["generation"]["formula_orders"], [7, 60])
        self.assertFalse(original["generation"]["reads_saved_target"])
        self.assertFalse(original["generation"]["calls_solver"])
        self.assertEqual(original["summary"]["order_seven_complete_prefix_lower_bound"], 8)
        self.assertEqual(original["summary"]["order_eight_complete_prefix_minimum"], 12)
        self.assertEqual(original["summary"]["new_actual_stable_chains"], 0)
        summary = cp.verify_witness(WITNESS)
        self.assertEqual(summary["maximum_formula_order"], 60)
        mutations = [
            ("metadata", "round", 82),
            ("metadata", "whole_fourth_layer_constructed", True),
            ("metadata", "order_seven_minimum_proved_sharp", True),
            ("summary", "order_at_least_nine_complete_prefix_minimum_formula", "4n-22"),
            ("summary", "order_seven_complete_prefix_lower_bound", 6),
            ("summary", "new_actual_stable_chains", 3),
            ("generation", "calls_solver", True),
            ("definitions", "H_prime_r", "same size as H_r"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for i, (section, key, value) in enumerate(mutations):
                changed = copy.deepcopy(original)
                changed[section][key] = value
                target = Path(tmp) / f"tamper-{i}.json"
                target.write_text(json.dumps(changed), encoding="utf-8")
                with mock.patch.object(cp, "build_analysis", return_value=original):
                    with self.assertRaises(cp.VerificationError):
                        cp.verify_witness(target)

    def test_10_detailed_formula_consistency_and_complete_prefix_not_stable_chain(self):
        result = cp.build_analysis(max_n=9, formula_max_n=12)
        self.assertEqual(result["summary"]["detailed_order_count"], 3)
        self.assertEqual(result["summary"]["formula_order_count"], 6)
        for detail, formula in zip(result["detailed_orders"], result["formula_orders"]):
            self.assertEqual(detail["lower_bound"], formula["lower_bound"])
            if detail["n"] == 7:
                self.assertIsNone(detail["transport"])
                self.assertIsNone(formula["transport"])
                continue
            self.assertTrue(detail["transport"]["complete_prefix_minimum_attained"])
            self.assertEqual(detail["transport"]["complete_prefixes_constructed"], 3)
            self.assertEqual(detail["transport"]["complete_stable_chains_constructed"], 0)
            self.assertTrue(detail["transport"]["frozen_avoidance"]["complete_frozen_set_checked"])
            expected_direct = detail["n"] == 8
            self.assertEqual(formula["transport"]["frozen_avoidance"]["complete_frozen_set_checked"],
                             expected_direct)
            for label in LABELS:
                key = str(list(label))
                self.assertEqual(detail["transport"]["paths"][key]["terminal"],
                                 formula["transport"]["paths"][key]["terminal"])

    def test_11_invalid_inputs_no_assert_target_isolation_and_cli_behavior(self):
        for n in (6, 0, -1, True, 7.0):
            with self.assertRaises(cp.VerificationError):
                cp.validate_order(n)
            with self.assertRaises(cp.VerificationError):
                cp.parameters(n)
            with self.assertRaises(cp.VerificationError):
                cp.lower_bound_certificate(n)
        for n in (7, 7.0, True):
            with self.assertRaises(cp.VerificationError):
                cp.complete_prefixes(n)
        for args in ((6, 12), (17, 17), (12, 101), (7.0, 8)):
            with self.assertRaises(cp.VerificationError):
                cp.build_analysis(*args)
        for n, r in ((8, 4), (9, 4), (9, 7), (9, 5.0)):
            with self.assertRaises(cp.VerificationError):
                cp.higher_boundary_vertices(n, r)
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
                                       text=True, timeout=300)
            self.assertEqual(completed.returncode, 0, completed.stderr)
            self.assertEqual(output.read_bytes(), WITNESS.read_bytes())
            report = json.loads(completed.stdout)
            self.assertEqual(report["sha256"], HASH)
            self.assertEqual(report["bytes"], BYTES)
            self.assertEqual(report["summary"]["maximum_detailed_order"], 12)
            self.assertEqual(report["summary"]["maximum_formula_order"], 60)


if __name__ == "__main__":
    unittest.main(verbosity=2)
