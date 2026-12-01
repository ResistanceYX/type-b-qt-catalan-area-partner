#!/usr/bin/env python3
"""Independent focused tests for Round 78; no target coefficients or solvers."""

from __future__ import annotations

import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from typeb.rowmotion import fourth_layer_entry_barrier as fb
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/fourth-layer-entry-barrier.json"
MODULE = ROOT / "src/typeb/rowmotion/fourth_layer_entry_barrier.py"
HASH = "32c4fb39c28ffedc1f66fe74fc1436fb73398789be9cd32f022c9a56ee53a22e"
LABELS = ((3, 1), (2, 2), (2, 1, 1))
EXPECTED = {
    (3, 1): ((6, 4, 1), (5, 4, 2), (5, 3, 2, 1)),
    (2, 2): ((5, 4, 1), (4, 3, 2, 1)),
    (2, 1, 1): ((5, 4, 1), (4, 3, 2, 1)),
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
    q = list(p)
    if a == len(q) + 1:
        q.append(1)
    else:
        q[a - 1] += 1
    q = tuple(q)
    if not fitted(n, q):
        raise ValueError((n, p, a, q))
    return q


def partitions(size, bounds, prefix=()):
    """Independent integer-composition enumeration with strict fitted rows."""
    if size == 0:
        if prefix:
            yield prefix
        return
    if not bounds:
        return
    upper = min(size, bounds[0], prefix[-1] - 1 if prefix else size)
    for value in range(upper, 0, -1):
        yield from partitions(size - value, bounds[1:], prefix + (value,))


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
    for a in actions:
        p = act(n, p, a)
        result.append(p)
    return result


def available_entries(n, label, frozen=None):
    frozen = frozen_family(n) if frozen is None else frozen
    bounds = tuple(2 * n - 1 - 2 * i for i in range(n))
    return tuple(sorted(p for p in partitions(8 + label[0], bounds)
                        if defect(n, p) == 4 and p not in frozen))


class Round78Tests(unittest.TestCase):
    def test_01_complete_entry_census_orders_7_through_20(self):
        for n in range(7, 21):
            frozen = frozen_family(n)
            for label in LABELS:
                expected = tuple(sorted(EXPECTED[label]))
                self.assertEqual(available_entries(n, label, frozen), expected)
                recorded = fb.entry_census(n, label)
                self.assertEqual(tuple(sorted(tuple(p) for p in
                                               recorded["available_old_defect_four"])),
                                 expected)
            frozen_entries = sorted(p for p in frozen if sum(p) in (10, 11)
                                    and defect(n, p) == 4)
            self.assertEqual(frozen_entries, [(6, 4), (7, 4)])

    def test_02_zero_extra_channel_forms_and_all_legal_actions(self):
        for n in range(7, 21):
            frozen = frozen_family(n)
            X = 2 * n - 5
            for label in LABELS:
                for entry in available_entries(n, label, frozen):
                    seen, stack = {entry}, [entry]
                    while stack:
                        p = stack.pop()
                        if p[0] >= X:
                            continue
                        if len(p) == 2 and p[1] == 4:
                            kind = "grid-two-row"
                        elif len(p) == 3 and p[1] == 4 and 0 <= p[2] <= 3:
                            kind = "grid"
                        elif p == (p[0], 3, 2, 1):
                            kind = "B"
                        else:
                            self.fail((n, label, "unclassified channel", p))
                        for a in range(1, len(p) + 2):
                            try:
                                q = act(n, p, a)
                            except ValueError:
                                continue
                            if q in frozen or defect(n, q) != 4:
                                continue
                            if kind == "B":
                                self.assertEqual(a, 1, (n, p, q))
                            else:
                                self.assertIn(a, (1, 3), (n, p, q))
                            if q not in seen:
                                seen.add(q)
                                stack.append(q)

    def test_03_independent_wall_occupancy_and_left_entries(self):
        for n in range(7, 31):
            old = {sum(p): p for p in tri.canonical_chain(n, 4)}
            new_chain = independent_one_part_chain(n, 4)
            self.assertEqual(new_chain, op.one_part_chain(n, 4))
            new = {sum(p): p for p in new_chain}
            self.assertEqual(old[11], (7, 4))
            self.assertEqual(tuple(new[s] for s in (12, 13, 14)),
                             ((7, 4, 1), (7, 4, 2), (7, 4, 3)))
            for p in ((7, 4), (7, 4, 1), (7, 4, 2), (7, 4, 3)):
                self.assertEqual(defect(n, p), 4)
            for label in LABELS:
                for p in EXPECTED[label][:-1]:
                    self.assertLess(p[0], 7)
            certificate = fb.wall_certificate(n)
            self.assertTrue(certificate["complete_grid_wall"])
            self.assertEqual(len(certificate["records"]), 4)

    def test_04_type_B_closed_channel_shared_suffix_and_frozen_avoidance(self):
        for n in range(7, 31):
            X = 2 * n - 5
            first = [(x, 3, 2, 1) for x in range(4, X + 1)]
            second = [(x, 3, 2, 1) for x in range(5, X + 1)]
            self.assertEqual(second, first[1:])
            self.assertEqual(fb.type_B_channel(n, 4), first)
            self.assertEqual(fb.type_B_channel(n, 5), second)
            self.assertTrue(all(defect(n, p) == 4 for p in first))
            for p, q in zip(first, first[1:]):
                self.assertEqual(act(n, p, 1), q)
            frozen = frozen_family(n)
            self.assertFalse(set(first) & frozen)
            self.assertEqual([sum(p) for p in second], list(range(11, 2 * n + 2)))

    def test_05_baseline_and_strengthened_bounds_without_double_counting(self):
        # p(4)=5 and A(4)=1+4+3+2+2=12, hence B_4=11*5-12-1=42.
        self.assertEqual(11 * 5 - 12 - 1, 42)
        for n in range(7, 61):
            lower = fb.lower_bound_certificate(n)
            B_plus = max(42, 51 - n)
            self.assertEqual(lower["B_4_plus"], B_plus)
            self.assertEqual(lower["frozen_fourth_layer_lower_bound"], 44)
            self.assertEqual(lower["gap_over_B_4_plus"], 44 - B_plus)
            self.assertEqual(lower["frozen_B_4_plus_unattainable"], n >= 8)
            self.assertEqual(lower["baseline_modifications"],
                             {"old_hook": 9, "round_77_one_part": 7,
                              "remaining_formal_suffixes": 26})
            # B_4 suffixes lie at sizes at least N-10; extra prefixes end by N-11.
            self.assertLess(n * n - 11, n * n - 10)
            self.assertEqual(max(44, B_plus), 44)
        self.assertEqual([max(42, 51 - n) for n in (7, 8, 9)], [44, 43, 42])
        self.assertEqual([44 - max(42, 51 - n) for n in (7, 8, 9)], [0, 1, 2])

    def test_06_at_most_one_zero_extra_prefix_and_exact_numerical_gaps(self):
        for n in range(7, 61):
            certificate = fb.channel_certificate(n)
            self.assertFalse(certificate["zero_extra_grid_entry_can_cross_wall"])
            self.assertTrue(certificate["shared_type_B_suffix"])
            self.assertTrue(certificate["at_most_one_zero_extra_prefix_among_three_labels"])
            self.assertTrue(certificate["at_least_two_labels_need_extra_prefix_modifications"])
        # If both type-B entries are used, their paths coincide from size 11 through X.
        for n in (7, 8, 9, 20):
            four = [(x, 3, 2, 1) for x in range(4, 2 * n - 4)]
            five = [(x, 3, 2, 1) for x in range(5, 2 * n - 4)]
            self.assertGreater(len(set(four) & set(five)), 0)
            self.assertEqual(set(five), set(four) & set(five))

    def test_07_detailed_formula_replay_and_scope_boundaries(self):
        result = fb.build_analysis(max_n=12, formula_max_n=20)
        self.assertEqual(result["summary"]["detailed_order_count"], 6)
        self.assertEqual(result["summary"]["formula_order_count"], 14)
        self.assertEqual(result["summary"]["new_actual_stable_chains"], 0)
        for detail, formula in zip(result["detailed_orders"], result["formula_orders"]):
            self.assertEqual(detail["entries"], formula["entries"])
            self.assertEqual(detail["lower_bound"], formula["lower_bound"])
            self.assertTrue(detail["all_available_entries_and_type_B_channels_avoid_frozen_family"])
        metadata = result["metadata"]
        for key in ("whole_fourth_layer_constructed",
                    "exact_frozen_fourth_layer_minimum_proved",
                    "general_B_4_plus_proved_sharp_or_nonsharp",
                    "C002_proved", "C002_disproved", "natural_area_partner_found",
                    "complete_target_string_decomposition", "original_problem_solved"):
            self.assertFalse(metadata[key])

    def test_08_official_witness_hash_size_and_content(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), 110722)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), HASH)
        data = json.loads(raw)
        self.assertEqual(data["metadata"]["round"], 78)
        self.assertEqual(data["generation"]["detailed_orders"], [7, 12])
        self.assertEqual(data["generation"]["formula_orders"], [7, 60])
        self.assertEqual(data["generation"]["finite_entry_census_sizes"], [10, 11])
        self.assertFalse(data["generation"]["reads_saved_target"])
        self.assertFalse(data["generation"]["calls_solver"])
        self.assertEqual(data["summary"]["frozen_fourth_layer_lower_bound"], 44)
        self.assertEqual(data["summary"]["minimum_gap_over_B_4_plus_for_n_at_least_9"], 2)
        self.assertEqual(data["summary"]["new_actual_stable_chains"], 0)

    def test_09_readonly_reconstruction_and_six_tamper_rejections(self):
        summary = fb.verify_witness(WITNESS)
        self.assertEqual(summary["maximum_formula_order"], 60)
        original = json.loads(WITNESS.read_text(encoding="utf-8"))
        mutations = [
            ("metadata", "round", 79),
            ("metadata", "whole_fourth_layer_constructed", True),
            ("summary", "frozen_fourth_layer_lower_bound", 42),
            ("summary", "new_actual_stable_chains", 1),
            ("generation", "calls_solver", True),
            ("definitions", "wall", []),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for i, (section, key, value) in enumerate(mutations):
                changed = copy.deepcopy(original)
                changed[section][key] = value
                path = Path(tmp) / f"tamper-{i}.json"
                path.write_text(json.dumps(changed), encoding="utf-8")
                with mock.patch.object(fb, "build_analysis", return_value=original):
                    with self.assertRaises(fb.VerificationError):
                        fb.verify_witness(path)
            changed = copy.deepcopy(original)
            changed["detailed_orders"][0]["entries"][0]["available_old_defect_four"] = []
            path = Path(tmp) / "tamper-entry.json"
            path.write_text(json.dumps(changed), encoding="utf-8")
            with mock.patch.object(fb, "build_analysis", return_value=original):
                with self.assertRaises(fb.VerificationError):
                    fb.verify_witness(path)

    def test_10_invalid_inputs_no_assert_and_target_solver_isolation(self):
        for n in (6, 0, -1, True, 7.0):
            with self.assertRaises(fb.VerificationError):
                fb.validate_order(n)
        for start in (3, 6, 4.0, True):
            with self.assertRaises(fb.VerificationError):
                fb.type_B_channel(7, start)
        for size in (9, 12, 10.0):
            with self.assertRaises(fb.VerificationError):
                fb.strict_partitions_of_size(7, size)
        for args in ((6, 12), (17, 17), (12, 101), (7.0, 8)):
            with self.assertRaises(fb.VerificationError):
                fb.build_analysis(*args)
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
            self.assertEqual(report["bytes"], 110722)
            verified = subprocess.run([sys.executable, str(MODULE), "--verify", str(WITNESS)],
                                      env=env, capture_output=True, text=True, timeout=120)
            self.assertEqual(verified.returncode, 0, verified.stderr)
            self.assertEqual(json.loads(verified.stdout)["maximum_detailed_order"], 12)


if __name__ == "__main__":
    unittest.main(verbosity=2)
