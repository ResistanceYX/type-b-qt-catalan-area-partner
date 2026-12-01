#!/usr/bin/env python3
"""Independent focused tests for Round 77; no target coefficients or solvers."""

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

from typeb.core import research
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as td
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/one-part-stable-transport.json"
MODULE = ROOT / "src/typeb/rowmotion/one_part_stable_transport.py"
HASH = "fb0ef0e648f7a2bf321fcd2d028374a457d77ec4a712c7b5106e4e61cfd7a5e2"


def fitted(n, p):
    return (type(p) is tuple and 1 <= len(p) <= n and
            all(type(x) is int and x > 0 for x in p) and
            all(p[i] > p[i + 1] for i in range(len(p) - 1)) and
            all(x <= 2 * n - 1 - 2 * i for i, x in enumerate(p)))


def act(n, p, a):
    assert fitted(n, p)
    q = list(p)
    if a == len(q) + 1:
        q.append(1)
    else:
        q[a - 1] += 1
    q = tuple(q)
    if not fitted(n, q):
        raise ValueError((n, p, a, q))
    return q


def defect(n, p):
    return min(sum(p[1::2]), 2 * n - 1 - p[0])


def independent_actions(n, r):
    X = 2 * n - r - 1
    ans = [3, 3] + [1] * (2 * n - 2 * r - 4)
    ans += [a for k in range(4, r + 2) for a in range(4, k + 1)]
    ans += [a for k in range(r + 2, n) for a in range(2, k + 1)]
    ans += list(range(2, n))
    ans += [a for j in range(n, r + 2, -1)
            for a in ([2, j] + list(range(3, j - 1)))]
    ans += list(range(2, r + 2))
    return ans


def independent_chain(n, r):
    p = (r + 3, r, r - 3)
    out = [p]
    for a in independent_actions(n, r):
        p = act(n, p, a)
        out.append(p)
    triangular = [a for k in range(1, r + 1) for a in [k] * (r - k + 1)]
    for a in triangular[:r * (r + 1) // 2 - r + 1]:
        p = act(n, p, a)
        out.append(p)
    return out


class Round77Tests(unittest.TestCase):
    def test_01_closed_prefix_actions_and_block_boundaries(self):
        for n in range(7, 17):
            for r in range(4, n - 2):
                p = (r + 3, r, r - 3)
                actions = independent_actions(n, r)
                self.assertEqual(len(actions), n * n - r * (r + 1) // 2 - 1 - 3 * r)
                for a in actions:
                    p = act(n, p, a)
                E = list(dtt.extremal_partition(n, r))
                E[r + 1] -= 1
                self.assertEqual(p, tuple(E))
                self.assertEqual(op.prefix_actions(n, r), tuple(actions))
                blocks = op.block_certificate(n, r)["states"]
                self.assertEqual(blocks["after_H"],
                                 [2 * n - r - 1] + list(range(r, 0, -1)))
                self.assertEqual(blocks["after_repeated_C"],
                                 [2 * n - r - 1] + list(range(n - 1, 1, -1)))

    def test_02_prefix_defect_lengths_and_modification_count(self):
        for n in range(7, 15):
            for r in range(4, n - 2):
                chain = independent_chain(n, r)
                cut = n * n - r * (r + 1) // 2 - 1
                prefix = [p for p in chain if sum(p) <= cut]
                self.assertTrue(all(defect(n, p) == r for p in prefix))
                self.assertEqual(len(chain), n * n + 1 - 4 * r)
                self.assertEqual(sum(chain[-1]), n * n - r)
                self.assertEqual(sum(defect(n, p) != r for p in chain),
                                 r * (r + 1) // 2 - r + 1)
                self.assertEqual(chain, op.one_part_chain(n, r))

    def test_03_old_hook_early_and_row_count_separation(self):
        for n in range(7, 15):
            for r in range(4, n - 2):
                old = {sum(p): p for p in tri.canonical_interior(n, r)}
                prefix = op.one_part_prefix(n, r)
                for p in prefix:
                    q = old.get(sum(p))
                    if q is None:
                        continue
                    self.assertNotEqual(p, q)
                    if sum(p) > 2 * n + r - 2:
                        self.assertGreater(len(p), len(q))

    def test_04_higher_old_boundary_identity(self):
        for n in range(7, 18):
            for r in range(4, n - 2):
                by = {sum(p): p for p in independent_chain(n, r)
                      if sum(p) <= n * n - r * (r + 1) // 2 - 1}
                for d in range(r + 1, n):
                    v = list(dtt.extremal_partition(n, d))
                    v[0] += d - r
                    v = tuple(v)
                    p = by[sum(v)]
                    pp = p + (0,) * (n - len(p))
                    vv = v + (0,) * (n - len(v))
                    diff = [pp[i] - vv[i] for i in range(n)]
                    expected = [0] * n
                    expected[1] = 1
                    expected[d] = -1
                    self.assertEqual(diff, expected)

    def test_05_terminal_signature_and_formal_terms(self):
        for n in range(7, 15):
            for r in range(4, n - 2):
                chain = independent_chain(n, r)
                L = r * (r + 1) // 2 - r + 1
                for p in chain[-L - 1:]:
                    delta = [2 * n + 1 - 2 * i for i in range(1, n + 1)]
                    c = [delta[i] - (p[i] if i < len(p) else 0) for i in range(n)]
                    self.assertEqual(c[r], 0)
                    self.assertEqual(c[r + 1], 1)
                    self.assertTrue(all(x == 0 for x in c[r + 2:]))
                terms = [[n * n - sum(p), sum(p) - 2 * r] for p in chain]
                expected = [[n * n - 3 * r - k, r + k] for k in range(len(chain))]
                self.assertEqual(terms, expected)
                formal = sp.stable_string_parameters(n, (r,))
                self.assertEqual((len(chain), formal["L"]), (n * n + 1 - 4 * r,) * 2)

    def test_06_joint_disjointness_with_complete_frozen_family(self):
        for n in range(7, 13):
            chains = {r: independent_chain(n, r) for r in range(4, n - 2)}
            frozen = [set(c) for c in tri.augmented_chains(n)]
            frozen += [set(td.third_layer_chain(n, label)) for label in td.LABELS]
            for r, chain in chains.items():
                self.assertTrue(all(not (set(chain) & other) for other in frozen))
                for s in range(4, r):
                    if s in chains:
                        self.assertFalse(set(chain) & set(chains[s]))

    def test_07_actual_path_covers_area_and_saturation(self):
        for n in range(7, 13):
            for r in range(4, n - 2):
                chain = independent_chain(n, r)
                words = [gsp.path_from_partition(n, p) for p in chain]
                self.assertEqual(len(words), n * n + 1 - 4 * r)
                for k in range(len(chain) - 1):
                    self.assertIn(words[k], research.local_covers(words[k + 1]))
                    before = research.path_cells(words[k])
                    after = research.path_cells(words[k + 1])
                    self.assertTrue(after < before)
                    self.assertEqual(len(before - after), 1)
                for word, p in zip(words, chain):
                    self.assertEqual(research.area(word), n * n - sum(p))

    def test_08_order_six_complete_zero_extra_prefix_obstruction(self):
        n, r = 6, 4
        N = n * n
        cut, end = N - 10 - 1, N - r
        frozen = set().union(*(set(c) for c in tri.augmented_chains(n)))
        for label in td.LABELS:
            frozen.update(td.third_layer_chain(n, label))
        vertices = gsp.fitted_strict_partitions(n)
        entries = [p for p in vertices if p and sum(p) == 12 and defect(n, p) == 4]
        self.assertEqual(len(entries), 5)
        by = {}
        for p in vertices:
            if (p and sum(p) <= end and p not in frozen and
                    (sum(p) > cut or defect(n, p) == 4)):
                by.setdefault(sum(p), []).append(p)
        good = set(by[end])
        for size in range(end - 1, 11, -1):
            for p in by.get(size, []):
                for a in range(1, len(p) + 2):
                    try:
                        q = act(n, p, a)
                    except ValueError:
                        continue
                    if q in good:
                        good.add(p)
                        break
        self.assertTrue(all(p not in good for p in entries))
        self.assertFalse(op.order_six_zero_extra_prefix_obstruction()
                         ["extra_modification_or_unfrozen_nonexistence_claimed"])

    def test_09_official_witness_hash_scope_and_content(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), 136493)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), HASH)
        data = json.loads(raw)
        self.assertEqual(data["generation"]["detailed_orders"], [7, 12])
        self.assertEqual(data["generation"]["formula_orders"], [7, 40])
        self.assertEqual(data["summary"]["formula_replay_vertex_count"], 504560)
        self.assertEqual(data["summary"]["detailed_vertex_count"], 1834)
        self.assertTrue(data["summary"]["one_part_family_pairwise_disjoint"])
        self.assertFalse(data["metadata"]["whole_fourth_layer_constructed"])
        self.assertFalse(data["metadata"]["general_B_r_plus_proved_sharp"])
        self.assertFalse(data["metadata"]["original_problem_solved"])

    def test_10_readonly_reconstruction_and_tamper_rejection(self):
        summary = op.verify_witness(WITNESS)
        self.assertEqual(summary["maximum_formula_order"], 40)
        original = json.loads(WITNESS.read_text(encoding="utf-8"))
        mutations = [
            ("metadata", "round", 78),
            ("metadata", "whole_fourth_layer_constructed", True),
            ("summary", "formula_replay_vertex_count", 504561),
            ("order_six_obstruction", "zero_extra_prefix_chain_exists", True),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for i, (section, key, value) in enumerate(mutations):
                changed = copy.deepcopy(original)
                changed[section][key] = value
                path = Path(tmp) / f"tamper-{i}.json"
                path.write_text(json.dumps(changed), encoding="utf-8")
                with mock.patch.object(op, "build_analysis", return_value=original):
                    with self.assertRaises(op.VerificationError):
                        op.verify_witness(path)
            changed = copy.deepcopy(original)
            changed["detailed_orders"][0]["chains"]["4"]["vertices"][0] = [99]
            path = Path(tmp) / "tamper-vertex.json"
            path.write_text(json.dumps(changed), encoding="utf-8")
            with mock.patch.object(op, "build_analysis", return_value=original):
                with self.assertRaises(op.VerificationError):
                    op.verify_witness(path)
            changed = copy.deepcopy(original)
            changed["formula_orders"].pop()
            path = Path(tmp) / "tamper-range.json"
            path.write_text(json.dumps(changed), encoding="utf-8")
            with mock.patch.object(op, "build_analysis", return_value=original):
                with self.assertRaises(op.VerificationError):
                    op.verify_witness(path)

    def test_11_invalid_inputs_no_assert_and_target_solver_isolation(self):
        for n, r in [(6, 4), (7, 3), (7, 5), (8, 6), (0, 4)]:
            with self.assertRaises(op.VerificationError):
                op.validate_scope(n, r)
        with self.assertRaises(Exception):
            op.one_part_chain(7, 3)
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        source = MODULE.read_text(encoding="utf-8")
        self.assertNotIn("cat(B", source)
        self.assertNotIn("read_target", source)
        self.assertNotIn("subprocess", source)
        self.assertNotIn("scipy", source)
        self.assertNotIn("z3", source)

    def test_12_cli_determinism_overwrite_and_optimized_refusal(self):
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


if __name__ == "__main__":
    unittest.main(verbosity=2)
