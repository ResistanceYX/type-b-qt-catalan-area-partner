#!/usr/bin/env python3
"""Independent focused tests for Round 88; run with python3 -m unittest."""

from __future__ import annotations

from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.core import research
from typeb.rowmotion import fourth_layer_order_eight_completion as eight
from typeb.rowmotion import fourth_layer_order_nine_completion as nine
from typeb.rowmotion import fourth_layer_stable_completion as fourth
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri
from typeb.rowmotion import two_part_stable_transport as tp

WITNESS = ROOT / "见证" / "行运动" / "two-part-stable-transport.json"


def fitted(n, p):
    assert isinstance(p, tuple) and 1 <= len(p) <= n
    assert all(isinstance(x, int) and x > 0 for x in p)
    assert all(a > b for a, b in zip(p, p[1:]))
    assert all(x <= 2 * n - 1 - 2 * i for i, x in enumerate(p))


def defect(n, p):
    fitted(n, p)
    return min(sum(p[1::2]), 2 * n - 1 - p[0])


def increment(n, p, k):
    """Independent legal-row interpreter, deliberately not third.apply_action."""
    fitted(n, p)
    if not 1 <= k <= len(p) + 1:
        raise ValueError((n, p, k))
    q = list(p)
    if k == len(p) + 1:
        q.append(1)
    else:
        q[k - 1] += 1
    q = tuple(q)
    fitted(n, q)
    assert sum(q) == sum(p) + 1
    return q


def triangular(d):
    return d * (d + 1) // 2


def extremal(n, d):
    return tuple(2 * n - d - i if i <= d else 2 * n + 1 - 2 * i
                 for i in range(1, n + 1))


def old_vertices(n):
    result = set()
    for chain in tri.augmented_chains(n):
        result.update(chain)
    for label in third.LABELS:
        result.update(third.third_layer_chain(n, label))
    for r in range(4, n - 2):
        result.update(op.one_part_chain(n, r))
    completed = eight.stable_chains() if n == 8 else (
        nine.stable_chains() if n == 9 else fourth.stable_chains(n))
    for chain in completed.values():
        result.update(chain)
    return result


def independent_low_dp(n):
    """Independent layered graph construction and reverse cost recursion."""
    frozen = old_vertices(n)
    fitted_partitions = gsp.fitted_strict_partitions(n)
    current = {p for p in fitted_partitions if sum(p) == 14 and p not in frozen}
    layers = {14: current}
    edges = {}
    for size in range(14, n * n - 4):
        following = set()
        for p in current:
            children = []
            for k in range(1, len(p) + 2):
                try:
                    q = increment(n, p, k)
                except (ValueError, AssertionError):
                    continue
                if q not in frozen:
                    children.append(q)
                    following.add(q)
            edges[p] = children
        current = following
        layers[size + 1] = current
    distance = {p: 0 for p in layers[n * n - 4]}
    for size in range(n * n - 5, 13, -1):
        for p in layers[size]:
            costs = [int(defect(n, q) != 5) + distance[q]
                     for q in edges.get(p, []) if q in distance]
            if costs:
                distance[p] = min(costs)
    values = [int(defect(n, p) != 5) + distance[p]
              for p in layers[14] if p in distance]
    return min(values), layers, distance


class Round88Tests(unittest.TestCase):
    def test_01_scope_and_formal_parameters(self):
        for n in range(10, 17):
            for r in range(5, n - 4):
                chain = tp.two_part_chain(n, r)
                self.assertEqual(chain[0], (r + 1, r - 1, r - 2, 1))
                self.assertEqual(sum(chain[0]), 3 * r - 1)
                self.assertEqual(sum(chain[-1]), n * n - r + 1)
                self.assertEqual(len(chain), n * n - 4 * r + 3)
                self.assertEqual([sum(p) for p in chain],
                                 list(range(3 * r - 1, n * n - r + 2)))
        for bad in ((9, 5), (10, 4), (10, 6), (12, 8)):
            with self.assertRaises(tp.VerificationError):
                tp.two_part_chain(*bad)

    def test_02_independent_prefix_replay_and_terminal(self):
        for n in (10, 11, 13, 16):
            for r in range(5, n - 4):
                p = (r + 1, r - 1, r - 2, 1)
                independent = [p]
                for a in tp.prefix_actions(n, r):
                    p = increment(n, p, a)
                    independent.append(p)
                self.assertEqual(independent, tp.two_part_prefix(n, r))
                expected = list(extremal(n, r))
                expected[n - 2] -= 1
                self.assertEqual(p, tuple(expected))
                self.assertTrue(all(defect(n, q) == r for q in independent))
                self.assertEqual(len(independent), n * n - triangular(r) - 3 * r + 1)

    def test_03_independent_suffix_and_exact_modifications(self):
        for n in range(10, 16):
            for r in range(5, n - 4):
                prefix = tp.two_part_prefix(n, r)
                p = prefix[-1]
                suffix = [p]
                for a in tp.suffix_actions(n, r):
                    p = increment(n, p, a)
                    suffix.append(p)
                self.assertEqual(prefix + suffix[1:], tp.two_part_chain(n, r))
                defects = [defect(n, q) for q in suffix]
                self.assertEqual(defects, [r] + list(range(r - 1, -1, -1)) +
                                 [0] * (len(suffix) - r - 1))
                charged = [q for q in tp.two_part_chain(n, r) if defect(n, q) != r]
                self.assertEqual(len(charged), triangular(r - 1) + 2)
                self.assertEqual(charged, suffix[1:])

    def test_04_formal_qt_terms_are_exact(self):
        for n in (10, 12, 15):
            for r in range(5, n - 4):
                chain = tp.two_part_chain(n, r)
                terms = [(n * n - sum(p), sum(p) - 2 * r) for p in chain]
                expected = [(n * n - 3 * r + 1 - k, r - 1 + k)
                            for k in range(n * n - 4 * r + 3)]
                self.assertEqual(terms, expected)
                self.assertEqual(terms[0][1], r - 1)
                self.assertEqual(len(terms), n * n - 4 * r + 3)

    def test_05_actual_path_covers_and_area(self):
        for n in (10, 11):
            for r in range(5, n - 4):
                words = [gsp.path_from_partition(n, p) for p in tp.two_part_chain(n, r)]
                for p, q, word, next_word in zip(tp.two_part_chain(n, r),
                                                 tp.two_part_chain(n, r)[1:], words, words[1:]):
                    self.assertIn(word, research.local_covers(next_word))
                    self.assertEqual(research.area(word), n * n - sum(p))

    def test_06_complete_old_family_avoidance(self):
        for n in range(10, 14):
            frozen = old_vertices(n)
            for r in range(5, n - 4):
                intersection = frozen.intersection(tp.two_part_chain(n, r))
                self.assertEqual(intersection, set(), (n, r, intersection))

    def test_07_pairwise_disjointness_and_cross_certificate(self):
        for n in range(10, 14):
            layers = list(range(5, n - 4))
            occupied = set()
            for r in layers:
                current = set(tp.two_part_chain(n, r))
                self.assertTrue(occupied.isdisjoint(current))
                occupied.update(current)
            for i, r in enumerate(layers):
                for s in layers[i + 1:]:
                    cert = tp.new_pair_certificate(n, r, s, True)
                    self.assertLess(cert["prefix_row_count"], n)
                    self.assertEqual(cert["suffix_row_count"], n)

    def test_08_order_eight_complete_exact_minimum(self):
        value, layers, distance = independent_low_dp(8)
        self.assertEqual(value, 13)
        self.assertEqual(len(tp.low_order_chain(8)), 47)
        self.assertEqual(sum(defect(8, p) != 5 for p in tp.low_order_chain(8)), 13)
        self.assertTrue(set(tp.low_order_chain(8)).isdisjoint(old_vertices(8)))
        terminal = (11, 9, 8, 7, 6, 4, 3)
        self.assertIn(terminal, tp.low_order_chain(8))
        self.assertEqual(defect(8, terminal), 4)
        self.assertTrue(layers[60])

    def test_09_order_nine_complete_exact_minimum(self):
        value, layers, distance = independent_low_dp(9)
        self.assertEqual(value, 13)
        self.assertEqual(len(tp.low_order_chain(9)), 64)
        self.assertEqual(sum(defect(9, p) != 5 for p in tp.low_order_chain(9)), 13)
        self.assertTrue(set(tp.low_order_chain(9)).isdisjoint(old_vertices(9)))
        terminal = (13, 11, 10, 9, 8, 6, 5, 3)
        self.assertIn(terminal, tp.low_order_chain(9))
        self.assertEqual(defect(9, terminal), 4)
        self.assertTrue(layers[77])

    def test_10_analytic_old_family_certificates(self):
        for n in (10, 11, 14, 20, 40):
            for r in range(5, n - 4):
                before = tp.prefix_old_avoidance_certificate(n, r)
                after = tp.suffix_old_avoidance_certificate(n, r)
                self.assertTrue(before["higher_candidates_use_strict_row_count"])
                self.assertEqual(after["tail_signature"], [0, 1, 0])
                self.assertEqual(len(after["one_part_records"]), n - 6)
                self.assertFalse(after["complete_frozen_set_checked"])
                self.assertGreaterEqual(before["fourth_early_common_size_comparisons"], 0)

    def test_11_chain_and_coverage_formulas(self):
        self.assertEqual(tp.coverage_certificate(8)["current_formal_chain_count"], 25)
        self.assertEqual(tp.coverage_certificate(8)["current_covered_vertex_count"], 1237)
        self.assertEqual(tp.coverage_certificate(9)["current_formal_chain_count"], 28)
        self.assertEqual(tp.coverage_certificate(9)["current_covered_vertex_count"], 1474)
        for n in range(10, 61):
            row = tp.coverage_certificate(n)
            self.assertEqual(row["current_formal_chain_count"], 3 * n)
            self.assertEqual(row["new_covered_vertex_count"],
                             (n - 9) * (n * n - 2 * n + 3))
            self.assertEqual(row["current_covered_vertex_count"],
                             3 * n**3 - 11 * n**2 + 10 * n + 24)
        self.assertEqual(tp.coverage_certificate(10)["current_covered_vertex_count"], 2024)

    def test_12_saved_witness_hash_and_metadata(self):
        raw = WITNESS.read_bytes()
        data = json.loads(raw)
        digest = hashlib.sha256(raw).hexdigest()
        self.assertEqual(len(digest), 64)
        self.assertEqual(data["metadata"]["round"], 88)
        self.assertFalse(data["metadata"]["construction_reads_target_coefficients"])
        self.assertFalse(data["metadata"]["target_file_read_by_build_or_verify"])
        self.assertFalse(data["metadata"]["solver_used_by_build_or_verify"])
        self.assertFalse(data["metadata"]["joint_fifth_layer_sharpness_proved"])
        self.assertFalse(data["metadata"]["general_B_r_plus_proved_sharp"])
        self.assertFalse(data["metadata"]["natural_area_partner_found"])
        self.assertFalse(data["metadata"]["original_problem_solved"])
        self.assertEqual(data["summary"]["low_order_single_label_minima"], {"8": 13, "9": 13})
        self.assertEqual(data["summary"]["maximum_formula_order"], 40)

    def test_13_no_r4_overgeneralization(self):
        # The same formal action idea is legal at r=4 but collides with frozen
        # chains; the public theorem therefore rejects it instead of hiding this.
        with self.assertRaises(tp.VerificationError):
            tp.validate_scope(9, 4)
        with self.assertRaises(tp.VerificationError):
            tp.label(4)
        self.assertNotIn("joint_fifth_layer_exact_minimum", tp.build_analysis.__doc__ or "")


if __name__ == "__main__":
    unittest.main(verbosity=2)
