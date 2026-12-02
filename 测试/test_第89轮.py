#!/usr/bin/env python3
"""Independent focused tests for Round 89; run with python3 -m unittest."""

from __future__ import annotations

import functools
import hashlib
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from typeb.core import research
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import second_two_part_stable_transport as st
from typeb.rowmotion import two_part_stable_transport as tp

WITNESS = ROOT / "见证" / "行运动" / "second-two-part-stable-transport.json"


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
    result = set(tp._frozen_family(n))
    for r in range(5, n - 4):
        result.update(tp.two_part_chain(n, r))
    if n in (8, 9):
        result.update(tp.low_order_chain(n))
    return result


@functools.lru_cache(None)
def independent_low_dp(n):
    """Independent layered graph construction and reverse cost recursion."""
    frozen = old_vertices(n)
    fitted_partitions = gsp.fitted_strict_partitions(n)
    current = {p for p in fitted_partitions if sum(p) == 13 and p not in frozen}
    layers = {13: current}
    edges = {}
    for size in range(13, n * n - 3):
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
    distance = {p: 0 for p in layers[n * n - 3]}
    for size in range(n * n - 4, 12, -1):
        for p in layers[size]:
            costs = [int(defect(n, q) != 5) + distance[q]
                     for q in edges.get(p, []) if q in distance]
            if costs:
                distance[p] = min(costs)
    values = [int(defect(n, p) != 5) + distance[p]
              for p in layers[13] if p in distance]
    return min(values), len(distance), len(layers[n * n - 3])


class Round89Tests(unittest.TestCase):
    def check_low_order(self, n, minimum, length, states, terminals):
        value, state_count, terminal_count = independent_low_dp(n)
        self.assertEqual(value, minimum)
        self.assertEqual(state_count, states)
        self.assertEqual(terminal_count, terminals)
        row = st.low_order_optimality_certificate(n)
        p = (6, 4, 2, 1)
        independent = [p]
        for action in row["explicit_actions"]:
            p = increment(n, p, action)
            independent.append(p)
        self.assertEqual(independent, list(st.low_order_chain(n)))
        self.assertEqual(len(independent), length)
        self.assertEqual(sum(defect(n, p) != 5 for p in independent), minimum)
        self.assertTrue(set(independent).isdisjoint(old_vertices(n)))
        self.assertEqual(sum(independent[-1]), n * n - 3)

    def test_01_scope_and_formal_parameters(self):
        for n in range(11, 17):
            for r in range(5, n - 5):
                chain = st.second_two_part_chain(n, r)
                self.assertEqual(chain[0], (r + 1, r - 1, r - 3, 1))
                self.assertEqual(sum(chain[0]), 3 * r - 2)
                self.assertEqual(sum(chain[-1]), n * n - r + 2)
                self.assertEqual(len(chain), n * n - 4 * r + 5)
                self.assertEqual([sum(p) for p in chain],
                                 list(range(3 * r - 2, n * n - r + 3)))
        for bad in ((10, 5), (11, 4), (11, 6), (12, 7)):
            with self.assertRaises(st.VerificationError):
                st.second_two_part_chain(*bad)

    def test_02_independent_prefix_replay_and_charged_transposition(self):
        for n in (11, 12, 14, 16):
            for r in range(5, n - 5):
                p = (r + 1, r - 1, r - 3, 1)
                independent = [p]
                for a in st.prefix_actions(n, r):
                    p = increment(n, p, a)
                    independent.append(p)
                self.assertEqual(independent, st.second_two_part_prefix(n, r))
                expected = list(extremal(n, r))
                expected[r + 3] -= 1
                self.assertEqual(p, tuple(expected))
                self.assertEqual(len(independent), n * n - triangular(r) - 3 * r + 2)
                charged = [q for q in independent if defect(n, q) == r + 1]
                self.assertEqual([sum(q) for q in charged],
                                 [2 * n + r - 4, 2 * n + r - 3, 2 * n + r - 2])
                self.assertTrue(all(defect(n, q) == r for q in independent
                                    if q not in charged))

    def test_03_independent_suffix_and_upper_bound(self):
        for n in range(11, 16):
            for r in range(5, n - 5):
                prefix = st.second_two_part_prefix(n, r)
                p = prefix[-1]
                suffix = [p]
                for a in st.suffix_actions(n, r):
                    p = increment(n, p, a)
                    suffix.append(p)
                self.assertEqual(prefix + suffix[1:], st.second_two_part_chain(n, r))
                defects = [defect(n, q) for q in suffix]
                self.assertEqual(defects, [r] + list(range(r - 1, -1, -1)) +
                                 [0] * (len(suffix) - r - 1))
                charged = [q for q in st.second_two_part_chain(n, r) if defect(n, q) != r]
                self.assertEqual(len(charged), triangular(r - 1) + 6)
                self.assertEqual(charged[-(len(suffix) - 1):], suffix[1:])
                self.assertEqual(len(charged) - (triangular(r - 1) + 3), 3)

    def test_04_formal_qt_terms_are_exact(self):
        for n in (11, 13, 16):
            for r in range(5, n - 5):
                chain = st.second_two_part_chain(n, r)
                terms = [(n * n - sum(p), sum(p) - 2 * r) for p in chain]
                expected = [(n * n - 3 * r + 2 - k, r - 2 + k)
                            for k in range(n * n - 4 * r + 5)]
                self.assertEqual(terms, expected)

    def test_05_actual_path_covers_and_area(self):
        for n in (11, 12):
            for r in range(5, n - 5):
                chain = st.second_two_part_chain(n, r)
                words = [gsp.path_from_partition(n, p) for p in chain]
                for p, word, next_word in zip(chain, words, words[1:]):
                    self.assertIn(word, research.local_covers(next_word))
                    self.assertEqual(research.area(word), n * n - sum(p))

    def test_06_complete_old_family_avoidance(self):
        for n in range(11, 14):
            frozen = old_vertices(n)
            for r in range(5, n - 5):
                intersection = frozen.intersection(st.second_two_part_chain(n, r))
                self.assertEqual(intersection, set(), (n, r, intersection))

    def test_07_pairwise_disjointness_and_cross_certificate(self):
        for n in range(11, 15):
            layers = list(range(5, n - 5))
            occupied = set()
            for r in layers:
                current = set(st.second_two_part_chain(n, r))
                self.assertTrue(occupied.isdisjoint(current))
                occupied.update(current)
            for i, r in enumerate(layers):
                for s in layers[i + 1:]:
                    cert = st.new_pair_certificate(n, r, s, True)
                    self.assertEqual(len(cert["cross_certificates"]), 2)
                    self.assertTrue(all(row["prefix_row_count"] < n
                                        for row in cert["cross_certificates"]))
                    if s == r + 1:
                        self.assertEqual(cert["adjacent_charged_prefix"]
                                         ["different_rows_one_based"], [1, 3])

    def test_08_order_eight_complete_exact_minimum(self):
        self.check_low_order(8, 18, 49, 11855, 49)

    def test_09_order_nine_complete_exact_minimum(self):
        self.check_low_order(9, 17, 66, 47154, 77)

    def test_10_order_ten_complete_exact_minimum(self):
        self.check_low_order(10, 17, 85, 182726, 113)

    def test_11_order_eleven_complete_exact_minimum(self):
        self.check_low_order(11, 16, 106, 702612, 158)
        chain = st.second_two_part_chain(11, 5)
        self.assertEqual(sum(defect(11, p) != 5 for p in chain), 16)

    def test_12_analytic_old_family_certificates(self):
        for n in (11, 12, 16, 20, 30):
            for r in range(5, n - 5):
                before = st.prefix_old_avoidance_certificate(n, r)
                after = st.suffix_old_avoidance_certificate(n, r)
                self.assertTrue(before["charged_prefix_candidate_classification_closed"])
                self.assertEqual(len(before["charged_prefix_comparisons"]),
                                 10 if r == 5 else 9)
                self.assertTrue(after["canonical_hook_exception"]
                                ["outside_new_size_range"])
                self.assertTrue(after["one_part_common_size_comparisons"])
                self.assertFalse(after["complete_frozen_set_checked"])

    def test_13_chain_and_coverage_formulas(self):
        expected = {8: (26, 1286), 9: (29, 1540), 10: (31, 2109)}
        for n, pair in expected.items():
            row = st.coverage_certificate(n)
            self.assertEqual((row["current_formal_chain_count"],
                              row["current_covered_vertex_count"]), pair)
        for n in range(11, 31):
            row = st.coverage_certificate(n)
            self.assertEqual(row["current_formal_chain_count"], 4 * n - 10)
            self.assertEqual(row["new_covered_vertex_count"],
                             (n - 10) * (n * n - 2 * n + 7))
            self.assertEqual(row["current_covered_vertex_count"],
                             4 * n**3 - 23 * n**2 + 37 * n - 46)
        self.assertEqual(st.coverage_certificate(11)["current_covered_vertex_count"], 2902)

    def test_14_saved_witness_hash_and_metadata(self):
        raw = WITNESS.read_bytes()
        data = json.loads(raw)
        self.assertEqual(len(hashlib.sha256(raw).hexdigest()), 64)
        self.assertEqual(data["metadata"]["round"], 89)
        self.assertFalse(data["metadata"]["construction_reads_target_coefficients"])
        self.assertFalse(data["metadata"]["target_file_read_by_build_or_verify"])
        self.assertFalse(data["metadata"]["solver_used_by_build_or_verify"])
        self.assertFalse(data["metadata"]["general_single_label_sharpness_proved"])
        self.assertFalse(data["metadata"]["joint_fifth_layer_sharpness_proved"])
        self.assertFalse(data["metadata"]["natural_area_partner_found"])
        self.assertFalse(data["metadata"]["original_problem_solved"])
        self.assertEqual(data["summary"]["low_order_single_label_minima"],
                         {"8": 18, "9": 17, "10": 17, "11": 16})
        self.assertEqual(data["summary"]["maximum_formula_order"], 30)

    def test_15_no_sharpness_or_scope_overgeneralization(self):
        row = st._chain_certificate(12, 5, False)
        self.assertEqual(row["gap_above_lower_bound"], 3)
        self.assertFalse(row["attains_lower_bound"])
        self.assertFalse(row["general_single_label_exact_minimum_claimed"])
        with self.assertRaises(st.VerificationError):
            st.validate_scope(10, 5)
        with self.assertRaises(st.VerificationError):
            st.label(4)
        self.assertEqual(st.coverage_certificate(10)["new_covered_vertex_count"], 85)


if __name__ == "__main__":
    unittest.main(verbosity=2)
