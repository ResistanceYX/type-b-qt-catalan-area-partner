#!/usr/bin/env python3
"""Independent focused tests for Round 92; no saved target or solver is used."""

from __future__ import annotations

import functools
import hashlib
import json
from pathlib import Path
import unittest

from typeb.core import research
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import triple_one_fifth_stable_transport as tt

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/triple-one-fifth-stable-transport.json"
SHA256 = "c29c264ae19bae6fc0a11a2deaa6c1a1713b4819b053c025fcfe4b7493194a89"
BYTES = 71418


def fitted(n, p):
    if not (type(p) is tuple and 1 <= len(p) <= n):
        raise ValueError((n, p))
    assert all(type(x) is int and x > 0 for x in p)
    assert all(p[i] > p[i + 1] for i in range(len(p) - 1))
    assert all(x <= 2 * n - 1 - 2 * i for i, x in enumerate(p))


def increment(n, p, k):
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


def replay(n, entry, actions):
    member = entry
    result = [member]
    for action in actions:
        member = increment(n, member, action)
        result.append(member)
    return result


def defect(n, p):
    fitted(n, p)
    return min(sum(p[1::2]), 2 * n - 1 - p[0])


@functools.lru_cache(maxsize=None)
def independent_complete_dp(n):
    """Forward reachable layers and reverse exact remaining costs."""
    start, end = 12, n * n - 2
    frozen = tt._frozen_family(n)
    layers = {start: {p for p in gsp.fitted_strict_partitions(n)
                      if sum(p) == start and p not in frozen}}
    adjacency = {}
    for size in range(start, end):
        following = set()
        for p in layers[size]:
            children = []
            for action in range(1, len(p) + 2):
                try:
                    child = increment(n, p, action)
                except (ValueError, AssertionError):
                    continue
                if child not in frozen:
                    children.append((action, child))
                    following.add(child)
            adjacency[p] = tuple(children)
        layers[size + 1] = following
    remaining = {p: 0 for p in layers[end]}
    for size in range(end - 1, start - 1, -1):
        for p in layers[size]:
            values = [int(defect(n, child) != 5) + remaining[child]
                      for _, child in adjacency[p] if child in remaining]
            if values:
                remaining[p] = min(values)
    entries = {p: int(defect(n, p) != 5) + remaining[p]
               for p in layers[start] if p in remaining}
    minimum = min(entries.values())
    member = (5, 4, 3)
    assert member in entries and entries[member] == minimum
    path = [member]
    actions = []
    while sum(member) < end:
        values = [(int(defect(n, child) != 5) + remaining[child], action, child)
                  for action, child in adjacency[member] if child in remaining]
        value, action, child = min(values, key=lambda row: (row[0], row[1], row[2]))
        assert value == remaining[member]
        actions.append(action)
        path.append(child)
        member = child
    return {"minimum": minimum, "states": len(remaining),
            "terminals": len(layers[end]), "entries": entries,
            "path": tuple(path), "actions": tuple(actions)}


class Round92Tests(unittest.TestCase):
    def test_01_scope_and_formal_parameters(self):
        for n in (11, 12, 30):
            formal = tt.sp.stable_string_parameters(n, (2, 1, 1, 1))
            self.assertEqual((formal["entry_size"], formal["end_size"], formal["L"]),
                             (12, n * n - 2, n * n - 13))
            self.assertEqual(len(tt.triple_one_chain(n)), n * n - 13)
        with self.assertRaises(tt.VerificationError):
            tt.triple_one_chain(10)

    def test_02_independent_prefix_replay(self):
        for n in (11, 12):
            actions = tuple(a for _, word in tt.prefix_action_blocks(n) for a in word)
            independent = replay(n, (5, 4, 3), actions)
            self.assertEqual(independent, tt.triple_one_prefix(n))
            self.assertEqual(independent[-1], tt.post_extremal_target(n))
            self.assertEqual(len(independent), n * n - 28)
            charged = [p for p in independent if defect(n, p) != 5]
            expected = ([(5, 4, 3), (6, 4, 3), (7, 6, 3), (8, 6, 3), (8, 7, 3)] +
                        [(x, 7, 3) for x in range(9, 2 * n - 6)] +
                        [(2 * n - 7, 7, 4)])
            self.assertEqual(charged, expected)
            self.assertEqual(len(charged), 2 * n - 9)

    def test_03_suffix_defects_and_upper_bound(self):
        expected = (1,) * 5 + (2,) * 4 + (3,) * 3 + (4,) * 2 + (5,)
        for n in (11, 12, 20):
            self.assertEqual(tt.suffix_actions(n), expected)
            defects = [defect(n, p) for p in tt.triple_one_chain(n)]
            self.assertEqual(sum(d != 5 for d in defects), 2 * n + 6)
            self.assertEqual(defects[-16:], [5, 4, 3, 2, 1] + [0] * 11)
            self.assertGreater(2 * n + 6, 14)

    def test_04_formal_qt_terms(self):
        for n in (11, 13):
            terms = [(n * n - sum(p), sum(p) - 10)
                     for p in tt.triple_one_chain(n)]
            self.assertEqual(terms, [(n * n - 12 - k, 2 + k)
                                     for k in range(n * n - 13)])

    def test_05_actual_path_covers_and_areas(self):
        n = 11
        chain = tt.triple_one_chain(n)
        words = [gsp.path_from_partition(n, p) for p in chain]
        for p, q, pw, qw in zip(chain, chain[1:], words, words[1:]):
            self.assertIn(pw, research.local_covers(qw))
            self.assertEqual(research.area(pw), n * n - sum(p))

    def test_06_charged_prefix_candidate_classification(self):
        for n in (11, 12, 20):
            row = tt.charged_prefix_avoidance_certificate(n, True)
            self.assertEqual(len(row["fixed_size_classification"]), 5)
            self.assertTrue(row["old_three_row_second_seven_third_three_excluded"])
            self.assertTrue(row["old_three_row_second_seven_third_four_at_terminal_size_excluded"])
            self.assertEqual(row["moving_size_interval"], [19, 2 * n + 3])
            self.assertEqual(row["terminal_new"], [2 * n - 7, 7, 4])

    def test_07_same_layer_and_higher_prefix_certificates(self):
        for n in (11, 12, 20):
            row = tt.normal_prefix_avoidance_certificate(n, True)
            self.assertEqual(set(row["same_layer"]),
                             {"round73_5", "round77_5", "round88_5", "round89_5",
                              "round90_(3,1,1)", "round91_(2,2,1)"})
            self.assertTrue(all(x["all_affine_block_differences_nonzero"]
                                for x in row["same_layer"].values()))
            self.assertEqual(set(row["higher_suffix_candidates"]),
                             {"round73", "round77", "round88", "round89"})

    def test_08_closed_suffix_size_separation(self):
        for n in (11, 12, 20):
            row = tt.suffix_old_avoidance_certificate(n, True)
            self.assertEqual(row["old_tail_hit_count"], 8)
            self.assertEqual(row["seventh_hook_size_N_minus"], 29)
            self.assertEqual(row["third_layer_size_interval_N_minus"], [25, 20])
            self.assertEqual(row["fourth_layer_common_size_N_minus"], 12)
            self.assertEqual(row["new_minus_old_at_common_size"],
                             [4, -1, -1, -1, -1] + [0] * (n - 5))

    def test_09_complete_direct_avoidance_at_detailed_orders(self):
        for n in (11, 12, 13):
            chain = set(tt.triple_one_chain(n))
            self.assertFalse(chain & tt._frozen_family(n))
            self.assertEqual(len(chain), n * n - 13)

    def check_low_order(self, n, minimum, states, terminals):
        independent = independent_complete_dp(n)
        self.assertEqual((independent["minimum"], independent["states"],
                          independent["terminals"]), (minimum, states, terminals))
        row = tt.low_order_optimality_certificate(n)
        self.assertEqual(row["single_label_exact_minimum"], minimum)
        self.assertEqual(row["finite_remaining_state_count"], states)
        self.assertEqual(row["reachable_terminal_count"], terminals)
        self.assertEqual(len(row["entries"]), 1)
        self.assertEqual(row["entries"][0]["entry"], [5, 4, 3])
        self.assertEqual(row["entries"][0]["minimum_cost"], minimum)
        self.assertEqual(replay(n, (5, 4, 3), independent["actions"]),
                         list(independent["path"]))
        self.assertEqual(sum(defect(n, p) != 5 for p in independent["path"]), minimum)
        self.assertFalse(set(independent["path"]) & tt._frozen_family(n))
        self.assertEqual(independent["path"], tt.low_order_chain(n))

    def test_10_order_eight_independent_complete_minimum(self):
        self.check_low_order(8, 22, 11456, 15)

    def test_11_order_nine_independent_complete_minimum(self):
        self.check_low_order(9, 24, 46615, 22)

    def test_12_order_ten_independent_complete_minimum(self):
        self.check_low_order(10, 25, 182045, 30)

    def test_13_order_eleven_independent_minimum_and_closed_identity(self):
        self.check_low_order(11, 28, 701784, 39)
        self.assertEqual(independent_complete_dp(11)["path"], tuple(tt.triple_one_chain(11)))

    def test_14_pure_hook_complete_frozen_entry_census(self):
        for n in range(8, 12):
            row = tt.pure_hook_low_order_entry_certificate(n)
            independent = [p for p in gsp.fitted_strict_partitions(n) if sum(p) == 11]
            self.assertEqual(len(independent), 12)
            self.assertTrue(all(p in tt._frozen_family(n) for p in independent))
            self.assertEqual((row["entry_count"], row["unfrozen_entry_count"]), (12, 0))
            self.assertFalse(row["general_nonexistence_or_other_frozen_model_claimed"])

    def test_15_actual_frozen_coverage_and_formula_replay(self):
        expected = {8: (21, 1113), 9: (23, 1592), 10: (25, 2183),
                    11: (28, 2998), 12: (32, 4116)}
        for n, pair in expected.items():
            row = tt.coverage_certificate(n)
            self.assertEqual((row["current_frozen_chain_count"],
                              row["current_frozen_covered_vertex_count"]), pair)
            self.assertFalse(row["legacy_mixed_account_used_for_current_coverage"])
        for n in (11, 12, 20, 30):
            row = tt.formula_order_certificate(n)
            self.assertEqual((row["length"], row["modifications"]),
                             (n * n - 13, 2 * n + 6))
            coverage = tt.coverage_certificate(n)
            self.assertEqual(coverage["current_frozen_chain_count"], 4 * n - 16)
            self.assertEqual(coverage["current_frozen_covered_vertex_count"],
                             4 * n**3 - 23 * n**2 + 59 * n - 192)

    def test_16_saved_witness_hash_and_negative_metadata(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), SHA256)
        witness = json.loads(raw)
        metadata = witness["metadata"]
        self.assertTrue(metadata["general_order_family_for_(2,1,1,1)_constructed"])
        self.assertFalse(metadata["pure_hook_(1^5)_chain_constructed"])
        self.assertFalse(metadata["general_single_label_sharpness_proved"])
        self.assertFalse(metadata["whole_fifth_layer_constructed"])
        self.assertFalse(metadata["joint_fifth_layer_sharpness_proved"])
        self.assertFalse(metadata["original_problem_solved"])
        self.assertTrue(witness["summary"]["legacy_mixed_account_corrected_not_reused"])
        coverage = {row["n"]: row for row in witness["coverage"]}
        for row in coverage.values():
            self.assertEqual(row["previous_frozen_covered_vertex_count"] +
                             row["new_covered_vertex_count"],
                             row["current_frozen_covered_vertex_count"])
            self.assertEqual(row["previous_frozen_chain_count"] +
                             row["new_frozen_chain_count"],
                             row["current_frozen_chain_count"])
        summary = witness["summary"]["current_frozen_covered_vertices"]
        self.assertEqual([summary[str(n)] for n in (8, 9, 10)],
                         [coverage[n]["current_frozen_covered_vertex_count"]
                          for n in (8, 9, 10)])


if __name__ == "__main__":
    unittest.main(verbosity=2)
