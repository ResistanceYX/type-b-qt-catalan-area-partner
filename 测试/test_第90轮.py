#!/usr/bin/env python3
"""Independent focused tests for Round 90; no saved target or solver is used."""

from __future__ import annotations

import hashlib
from pathlib import Path
import unittest

from typeb.core import research
from typeb.rowmotion import double_one_fifth_stable_transport as dt
from typeb.rowmotion import fourth_layer_stable_completion as fourth
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/double-one-fifth-stable-transport.json"
SHA256 = "3abca97caf69020b6ba1dc20d2b5e32575bc42981fb167b108cf3f17941cd6bc"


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


class Round90Tests(unittest.TestCase):
    def test_01_scope_and_formal_parameters(self):
        for n in (11, 12, 30):
            formal = dt.sp.stable_string_parameters(n, (3, 1, 1))
            self.assertEqual((formal["entry_size"], formal["end_size"], formal["L"]),
                             (13, n * n - 3, n * n - 15))
            self.assertEqual(len(dt.double_one_chain(n)), n * n - 15)
        with self.assertRaises(dt.VerificationError):
            dt.double_one_chain(10)

    def test_02_independent_prefix_replay(self):
        for n in (11, 12):
            actions = tuple(a for _, word in dt.prefix_action_blocks(n) for a in word)
            independent = replay(n, (8, 4, 1), actions)
            self.assertEqual(independent, dt.double_one_prefix(n))
            self.assertEqual(independent[-1], dt.post_extremal_target(n))
            self.assertEqual(len(independent), n * n - 29)
            self.assertEqual([defect(n, p) for p in independent[:4]], [4, 4, 4, 5])
            self.assertTrue(all(defect(n, p) == 5 for p in independent[3:]))

    def test_03_suffix_defects_and_upper_bound(self):
        expected = (1, 2, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4)
        for n in (11, 12, 20):
            self.assertEqual(dt.suffix_actions(n), expected)
            chain = dt.double_one_chain(n)
            defects = [defect(n, p) for p in chain]
            self.assertEqual(sum(d != 5 for d in defects), 17)
            self.assertEqual(defects[-15:], [5, 4, 4, 3, 2, 1] + [0] * 9)
            self.assertLess(13, 17)

    def test_04_formal_qt_terms(self):
        for n in (11, 13):
            chain = dt.double_one_chain(n)
            terms = [(n * n - sum(p), sum(p) - 10) for p in chain]
            self.assertEqual(terms, [(n * n - 13 - k, 3 + k)
                                     for k in range(n * n - 15)])

    def test_05_actual_path_covers_and_areas(self):
        n = 11
        chain = dt.double_one_chain(n)
        words = [gsp.path_from_partition(n, p) for p in chain]
        for p, q, pw, qw in zip(chain, chain[1:], words, words[1:]):
            self.assertIn(pw, research.local_covers(qw))
            self.assertEqual(research.area(pw), n * n - sum(p))

    def test_06_fixed_size_charged_candidate_classification(self):
        for n in (11, 12, 20):
            row = dt.charged_prefix_avoidance_certificate(n, True)
            self.assertEqual([r["size"] for r in row["fixed_size_classification"]],
                             [13, 14, 15])
            self.assertTrue(all(len(r["old_candidates"]) == 3
                                for r in row["fixed_size_classification"]))

    def test_07_same_layer_and_higher_prefix_certificates(self):
        for n in (11, 12, 20):
            row = dt.normal_prefix_avoidance_certificate(n, True)
            self.assertEqual(set(row["same_layer"]),
                             {"round73_5", "round77_5", "round88_5", "round89_5"})
            self.assertTrue(all(x["all_affine_block_differences_nonzero"]
                                for x in row["same_layer"].values()))
            self.assertEqual(set(row["higher_suffix_candidates"]),
                             {"round73", "round77", "round88", "round89"})

    def test_08_closed_suffix_tail_identities(self):
        for n in (11, 12, 20):
            row = dt.suffix_old_avoidance_certificate(n, True)
            N = n * n
            self.assertEqual([r["size"] for r in row["third_layer_common_size_identities"]],
                             [N - 17, N - 16, N - 15])
            self.assertTrue(row["sixth_hook_only_hit_at_N_minus_22_below_suffix"])
            self.assertEqual(row["old_tail_hit_count"], 6)

    def test_09_complete_direct_avoidance_at_detailed_orders(self):
        for n in (11, 12, 13):
            chain = set(dt.double_one_chain(n))
            self.assertFalse(chain & dt._frozen_family(n))
            self.assertEqual(len(chain), n * n - 15)

    def check_low_order(self, n, minimum, states, terminals):
        row = dt.low_order_optimality_certificate(n)
        self.assertEqual(row["single_label_exact_minimum"], minimum)
        self.assertEqual(row["finite_remaining_state_count"], states)
        self.assertEqual(row["reachable_terminal_count"], terminals)
        self.assertEqual(len(row["entries"]), 3)
        self.assertEqual(min(x["minimum_cost"] for x in row["entries"]), minimum)
        independent = replay(n, (8, 4, 1), row["explicit_actions"])
        self.assertEqual(independent, list(dt.low_order_chain(n)))
        self.assertEqual(sum(defect(n, p) != 5 for p in independent), minimum)
        self.assertFalse(set(independent) & dt._frozen_family(n))

    def test_10_order_eight_complete_minimum(self):
        self.check_low_order(8, 18, 11794, 48)

    def test_11_order_nine_complete_minimum(self):
        self.check_low_order(9, 17, 47080, 76)

    def test_12_order_ten_complete_minimum(self):
        self.check_low_order(10, 17, 182633, 112)

    def test_13_order_eleven_complete_minimum_and_closed_identity(self):
        self.check_low_order(11, 17, 702498, 157)
        self.assertEqual(dt.low_order_chain(11), tuple(dt.double_one_chain(11)))

    def test_14_coverage_and_selected_formula_replay(self):
        expected = {8: (27, 1335), 9: (30, 1606), 10: (32, 2194),
                    11: (35, 3008), 12: (39, 4127)}
        for n, pair in expected.items():
            row = dt.coverage_certificate(n)
            self.assertEqual((row["current_formal_chain_count"],
                              row["current_covered_vertex_count"]), pair)
        for n in (11, 12, 20, 30):
            row = dt.formula_order_certificate(n)
            self.assertEqual((row["length"], row["modifications"]),
                             (n * n - 15, 17))

    def test_15_saved_witness_hash_and_negative_metadata(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), 55047)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), SHA256)
        import json
        witness = json.loads(raw)
        metadata = witness["metadata"]
        self.assertFalse(metadata["general_(r-2,1,1)_family_constructed"])
        self.assertFalse(metadata["general_single_label_sharpness_proved"])
        self.assertFalse(metadata["joint_fifth_layer_sharpness_proved"])
        self.assertFalse(metadata["original_problem_solved"])
        # The natural three-row entry does not extend to r=6: at n=12 it is
        # already frozen in the completed fourth-layer (2,2) chain.
        self.assertIn((10, 5, 1), fourth.stable_chains(12)[(2, 2)])


if __name__ == "__main__":
    unittest.main(verbosity=2)
