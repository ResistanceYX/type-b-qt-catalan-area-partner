#!/usr/bin/env python3
"""Independent focused tests for Round 87; no target coefficients or solvers."""

from __future__ import annotations

import ast
import copy
import functools
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from typeb.core import research
from typeb.rowmotion import fourth_layer_complete_prefix as cp
from typeb.rowmotion import fourth_layer_entry_barrier as barrier
from typeb.rowmotion import fourth_layer_order_seven_completion as oc
from typeb.rowmotion import fourth_layer_stable_completion as sc
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/fourth-layer-order-seven-completion.json"
MODULE = ROOT / "src/typeb/rowmotion/fourth_layer_order_seven_completion.py"
HASH = "60932d727f8095ef0591d4095adea027973bcd406fdb079cd746ff0f00d130f0"
BYTES = 11904
C, A, Z = LABELS = ((3, 1), (2, 2), (2, 1, 1))
N = 49
ENTRIES = {C: (5, 4, 2), A: (5, 4, 1), Z: (4, 3, 2, 1)}
START = {C: 11, A: 10, Z: 10}
END = {C: 46, A: 47, Z: 47}
WORDS = {
    C: [3, 1, 2, 1, 1, 1, 2, 2, 3, 3, 3, 4, 2, 4, 4, 4, 4, 5,
        3, 5, 5, 5, 6, 4, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 6],
    A: [1, 3, 2, 1, 1, 1, 2, 2, 4, 2, 3, 3, 3, 4, 4, 4, 5, 3,
        3, 5, 5, 6, 4, 4, 6, 7, 1, 1, 1, 1, 2, 2, 2, 3, 4, 5, 5],
    Z: [1, 1, 1, 1, 1, 2, 2, 2, 3, 2, 3, 3, 4, 3, 4, 4, 4, 5,
        5, 2, 5, 5, 6, 6, 3, 4, 1, 1, 1, 1, 2, 2, 2, 3, 3, 5, 7],
}
ALL_ENTRIES = {
    C: ((6, 4, 1), (5, 4, 2), (5, 3, 2, 1)),
    A: ((5, 4, 1), (4, 3, 2, 1)),
    Z: ((5, 4, 1), (4, 3, 2, 1)),
}


def fitted(n, p):
    return (type(p) is tuple and 1 <= len(p) <= n and
            all(type(x) is int and x > 0 for x in p) and
            all(p[i] > p[i+1] for i in range(len(p)-1)) and
            all(x <= 2*n-1-2*i for i, x in enumerate(p)))


def defect(n, p):
    return min(sum(p[1::2]), 2*n-1-p[0])


def act(n, p, a):
    if not fitted(n, p) or type(a) is not int or not 1 <= a <= len(p)+1:
        raise ValueError((n, p, a))
    row = list(p)
    if a == len(row)+1:
        row.append(1)
    else:
        row[a-1] += 1
    result = tuple(row)
    if not fitted(n, result):
        raise ValueError((n, p, a, result))
    return result


def charge(p):
    return int(defect(7, p) != 4)


@functools.lru_cache(maxsize=1)
def independent_chains():
    result = {}
    for label in LABELS:
        path = [ENTRIES[label]]
        for action in WORDS[label]:
            path.append(act(7, path[-1], action))
        result[label] = tuple(path)
    return result


@functools.lru_cache(maxsize=1)
def independent_graph_data():
    frozen = set(barrier._frozen_family(7))

    def children(p):
        out = []
        for action in range(1, len(p)+2):
            try:
                q = act(7, p, action)
            except ValueError:
                continue
            if q not in frozen:
                out.append(q)
        return tuple(out)

    layers, adjacency, remaining = {}, {}, {}
    for label in LABELS:
        current = set(ALL_ENTRIES[label])
        label_layers = {START[label]: current}
        label_adjacency = {}
        for size in range(START[label], END[label]):
            following = set()
            for p in current:
                label_adjacency[p] = children(p)
                following.update(label_adjacency[p])
            current = following
            label_layers[size+1] = current
        h = {p: 0 for p in label_layers[END[label]]}
        for size in range(END[label]-1, START[label]-1, -1):
            for p in label_layers[size]:
                values = [charge(q)+h[q] for q in label_adjacency.get(p, ()) if q in h]
                if values:
                    h[p] = min(values)
        layers[label], adjacency[label], remaining[label] = label_layers, label_adjacency, h
    return layers, adjacency, remaining


@functools.lru_cache(maxsize=1)
def independent_below_39_exclusion():
    """Layered label-triple DP, written independently of the formal heap search."""
    _, adjacency, remaining = independent_graph_data()
    current = {}
    for a0 in ALL_ENTRIES[A]:
        for z0 in ALL_ENTRIES[Z]:
            if a0 == z0:
                continue
            for a1 in adjacency[A].get(a0, ()):
                for z1 in adjacency[Z].get(z0, ()):
                    for c1 in ALL_ENTRIES[C]:
                        state = (c1, a1, z1)
                        if len(set(state)) < 3 or any(
                                v not in remaining[label] for v, label in zip(state, LABELS)):
                            continue
                        g = charge(a0)+charge(z0)+sum(charge(v) for v in state)
                        bound = g+sum(remaining[label][v] for v, label in zip(state, LABELS))
                        if bound < 39:
                            current[state] = min(g, current.get(state, 10**9))
    counts = {}
    size = 11
    while current:
        counts[size] = len(current)
        following = {}
        for state, g in current.items():
            if size == 46:
                for a2 in adjacency[A].get(state[1], ()):
                    for z2 in adjacency[Z].get(state[2], ()):
                        if a2 != z2 and g+charge(a2)+charge(z2) < 39:
                            raise AssertionError(("independent goal below 39", state, a2, z2))
                continue
            for c2 in adjacency[C].get(state[0], ()):
                for a2 in adjacency[A].get(state[1], ()):
                    if a2 == c2:
                        continue
                    for z2 in adjacency[Z].get(state[2], ()):
                        if z2 in (c2, a2):
                            continue
                        new = (c2, a2, z2)
                        ng = g+charge(c2)+charge(a2)+charge(z2)
                        if any(v not in remaining[label] for v, label in zip(new, LABELS)):
                            continue
                        bound = ng+sum(remaining[label][v] for v, label in zip(new, LABELS))
                        if bound < 39:
                            following[new] = min(ng, following.get(new, 10**9))
        current = following
        size += 1
    return counts


def packed(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


class Round87Tests(unittest.TestCase):
    def test_01_scope_parameters_and_correct_total_conversion(self):
        par = oc.parameters()
        self.assertEqual((par["n"], par["N"], par["prefix_end_size"]), (7, 49, 38))
        self.assertEqual((par["C_length"], par["A_Z_length"]), (36, 38))
        self.assertEqual(par["new_chain_vertex_count"], 112)
        self.assertEqual(par["new_chain_modification_total"], 39)
        self.assertEqual(par["round_83_frozen_lower_bound"], 50)
        self.assertEqual(par["frozen_fourth_layer_exact_minimum"], 55)
        self.assertEqual((par["old_formal_chain_count"], par["current_formal_chain_count"]), (19, 22))
        self.assertEqual((par["old_covered_vertex_count"], par["current_covered_vertex_count"]), (682, 794))
        self.assertTrue(par["order_seven_claimed"])
        self.assertFalse(par["other_orders_claimed_by_this_finite_search"])
        self.assertFalse(par["general_B_4_plus_exactness_claimed"])
        attainment = oc.exact_minimum_certificate()
        self.assertEqual(sum([14, 14, 11, 9, 7]), 55)
        self.assertEqual(42+sum([6, 5, 2]), 55)
        self.assertNotEqual(42+39, 55)
        self.assertTrue(attainment["near_top_suffix_cost_not_double_counted"])

    def test_02_independent_action_replay_and_official_chains(self):
        paths = independent_chains()
        expected_ends = {C: (13, 11, 9, 7, 4, 2),
                         A: (13, 11, 8, 7, 5, 2, 1),
                         Z: (13, 11, 9, 6, 5, 2, 1)}
        for label, path in paths.items():
            self.assertEqual(path, oc.stable_chains()[label])
            self.assertEqual(path[-1], expected_ends[label])
            self.assertEqual(len(path), 36 if label == C else 38)
            self.assertEqual([sum(p) for p in path], list(range(START[label], END[label]+1)))
            self.assertTrue(all(fitted(7, p) for p in path))
            self.assertEqual(sum(charge(p) for p in path), {C: 14, A: 14, Z: 11}[label])
            formal = sp.stable_string_parameters(7, label)
            self.assertEqual((sum(path[0]), sum(path[-1]), len(path)),
                             (formal["entry_size"], formal["end_size"], formal["L"]))

    def test_03_truncated_prefix_suffix_and_defect_accounts(self):
        expected = {
            C: ((9, 5, 3), (12, 8, 7, 6, 4, 1), 3, 6, 8),
            A: ((9, 6, 2), (11, 8, 7, 6, 3, 2, 1), 3, 5, 9),
            Z: ((9, 5, 2, 1), (11, 8, 7, 6, 4, 2), 0, 2, 9),
        }
        transport = oc.transport_certificate()
        for label, path in independent_chains().items():
            at17, at38, early, prefix_cost, suffix_cost = expected[label]
            self.assertEqual(path[17-START[label]], at17)
            self.assertEqual(path[38-START[label]], at38)
            self.assertEqual(sum(charge(p) for p in path[:18-START[label]]), early)
            prefix = path[:39-START[label]]
            suffix = path[38-START[label]:]
            self.assertEqual(sum(charge(p) for p in prefix), prefix_cost)
            self.assertEqual(sum(charge(p) for p in suffix[1:]), suffix_cost)
            self.assertEqual(sum(charge(p) for p in path), prefix_cost+suffix_cost)
            row = transport["paths"][str(list(label))]
            self.assertEqual(row["complete_prefix_modifications"], prefix_cost)
            self.assertEqual(row["suffix_modifications_after_shared_join"], suffix_cost)
            self.assertEqual(row["old_defects"], [defect(7, p) for p in path])

    def test_04_complete_frozen_family_direct_avoidance(self):
        frozen = set(barrier._frozen_family(7))
        self.assertEqual(len(frozen), 450)
        for label, path in independent_chains().items():
            self.assertFalse(set(path) & frozen, label)
        cert = oc.frozen_avoidance_certificate()
        self.assertTrue(cert["all_three_avoid_complete_frozen_family"])
        self.assertEqual(sum(row["vertices_checked"] for row in cert["paths"].values()), 112)

    def test_05_direct_disjointness_and_signature_exception(self):
        paths = independent_chains()
        observed = []
        common_counts = []
        for left, right in itertools.combinations(LABELS, 2):
            self.assertFalse(set(paths[left]) & set(paths[right]))
            dl = {sum(p): p for p in paths[left]}
            dr = {sum(p): p for p in paths[right]}
            common = sorted(set(dl) & set(dr))
            common_counts.append(len(common))
            collisions = [s for s in common if sc.odd_last_signature(dl[s]) == sc.odd_last_signature(dr[s])]
            observed.append(collisions)
            for size in collisions:
                self.assertNotEqual(dl[size], dr[size])
        self.assertEqual(common_counts, [36, 36, 38])
        self.assertEqual(observed, [[], [], [28]])
        cert = oc.pairwise_disjointness_certificate()
        self.assertTrue(cert["pairwise_complete_chains_disjoint"])
        self.assertTrue(cert["proof_uses_direct_complete_vertex_comparison"])
        self.assertTrue(cert["signature_alone_does_not_prove_order_seven_disjointness"])

    def test_06_terminal_census_dead_end_and_old_bounds(self):
        extreme = cp.extremal_four(7)
        self.assertEqual(extreme, (9, 8, 7, 6, 5, 3, 1))
        terminals = {}
        for row in range(5, 8):
            p = list(extreme); p[row-1] -= 1
            terminals[row] = tuple(x for x in p if x)
            self.assertEqual((sum(terminals[row]), defect(7, terminals[row])), (38, 4))
        frozen = set(barrier._frozen_family(7))
        self.assertEqual([r for r in range(5, 8) if terminals[r] not in frozen], [5])
        self.assertIn(terminals[6], op.one_part_chain(7, 4))
        self.assertIn(terminals[7], tri.canonical_chain(7, 4))
        outgoing = []
        for action in range(1, len(terminals[5])+2):
            try:
                outgoing.append((action, act(7, terminals[5], action)))
            except ValueError:
                pass
        self.assertEqual(outgoing, [(1, (10, 8, 7, 6, 4, 3, 1)), (5, extreme)])
        self.assertTrue(all(p in frozen for _, p in outgoing))
        old = cp.lower_bound_certificate(7)
        self.assertEqual((old["round_82_truncated_minimum"], old["terminal_correction"],
                          old["complete_prefix_lower_bound"], old["frozen_fourth_layer_lower_bound"]),
                         (6, 2, 8, 50))
        self.assertEqual(51-42-6, 3)
        cert = oc.terminal_barrier_certificate()
        self.assertEqual(cert["unfrozen_legal_successor_count"], 0)
        self.assertTrue(cert["old_50_and_51_cases_subsumed_by_complete_below_39_exclusion"])

    def test_07_independent_single_label_reverse_dp(self):
        layers, _, remaining = independent_graph_data()
        minima = {}
        for label in LABELS:
            values = [charge(p)+remaining[label][p] for p in ALL_ENTRIES[label]]
            minima[label] = min(values)
            self.assertEqual(len(layers[label][END[label]]), 31 if label == C else 12)
        self.assertEqual(minima, {C: 10, A: 11, Z: 11})
        self.assertEqual(sum(minima.values()), 32)
        cert = oc.single_path_bound_certificate()
        self.assertEqual(cert["single_path_lower_bound_sum"], 32)
        self.assertFalse(cert["joint_attainment_claimed_for_sum_32"])
        self.assertTrue(cert["fixed_round_82_single_path_sum_is_not_a_global_bound"])

    def test_08_independent_complete_joint_exclusion_below_39(self):
        counts = independent_below_39_exclusion()
        self.assertEqual(sum(counts.values()), 10698)
        self.assertEqual(max(counts), 35)
        self.assertEqual(counts[11], 4)
        self.assertEqual(counts[18], 40)
        self.assertEqual(counts[27], 1320)
        cert = oc.joint_optimality_certificate()
        self.assertEqual(cert["expanded_state_count"], 10698)
        self.assertEqual(cert["expanded_state_count_by_completion_lower_bound"], {"38": 10698})
        self.assertEqual(cert["goal_below_39_count"], 0)
        self.assertTrue(cert["heap_exhausted"])
        self.assertTrue(cert["all_joint_costs_below_39_excluded"])
        self.assertFalse(cert["search_failure_or_timeout_used_as_proof"])
        attainment = oc.exact_minimum_certificate()
        self.assertEqual(attainment["joint_minimum"], 39)
        self.assertEqual(attainment["total_modifications"], 55)
        self.assertTrue(attainment["all_totals_from_50_through_54_excluded"])
        self.assertEqual(attainment["gap_over_B_4_plus"], 11)

    def test_09_actual_path_covers_saturation_areas_and_coverage(self):
        for label, path in independent_chains().items():
            words = [gsp.path_from_partition(7, p) for p in path]
            for parent, child, pw, cw in zip(path, path[1:], words, words[1:]):
                self.assertIn(pw, research.local_covers(cw))
                before, after = research.path_cells(pw), research.path_cells(cw)
                self.assertTrue(after < before)
                self.assertEqual(len(before-after), 1)
                self.assertEqual(sum(parent)+1, sum(child))
            self.assertEqual([research.area(w) for w in words], [N-sum(p) for p in path])
            actual = sc._actual_path_certificate(7, label, path)
            self.assertTrue(actual["formal_string_compatible"])
        coverage = oc.coverage_certificate()
        self.assertEqual(coverage["order_seven_coverage_identity"], "648+34+112=794")
        self.assertEqual(coverage["current_formal_chain_count"], 22)
        self.assertFalse(coverage["n_at_least_nine_formulas_extended_to_order_seven"])

    def test_10_official_hash_readonly_rebuild_and_tamper_rejections(self):
        raw_bytes = WITNESS.read_bytes()
        self.assertEqual(len(raw_bytes), BYTES)
        self.assertEqual(hashlib.sha256(raw_bytes).hexdigest(), HASH)
        summary = oc.verify_witness(WITNESS)
        self.assertEqual(summary["exact_frozen_fourth_layer_minimum"], 55)
        original = json.loads(raw_bytes)
        tampered = []
        value = copy.deepcopy(original)
        value["summary"]["exact_frozen_fourth_layer_minimum"] = 81
        tampered.append(value)
        value = copy.deepcopy(original)
        value["joint_optimality"]["expanded_state_count"] = 10697
        tampered.append(value)
        value = copy.deepcopy(original)
        value["transport"]["paths"]["[3, 1]"]["actions"][0] = 2
        tampered.append(value)
        value = copy.deepcopy(original)
        value["attainment"]["new_chain_modifications"]["[2, 1, 1]"] = 10
        tampered.append(value)
        value = copy.deepcopy(original)
        value["coverage"]["current_covered_vertex_count"] = 682
        tampered.append(value)
        value = copy.deepcopy(original)
        value["pairwise_disjointness"]["pairs"][2]["signature_collision_sizes"] = []
        tampered.append(value)
        with tempfile.TemporaryDirectory() as directory:
            for i, value in enumerate(tampered):
                path = Path(directory)/f"bad{i}.json"
                path.write_text(packed(value))
                with self.assertRaises(Exception):
                    oc.verify_witness(path)

    def test_11_invalid_inputs_ast_target_isolation_cli_and_overwrite(self):
        tree = ast.parse(MODULE.read_text())
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        source = MODULE.read_text()
        self.assertNotIn("data/polynomials", source)
        self.assertNotIn("subprocess", source)
        with self.assertRaises(Exception):
            oc._apply(ENTRIES[C], (20,))
        env = dict(os.environ, PYTHONPATH=str(ROOT/"src"))
        optimized = subprocess.run([sys.executable, "-O", str(MODULE),
                                    "--verify", str(WITNESS)], env=env,
                                   capture_output=True, text=True)
        self.assertNotEqual(optimized.returncode, 0)
        self.assertIn("optimized mode is refused", optimized.stderr)
        verified = subprocess.run([sys.executable, str(MODULE),
                                   "--verify", str(WITNESS)], env=env,
                                  capture_output=True, text=True)
        self.assertEqual(verified.returncode, 0, verified.stderr)
        self.assertEqual(json.loads(verified.stdout)["current_formal_chain_count"], 22)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)/"new.json"
            first = subprocess.run([sys.executable, str(MODULE),
                                    "--output", str(output)], env=env,
                                   capture_output=True, text=True)
            self.assertEqual(first.returncode, 0, first.stderr)
            self.assertEqual(hashlib.sha256(output.read_bytes()).hexdigest(), HASH)
            second = subprocess.run([sys.executable, str(MODULE),
                                     "--output", str(output)], env=env,
                                    capture_output=True, text=True)
            self.assertNotEqual(second.returncode, 0)
            self.assertIn("refusing to overwrite", second.stderr)

    def test_12_official_witness_deterministic_bytes_and_summary(self):
        rebuilt = oc.build_analysis()
        self.assertEqual(packed(rebuilt).encode(), WITNESS.read_bytes())
        self.assertFalse(rebuilt["metadata"]["construction_reads_target_coefficients"])
        self.assertFalse(rebuilt["metadata"]["solver_used_by_build_or_verify"])
        self.assertTrue(rebuilt["generation"]["finite_layered_search_used_by_formal_proof"])
        self.assertTrue(rebuilt["metadata"]["order_seven_joint_stable_chains_constructed"])
        self.assertFalse(rebuilt["metadata"]["other_orders_claimed"])
        self.assertFalse(rebuilt["metadata"]["original_problem_solved"])
        self.assertEqual(rebuilt["summary"]["previous_lower_bound"], 50)
        self.assertEqual(rebuilt["summary"]["exact_frozen_fourth_layer_minimum"], 55)
        self.assertTrue(rebuilt["summary"]["all_low_order_joint_completions_now_resolved"])
        self.assertFalse(rebuilt["summary"]["n_at_least_nine_formulas_extended_to_order_seven"])


if __name__ == "__main__":
    unittest.main()
