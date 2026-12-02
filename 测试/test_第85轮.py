#!/usr/bin/env python3
"""Independent focused tests for Round 85; no target coefficients or solvers."""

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

from typeb.core import research
from typeb.rowmotion import fourth_layer_complete_prefix as cp
from typeb.rowmotion import fourth_layer_order_nine_completion as oc
from typeb.rowmotion import fourth_layer_stable_completion as sc
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/fourth-layer-order-nine-completion.json"
MODULE = ROOT / "src/typeb/rowmotion/fourth_layer_order_nine_completion.py"
HASH = "6adedeeb1d63e09409dc2a297a42cb868ef93de297b2de61c45633df5be04ce6"
BYTES = 10760
C, A, Z = LABELS = ((3, 1), (2, 2), (2, 1, 1))
N = 81
CA_SUFFIX = {C: [1, 1, 1, 1, 2, 2, 2, 3],
             A: [1, 1, 1, 1, 2, 2, 2, 3, 3]}
Z_CONTINUATION = [5, 8, 8, 8, 1, 1, 1, 2, 2, 2, 3, 3, 6, 9]
Z_BRANCH = (13, 12, 11, 10, 8, 6, 5)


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


def rep(a, k):
    return [a]*k


def independent_A(n):
    result = (rep(2, 2*n-14) + rep(3, 2*n-9) + [4, 2] +
              rep(4, 2*n-10) + [5, 3] + rep(5, 2*n-11) +
              [6, 4] + rep(6, 2*n-12) + rep(7, 2*n-14) +
              [8, 5] + rep(8, 2*n-16))
    for j in range(9, n+1):
        result += rep(j, 2*n+1-2*j)
    return result


def independent_C(n):
    result = [4, 3, 4, 5, 3, 4, 5, 3, 4, 5]
    for j in range(6, n-1):
        result += [2, j, j] + list(range(3, j+1))
    j = n-1
    result += [2, j, 3, j] + list(range(4, j))
    final = [2, 3, n, 4, 5, 6] + [2, 7, 3, 4, 5, 6] + [2, 3, 4, 5]
    self_nine = [9] + list(range(2, 8)) + final
    if n == 9:
        result += final
    elif n == 10:
        result += self_nine
    else:
        raise ValueError("this independent word is needed only at n=9")
    return result


def independent_old_Z(n):
    result = ([3, 3] + rep(2, 2*n-11) + rep(3, 2*n-13) +
              rep(4, 2*n-11) + [5, 3, 3] + rep(5, 2*n-12) +
              [6, 4, 4] + rep(6, 2*n-13) + [7, 5] +
              rep(7, 2*n-14) + [6] + rep(8, 2*n-15))
    for j in range(9, n+1):
        result += rep(j, 2*n+1-2*j)
    return result


def independent_old_prefixes():
    early = cp.cs.continuation_paths(9)
    starts = {C: (13, 6, 2), A: (13, 7, 1), Z: (13, 5, 2, 1)}
    words = {C: independent_C(9), A: independent_A(9), Z: independent_old_Z(9)}
    result = {}
    for label in LABELS:
        suffix = [starts[label]]
        for action in words[label]:
            suffix.append(act(9, suffix[-1], action))
        result[label] = tuple(early[label]) + tuple(suffix[1:])
    return result


def independent_chains():
    old = independent_old_prefixes()
    result = {}
    for label in [C, A]:
        path = list(old[label])
        for action in CA_SUFFIX[label]:
            path.append(act(9, path[-1], action))
        result[label] = tuple(path)
    initial = [p for p in old[Z] if sum(p) <= 65]
    assert initial[-1] == Z_BRANCH
    for action in Z_CONTINUATION:
        initial.append(act(9, initial[-1], action))
    result[Z] = tuple(initial)
    return result


def signature(p):
    return p[::2], p[-1]


def packed(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


class Round85Tests(unittest.TestCase):
    def test_01_scope_parameters_and_unified_formulas(self):
        par = oc.parameters()
        self.assertEqual((par["n"], par["N"], par["prefix_end_size"]), (9, 81, 70))
        self.assertEqual((par["C_length"], par["A_Z_length"]), (68, 70))
        self.assertEqual(par["new_chain_vertex_count"], 208)
        self.assertEqual(par["new_chain_modification_total"], 42)
        self.assertEqual(par["round_83_frozen_lower_bound"], 57)
        self.assertEqual(par["frozen_fourth_layer_exact_minimum"], 58)
        self.assertEqual(par["current_formal_chain_count"], 27)
        self.assertEqual(par["current_covered_vertex_count"], 1766)
        self.assertEqual(27, 2*9+9)
        self.assertEqual(1766, 2*9**3+6*9**2-17*9-25)
        self.assertTrue(par["unified_formula_from_order_nine"])
        self.assertFalse(par["orders_seven_eight_claimed"])
        self.assertFalse(par["general_B_4_plus_exactness_claimed"])

    def test_02_independent_C_A_prefixes_and_suffixes(self):
        independent = independent_old_prefixes()
        official = cp.complete_prefixes(9)
        for label in [C, A]:
            self.assertEqual(independent[label], official[label])
            self.assertEqual(sum(defect(9, p) != 4 for p in independent[label]),
                             8 if label == C else 7)
            path = list(independent[label])
            for action in CA_SUFFIX[label]:
                path.append(act(9, path[-1], action))
            self.assertEqual(tuple(path), independent_chains()[label])
            self.assertEqual(tuple(path), oc.stable_chains()[label])
            self.assertEqual(len(path), 68 if label == C else 70)
            self.assertEqual(sum(path[-1]), 78 if label == C else 79)

    def test_03_independent_Z_continuation_and_defects(self):
        old = independent_old_prefixes()[Z]
        initial = [p for p in old if sum(p) <= 65]
        self.assertEqual(initial[-1], Z_BRANCH)
        self.assertTrue(all(defect(9, p) == 4 for p in initial))
        continuation = [Z_BRANCH]
        for action in Z_CONTINUATION:
            continuation.append(act(9, continuation[-1], action))
        self.assertEqual([sum(p) for p in continuation], list(range(65, 80)))
        self.assertEqual([defect(9, p) for p in continuation],
                         [4, 4, 4, 4, 4, 3, 2] + [1]*8)
        self.assertEqual(continuation[-1], (16, 15, 13, 10, 9, 7, 5, 3, 1))
        self.assertEqual(list(oc.Z_CONTINUATION_ACTIONS), Z_CONTINUATION)
        self.assertEqual(oc.complete_prefixes()[Z][-1], continuation[5])
        self.assertEqual(oc.stable_chains()[Z], tuple(initial)+tuple(continuation[1:]))
        self.assertEqual(sum(defect(9, p) != 4 for p in continuation), 10)

    def test_04_formal_strings_endpoints_and_modification_accounts(self):
        paths = independent_chains()
        for label, path in paths.items():
            formal = sp.stable_string_parameters(9, label)
            self.assertEqual((sum(path[0]), sum(path[-1]), len(path)),
                             (formal["entry_size"], formal["end_size"], formal["L"]))
            self.assertEqual([sum(p) for p in path],
                             list(range(sum(path[0]), sum(path[-1])+1)))
            terms = [[N-sum(p), sum(p)-8] for p in path]
            expected = [[N-sum(path[0])-k, sum(path[0])-8+k]
                        for k in range(len(path))]
            self.assertEqual(terms, expected)
            self.assertEqual(sum(defect(9, p) != 4 for p in path),
                             {C: 16, A: 16, Z: 10}[label])
        self.assertEqual(sum(len(path) for path in paths.values()), 208)
        prefix = oc.complete_prefixes()
        suffix = oc.stable_suffixes()
        for label in LABELS:
            prefix_cost = sum(defect(9, p) != 4 for p in prefix[label])
            suffix_cost = sum(defect(9, p) != 4 for p in suffix[label][1:])
            total = sum(defect(9, p) != 4 for p in paths[label])
            self.assertEqual(total, prefix_cost+suffix_cost)
        self.assertEqual(oc.transport_certificate()["z_charged_vertex_count"], 10)

    def test_05_terminal_census_and_two_frozen_successors(self):
        extreme = cp.extremal_four(9)
        terminals = {}
        for row in range(5, 10):
            p = list(extreme); p[row-1] -= 1
            terminals[row] = tuple(x for x in p if x)
            self.assertEqual(sum(terminals[row]), 70)
            self.assertEqual(defect(9, terminals[row]), 4)
        frozen = set(oc._frozen_family())
        self.assertEqual([r for r in range(5, 10) if terminals[r] not in frozen], [5, 7, 8])
        dead = terminals[5]
        outgoing = []
        for action in range(1, len(dead)+2):
            try:
                child = act(9, dead, action)
            except ValueError:
                continue
            outgoing.append((action, child))
        self.assertEqual(outgoing, [(1, (14, 12, 11, 10, 8, 7, 5, 3, 1)),
                                    (5, extreme)])
        self.assertIn(outgoing[0][1], third.third_layer_chain(9, (3,)))
        self.assertIn(outgoing[1][1], tri.canonical_chain(9, 4))
        cert = oc.terminal_barrier_certificate()
        self.assertEqual(cert["unfrozen_legal_successor_count"], 0)
        self.assertTrue(cert["equality_forces_use_of_dead_terminal"])
        self.assertFalse(cert["other_prefixes_or_frozen_rearrangements_excluded"])

    def test_06_round_83_equality_exclusion_and_exact_value_58(self):
        old = cp.lower_bound_certificate(9)
        self.assertEqual((old["round_82_truncated_minimum"],
                          old["terminal_correction"],
                          old["complete_prefix_lower_bound"]), (15, 0, 15))
        self.assertEqual(old["frozen_fourth_layer_lower_bound"], 57)
        # Equality 42+P=57 forces P=15, hence zero terminal correction.  Three
        # disjoint paths must use all three available terminals, including e5.
        self.assertEqual(57-42-old["round_82_truncated_minimum"], 0)
        barrier = oc.terminal_barrier_certificate()
        self.assertTrue(barrier["round_83_value_57_excluded_for_complete_stable_chains"])
        attainment = oc.exact_minimum_certificate()
        self.assertEqual(attainment["new_chain_modifications"],
                         {"[3, 1]": 16, "[2, 2]": 16, "[2, 1, 1]": 10})
        self.assertEqual(attainment["old_hook_modifications"], 9)
        self.assertEqual(attainment["one_part_four_modifications"], 7)
        self.assertEqual(attainment["total_modifications"], 58)
        self.assertEqual(attainment["terminal_dead_end_strengthened_lower_bound"], 58)
        self.assertEqual(attainment["gap_over_B_4_plus"], 16)
        self.assertFalse(attainment["general_B_4_plus_sharpness_or_nonsharpness_claimed"])

    def test_07_complete_frozen_family_direct_avoidance(self):
        paths = independent_chains()
        frozen = set(oc._frozen_family())
        self.assertEqual(len(frozen), 1052)
        for label, path in paths.items():
            self.assertTrue(all(fitted(9, p) for p in path))
            self.assertFalse(set(path) & frozen, label)
        cert = oc.frozen_avoidance_certificate()
        self.assertTrue(cert["all_three_avoid_complete_frozen_family"])
        self.assertEqual(sum(row["vertices_checked"] for row in cert["paths"].values()), 208)

    def test_08_pairwise_disjointness_and_full_signatures(self):
        paths = independent_chains()
        expected_common = []
        for left, right in itertools.combinations(LABELS, 2):
            self.assertFalse(set(paths[left]) & set(paths[right]))
            by_left = {sum(p): p for p in paths[left]}
            by_right = {sum(p): p for p in paths[right]}
            common = sorted(set(by_left) & set(by_right))
            expected_common.append(len(common))
            for size in common:
                self.assertNotEqual(signature(by_left[size]), signature(by_right[size]))
        self.assertEqual(expected_common, [68, 68, 70])
        cert = oc.pairwise_disjointness_certificate()
        self.assertTrue(cert["pairwise_complete_chains_disjoint"])
        self.assertTrue(cert["full_odd_position_rows_and_last_row_checked"])

    def test_09_actual_path_covers_saturation_areas_and_witness_digest(self):
        paths = independent_chains()
        for label, path in paths.items():
            words = [gsp.path_from_partition(9, p) for p in path]
            for parent, child, pw, cw in zip(path, path[1:], words, words[1:]):
                self.assertIn(pw, research.local_covers(cw))
                before, after = research.path_cells(pw), research.path_cells(cw)
                self.assertTrue(after < before)
                self.assertEqual(len(before-after), 1)
                self.assertEqual(sum(parent)+1, sum(child))
            self.assertEqual([research.area(w) for w in words], [N-sum(p) for p in path])
            actual = sc._actual_path_certificate(9, label, path)
            self.assertEqual(actual["actual_path_edges_checked"], len(path)-1)
            self.assertTrue(actual["formal_string_compatible"])
        transport = oc.transport_certificate()
        self.assertTrue(transport["all_actual_paths_checked"])
        self.assertEqual(sum(row["actual_path"]["actual_areas_checked"]
                             for row in transport["paths"].values()), 208)

    def test_10_official_hash_readonly_rebuild_and_tamper_rejections(self):
        raw_bytes = WITNESS.read_bytes()
        self.assertEqual(len(raw_bytes), BYTES)
        self.assertEqual(hashlib.sha256(raw_bytes).hexdigest(), HASH)
        summary = oc.verify_witness(WITNESS)
        self.assertEqual(summary["exact_frozen_fourth_layer_minimum"], 58)
        original = json.loads(raw_bytes)
        tampered = []
        value = copy.deepcopy(original)
        value["summary"]["exact_frozen_fourth_layer_minimum"] = 57
        tampered.append(value)
        value = copy.deepcopy(original)
        value["terminal_barrier"]["unfrozen_legal_successor_count"] = 1
        tampered.append(value)
        value = copy.deepcopy(original)
        value["transport"]["z_continuation_actions"][0] = 4
        tampered.append(value)
        value = copy.deepcopy(original)
        value["attainment"]["new_chain_modifications"]["[2, 1, 1]"] = 9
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
            oc._apply(Z_BRANCH, (2,))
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
        self.assertEqual(json.loads(verified.stdout)["current_formal_chain_count"], 27)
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
        self.assertTrue(rebuilt["metadata"]["order_nine_joint_stable_chains_constructed"])
        self.assertFalse(rebuilt["metadata"]["orders_seven_eight_joint_completion_claimed"])
        self.assertFalse(rebuilt["metadata"]["original_problem_solved"])
        self.assertEqual(rebuilt["summary"]["previous_lower_bound"], 57)
        self.assertEqual(rebuilt["summary"]["exact_frozen_fourth_layer_minimum"], 58)
        self.assertTrue(rebuilt["summary"]["formulas_now_unified_for_n_at_least_nine"])


if __name__ == "__main__":
    unittest.main()
