#!/usr/bin/env python3
"""Independent focused tests for Round 86; no target coefficients or solvers."""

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
from typeb.rowmotion import fourth_layer_order_eight_completion as oc
from typeb.rowmotion import fourth_layer_stable_completion as sc
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/fourth-layer-order-eight-completion.json"
MODULE = ROOT / "src/typeb/rowmotion/fourth_layer_order_eight_completion.py"
HASH = "d42a95fdb93bede725cf533ceba36e3712df6a3096d3f5b31ce4f8926d09f3de"
BYTES = 10753
C, A, Z = LABELS = ((3, 1), (2, 2), (2, 1, 1))
N = 64
C_SUFFIX = [1, 1, 1, 1, 2, 2, 2, 3]
A_SUFFIX = [1, 1, 1, 2, 2, 2, 3, 3, 4]
Z_CONTINUATION = [4, 5, 1, 1, 1, 1, 2, 2, 2, 3, 3, 6]
Z_BRANCH = (11, 10, 9, 7, 6, 4, 2, 1)
C_ORDER_EIGHT = [2, 2, 4, 2, 2, 3, 3, 4, 3, 5, 4, 3, 4, 5, 4, 6, 5,
                 5, 3, 3, 6, 7, 4, 3, 5, 6, 6, 4, 5, 4, 6, 7, 8, 5]
A_ORDER_EIGHT = [2, 2, 3, 3, 3, 3, 3, 4, 3, 3, 2, 4, 5, 3, 4, 4, 4,
                 5, 4, 5, 4, 6, 5, 4, 6, 7, 5, 6, 7, 5, 5, 6, 7, 1]
Z_ORDER_EIGHT = [3, 4, 2, 2, 2, 2, 5, 3, 3, 3, 4, 4, 4, 3, 4, 5, 5,
                 5, 6, 6, 6, 2, 7, 5, 6, 7, 8, 3, 3, 4, 5, 6, 7, 4]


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


def independent_old_prefixes():
    early = cp.cs.continuation_paths(8)
    starts = {C: (11, 6, 2), A: (11, 7, 1), Z: (11, 5, 2, 1)}
    words = {C: C_ORDER_EIGHT, A: A_ORDER_EIGHT, Z: Z_ORDER_EIGHT}
    result = {}
    for label in LABELS:
        suffix = [starts[label]]
        for action in words[label]:
            suffix.append(act(8, suffix[-1], action))
        result[label] = tuple(early[label]) + tuple(suffix[1:])
    return result


def independent_chains():
    old = independent_old_prefixes()
    result = {}
    for label, suffix in ((C, C_SUFFIX), (A, A_SUFFIX)):
        path = list(old[label])
        for action in suffix:
            path.append(act(8, path[-1], action))
        result[label] = tuple(path)
    initial = [p for p in old[Z] if sum(p) <= 50]
    if initial[-1] != Z_BRANCH:
        raise ValueError("wrong independent Z branch")
    for action in Z_CONTINUATION:
        initial.append(act(8, initial[-1], action))
    result[Z] = tuple(initial)
    return result


def signature(p):
    return p[::2], p[-1]


def packed(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


class Round86Tests(unittest.TestCase):
    def test_01_scope_parameters_and_segmented_count_formulas(self):
        par = oc.parameters()
        self.assertEqual((par["n"], par["N"], par["prefix_end_size"]), (8, 64, 53))
        self.assertEqual((par["C_length"], par["A_Z_length"]), (51, 53))
        self.assertEqual(par["new_chain_vertex_count"], 157)
        self.assertEqual(par["new_chain_modification_total"], 39)
        self.assertEqual(par["round_83_frozen_lower_bound"], 54)
        self.assertEqual(par["frozen_fourth_layer_exact_minimum"], 55)
        self.assertEqual((par["old_formal_chain_count"], par["current_formal_chain_count"]),
                         (21, 24))
        self.assertEqual((par["old_covered_vertex_count"],
                          par["current_covered_vertex_count"]), (1033, 1190))
        self.assertFalse(par["coverage_formula_extended_to_order_eight"])
        self.assertFalse(par["chain_count_formula_extended_to_order_eight"])
        self.assertFalse(par["order_seven_claimed"])
        self.assertFalse(par["general_B_4_plus_exactness_claimed"])
        coverage = oc.coverage_certificate()
        self.assertEqual(coverage["order_eight_coverage_identity"],
                         "939+49+45+157=1190")
        self.assertEqual(coverage["old_n_at_least_nine_formula_substitution_rejected"], 1090)
        self.assertEqual(coverage["new_n_at_least_nine_formula_substitution_rejected"], 1247)
        self.assertNotEqual(1190, 2*8**3+6*8**2-17*8-25)

    def test_02_independent_C_A_prefixes_and_suffixes(self):
        independent = independent_old_prefixes()
        official = cp.complete_prefixes(8)
        for label in [C, A]:
            self.assertEqual(independent[label], official[label])
            self.assertEqual(sum(defect(8, p) != 4 for p in independent[label]), 6)
            path = list(independent[label])
            for action in C_SUFFIX if label == C else A_SUFFIX:
                path.append(act(8, path[-1], action))
            self.assertEqual(tuple(path), independent_chains()[label])
            self.assertEqual(tuple(path), oc.stable_chains()[label])
            self.assertEqual(len(path), 51 if label == C else 53)
            self.assertEqual(sum(path[-1]), 61 if label == C else 62)
        # Four initial action-1 steps would illegally produce first row 16.
        with self.assertRaises(ValueError):
            path = list(independent[A])
            for action in [1, 1, 1, 1]:
                path.append(act(8, path[-1], action))

    def test_03_independent_Z_continuation_and_defects(self):
        old = independent_old_prefixes()[Z]
        initial = [p for p in old if sum(p) <= 50]
        self.assertEqual(initial[-1], Z_BRANCH)
        self.assertTrue(all(defect(8, p) == 4 for p in initial))
        continuation = [Z_BRANCH]
        for action in Z_CONTINUATION:
            continuation.append(act(8, continuation[-1], action))
        self.assertEqual([sum(p) for p in continuation], list(range(50, 63)))
        self.assertEqual([defect(8, p) for p in continuation],
                         [4, 4, 4, 3, 2, 1] + [0]*7)
        self.assertEqual(continuation[-1], (15, 13, 11, 8, 7, 5, 2, 1))
        self.assertEqual(list(oc.Z_CONTINUATION_ACTIONS), Z_CONTINUATION)
        self.assertEqual(oc.complete_prefixes()[Z][-1], continuation[3])
        self.assertEqual(oc.stable_chains()[Z], tuple(initial)+tuple(continuation[1:]))
        self.assertEqual(sum(defect(8, p) != 4 for p in continuation), 10)

    def test_04_formal_strings_endpoints_and_modification_accounts(self):
        paths = independent_chains()
        for label, path in paths.items():
            formal = sp.stable_string_parameters(8, label)
            self.assertEqual((sum(path[0]), sum(path[-1]), len(path)),
                             (formal["entry_size"], formal["end_size"], formal["L"]))
            self.assertEqual([sum(p) for p in path],
                             list(range(sum(path[0]), sum(path[-1])+1)))
            terms = [[N-sum(p), sum(p)-8] for p in path]
            expected = [[N-sum(path[0])-k, sum(path[0])-8+k]
                        for k in range(len(path))]
            self.assertEqual(terms, expected)
            self.assertEqual(sum(defect(8, p) != 4 for p in path),
                             {C: 14, A: 15, Z: 10}[label])
        self.assertEqual(sum(len(path) for path in paths.values()), 157)
        prefix = oc.complete_prefixes()
        suffix = oc.stable_suffixes()
        for label in LABELS:
            prefix_cost = sum(defect(8, p) != 4 for p in prefix[label])
            suffix_cost = sum(defect(8, p) != 4 for p in suffix[label][1:])
            total = sum(defect(8, p) != 4 for p in paths[label])
            self.assertEqual(total, prefix_cost+suffix_cost)
        self.assertEqual(oc.transport_certificate()["z_charged_vertex_count"], 10)

    def test_05_terminal_census_and_two_frozen_successors(self):
        extreme = cp.extremal_four(8)
        terminals = {}
        for row in range(5, 9):
            p = list(extreme); p[row-1] -= 1
            terminals[row] = tuple(x for x in p if x)
            self.assertEqual(sum(terminals[row]), 53)
            self.assertEqual(defect(8, terminals[row]), 4)
        frozen = set(oc._frozen_family())
        self.assertEqual([r for r in range(5, 9) if terminals[r] not in frozen], [5, 7])
        self.assertIn(terminals[6], op.one_part_chain(8, 4))
        self.assertIn(terminals[8], tri.canonical_chain(8, 4))
        dead = terminals[5]
        outgoing = []
        for action in range(1, len(dead)+2):
            try:
                child = act(8, dead, action)
            except ValueError:
                continue
            outgoing.append((action, child))
        self.assertEqual(outgoing, [(1, (12, 10, 9, 8, 6, 5, 3, 1)),
                                    (5, extreme)])
        self.assertIn(outgoing[0][1], third.third_layer_chain(8, (3,)))
        self.assertIn(outgoing[1][1], tri.canonical_chain(8, 4))
        cert = oc.terminal_barrier_certificate()
        self.assertEqual(cert["unfrozen_legal_successor_count"], 0)
        self.assertTrue(cert["equality_forces_use_of_dead_terminal"])
        self.assertFalse(cert["other_prefixes_or_frozen_rearrangements_excluded"])

    def test_06_round_83_equality_exclusion_and_exact_value_55(self):
        old = cp.lower_bound_certificate(8)
        self.assertEqual((old["round_82_truncated_minimum"],
                          old["terminal_correction"],
                          old["complete_prefix_lower_bound"]), (11, 1, 12))
        self.assertEqual(old["frozen_fourth_layer_lower_bound"], 54)
        # Three paths and two unfrozen defect-four terminals force U>=1.
        # Equality 42+P=54 gives P=12; P>=T+U then forces T=11,U=1.
        self.assertGreaterEqual(3-2, 1)
        self.assertEqual(54-42, 12)
        self.assertEqual(54-42-old["round_82_truncated_minimum"], 1)
        barrier = oc.terminal_barrier_certificate()
        self.assertTrue(barrier["three_disjoint_paths_require_charged_terminal"])
        self.assertTrue(barrier["equality_total_54_forces_P_12_T_11_and_U_1"])
        self.assertTrue(barrier["round_83_value_54_excluded_for_complete_stable_chains"])
        attainment = oc.exact_minimum_certificate()
        self.assertEqual(attainment["new_chain_modifications"],
                         {"[3, 1]": 14, "[2, 2]": 15, "[2, 1, 1]": 10})
        self.assertEqual(attainment["old_hook_modifications"], 9)
        self.assertEqual(attainment["one_part_four_modifications"], 7)
        self.assertEqual(attainment["total_modifications"], 55)
        self.assertEqual(attainment["terminal_dead_end_strengthened_lower_bound"], 55)
        self.assertEqual(attainment["gap_over_B_4_plus"], 12)
        self.assertFalse(attainment["general_B_4_plus_sharpness_or_nonsharpness_claimed"])

    def test_07_complete_frozen_family_direct_avoidance(self):
        paths = independent_chains()
        frozen = set(oc._frozen_family())
        self.assertEqual(len(frozen), 709)
        for label, path in paths.items():
            self.assertTrue(all(fitted(8, p) for p in path))
            self.assertFalse(set(path) & frozen, label)
        cert = oc.frozen_avoidance_certificate()
        self.assertTrue(cert["all_three_avoid_complete_frozen_family"])
        self.assertEqual(sum(row["vertices_checked"] for row in cert["paths"].values()), 157)

    def test_08_direct_disjointness_and_signature_collision_exceptions(self):
        paths = independent_chains()
        expected_common = []
        expected_signature_sizes = [[46, 47], [31, 32, 38, 57, 58, 59], []]
        observed_signature_sizes = []
        for left, right in itertools.combinations(LABELS, 2):
            self.assertFalse(set(paths[left]) & set(paths[right]))
            by_left = {sum(p): p for p in paths[left]}
            by_right = {sum(p): p for p in paths[right]}
            common = sorted(set(by_left) & set(by_right))
            expected_common.append(len(common))
            collisions = [size for size in common
                          if signature(by_left[size]) == signature(by_right[size])]
            observed_signature_sizes.append(collisions)
            for size in collisions:
                self.assertNotEqual(by_left[size], by_right[size])
        self.assertEqual(expected_common, [51, 51, 53])
        self.assertEqual(observed_signature_sizes, expected_signature_sizes)
        cert = oc.pairwise_disjointness_certificate()
        self.assertTrue(cert["pairwise_complete_chains_disjoint"])
        self.assertTrue(cert["proof_uses_direct_complete_vertex_comparison"])
        self.assertTrue(cert["signature_alone_does_not_prove_order_eight_disjointness"])

    def test_09_actual_path_covers_saturation_areas_and_witness_digest(self):
        paths = independent_chains()
        for label, path in paths.items():
            words = [gsp.path_from_partition(8, p) for p in path]
            for parent, child, pw, cw in zip(path, path[1:], words, words[1:]):
                self.assertIn(pw, research.local_covers(cw))
                before, after = research.path_cells(pw), research.path_cells(cw)
                self.assertTrue(after < before)
                self.assertEqual(len(before-after), 1)
                self.assertEqual(sum(parent)+1, sum(child))
            self.assertEqual([research.area(w) for w in words], [N-sum(p) for p in path])
            actual = sc._actual_path_certificate(8, label, path)
            self.assertEqual(actual["actual_path_edges_checked"], len(path)-1)
            self.assertTrue(actual["formal_string_compatible"])
        transport = oc.transport_certificate()
        self.assertTrue(transport["all_actual_paths_checked"])
        self.assertEqual(sum(row["actual_path"]["actual_areas_checked"]
                             for row in transport["paths"].values()), 157)

    def test_10_official_hash_readonly_rebuild_and_tamper_rejections(self):
        raw_bytes = WITNESS.read_bytes()
        self.assertEqual(len(raw_bytes), BYTES)
        self.assertEqual(hashlib.sha256(raw_bytes).hexdigest(), HASH)
        summary = oc.verify_witness(WITNESS)
        self.assertEqual(summary["exact_frozen_fourth_layer_minimum"], 55)
        original = json.loads(raw_bytes)
        tampered = []
        value = copy.deepcopy(original)
        value["summary"]["exact_frozen_fourth_layer_minimum"] = 54
        tampered.append(value)
        value = copy.deepcopy(original)
        value["terminal_barrier"]["unfrozen_legal_successor_count"] = 1
        tampered.append(value)
        value = copy.deepcopy(original)
        value["transport"]["z_continuation_actions"][0] = 3
        tampered.append(value)
        value = copy.deepcopy(original)
        value["attainment"]["new_chain_modifications"]["[2, 1, 1]"] = 9
        tampered.append(value)
        value = copy.deepcopy(original)
        value["coverage"]["current_covered_vertex_count"] = 1247
        tampered.append(value)
        value = copy.deepcopy(original)
        value["pairwise_disjointness"]["pairs"][0]["signature_collision_sizes"] = []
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
        self.assertEqual(json.loads(verified.stdout)["current_formal_chain_count"], 24)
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
        self.assertFalse(rebuilt["generation"]["finite_layered_search_used_by_formal_proof"])
        self.assertTrue(rebuilt["metadata"]["order_eight_joint_stable_chains_constructed"])
        self.assertFalse(rebuilt["metadata"]["order_seven_joint_completion_claimed"])
        self.assertFalse(rebuilt["metadata"]["original_problem_solved"])
        self.assertEqual(rebuilt["summary"]["previous_lower_bound"], 54)
        self.assertEqual(rebuilt["summary"]["exact_frozen_fourth_layer_minimum"], 55)
        self.assertFalse(rebuilt["summary"]["n_at_least_nine_formulas_extended_to_order_eight"])


if __name__ == "__main__":
    unittest.main()
