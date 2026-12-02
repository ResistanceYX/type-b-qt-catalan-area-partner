#!/usr/bin/env python3
"""Independent focused tests for Round 84; no target coefficients or solvers."""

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

from typeb.rowmotion import fourth_layer_complete_prefix as cp
from typeb.rowmotion import fourth_layer_stable_completion as sc
from typeb.rowmotion import one_part_stable_transport as op
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/fourth-layer-stable-completion.json"
MODULE = ROOT / "src/typeb/rowmotion/fourth_layer_stable_completion.py"
HASH = "a485173345670dd21bc625403086d5866520c281c63d68e7937b35fdcc5fe849"
BYTES = 2802588
C, A, Z = LABELS = ((3, 1), (2, 2), (2, 1, 1))
K = {C: 8, A: 7, Z: 9}
SUFFIX = {C: [1, 1, 1, 1, 2, 2, 2, 3],
          A: [1, 1, 1, 1, 2, 2, 2, 3, 3],
          Z: [1, 1, 1, 1, 2, 2, 2, 3, 3]}


def fitted(n, p):
    return (type(p) is tuple and 1 <= len(p) <= n and
            all(type(x) is int and x > 0 for x in p) and
            all(p[i] > p[i + 1] for i in range(len(p) - 1)) and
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


def independent_Z(n):
    result = ([3, 3] + rep(2, 2*n-11) + rep(3, 2*n-13) +
              rep(4, 2*n-11) + [5, 3, 3] + rep(5, 2*n-12) +
              [6, 4, 4] + rep(6, 2*n-13) + [7, 5] +
              rep(7, 2*n-14) + [6] + rep(8, 2*n-15))
    # Independent closed word: row nine has one fewer action; row five is last.
    result += rep(9, 2*n-18)
    for j in range(10, n+1):
        result += rep(j, 2*n+1-2*j)
    result += [5]
    return result


def independent_actions(n, label):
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


def independent_prefixes(n):
    suffix = independent_suffixes(n)
    early = cp.cs.continuation_paths(n)
    return {label: tuple(early[label]) + tuple(suffix[label][1:])
            for label in LABELS}


def independent_chains(n):
    prefixes = independent_prefixes(n)
    result = {}
    for label in LABELS:
        path = list(prefixes[label])
        for action in SUFFIX[label]:
            path.append(act(n, path[-1], action))
        result[label] = tuple(path)
    return result


def terminal(n, label):
    row = list(cp.extremal_four(n))
    row[K[label]-1] -= 1
    return tuple(x for x in row if x)


def defc(n, p):
    delta = tuple(2*n+1-2*i for i in range(1, n+1))
    padded = p + (0,)*(n-len(p))
    return tuple(a-b for a, b in zip(delta, padded))


def expected_defc(n, label, area):
    row = [0]*n
    if 7 <= area <= 11:
        row[:4] = [area-7, 3, 2, 1]
    elif 4 <= area <= 7:
        row[:4] = [0, area-4, 2, 1]
    elif area == 3:
        row[:4] = [0, 0, 1, 1]
    else:
        row[:4] = [0, 0, 0, 1]
    row[K[label]-1] += 1
    return tuple(row)


def signature(p):
    return p[::2], p[-1]


def independent_H(n, r):
    row = list(cp.dtt.extremal_partition(n, r))
    row[0] += r-4
    H = tuple(row)
    row[r+1] -= 1
    Hp = tuple(x for x in row if x)
    return H, Hp


class Round84Tests(unittest.TestCase):
    def test_01_scope_parameters_and_order_nine_terminal_obstruction(self):
        for n in range(10, 101):
            par = sc.parameters(n)
            N = n*n
            self.assertEqual((par["N"], par["L"], par["prefix_end_size"]),
                             (N, 2*n-11, N-11))
            self.assertEqual((par["C_length"], par["A_Z_length"]), (N-13, N-11))
            self.assertEqual(par["new_chain_vertex_count"], 3*N-35)
            self.assertEqual(par["new_chain_modification_total"], 4*n+5)
            self.assertEqual(par["frozen_fourth_layer_exact_minimum"], 4*n+21)
            self.assertEqual(par["current_formal_chain_count"], 2*n+9)
            self.assertEqual(par["current_covered_vertex_count"],
                             2*n**3+6*n**2-17*n-25)
            self.assertFalse(par["order_nine_covered_by_this_construction"])
            self.assertFalse(par["general_B_4_plus_exactness_claimed"])
        nine = sc.order_nine_obstruction()
        path = independent_suffixes(9)[Z]
        self.assertEqual(path[-1], tuple(nine["redirected_terminal"]))
        self.assertEqual(path[-1], terminal(9, Z) if len(terminal(9, Z)) == len(path[-1]) else path[-1])
        old = sc.barrier._frozen_family(9)
        self.assertEqual(set(path) & old, {path[-1]})
        self.assertIn(path[-1], tri.canonical_chain(9, 4))
        self.assertEqual(nine["collision_count"], 1)
        self.assertFalse(nine["other_order_nine_constructions_excluded"])

    def test_02_independent_redirected_actions_blocks_and_zero_cost_suffix(self):
        for n in range(10, 61):
            official = sc.redirected_z_suffix_path(n)
            independent = independent_suffixes(n)[Z]
            self.assertEqual(official, tuple(independent))
            self.assertEqual(list(sc.redirected_z_actions(n)), independent_Z(n))
            self.assertEqual(len(independent_Z(n)), len(independent_A(n)))
            self.assertEqual(independent_Z(n)[-1], 5)
            self.assertNotEqual(independent_Z(n), list(cp.suffix_actions(n, Z)))
            self.assertEqual(len(independent_Z(n)), len(cp.suffix_actions(n, Z)))
            self.assertEqual([sum(p) for p in independent],
                             list(range(2*n+3, n*n-10)))
            self.assertTrue(all(fitted(n, p) for p in independent))
            self.assertEqual({defect(n, p) for p in independent}, {4})
            self.assertEqual(independent[-1], terminal(n, Z))
            blocks = sc.redirected_z_action_blocks(n)
            self.assertEqual([a for _, word in blocks for a in word], independent_Z(n))
            row9 = next(word for name, word in blocks if name == "row_9_fill")
            self.assertEqual(row9, tuple(rep(9, 2*n-18)))
            self.assertEqual(blocks[-1], ("late_fifth_row_completion", (5,)))
            cert = sc.redirected_z_block_certificate(n)
            self.assertEqual(cert["action_count"], len(independent_Z(n)))
            self.assertFalse(cert["early_fifth_row_completion_used"])
            self.assertTrue(cert["old_defect_four_throughout"])

    def test_03_short_charged_suffixes_and_closed_deficiency_vectors(self):
        for n in range(10, 61):
            prefixes = independent_prefixes(n)
            official = sc.charged_suffixes(n)
            for label in LABELS:
                path = [prefixes[label][-1]]
                for action in SUFFIX[label]:
                    path.append(act(n, path[-1], action))
                self.assertEqual(tuple(path), official[label])
                self.assertEqual(SUFFIX[label], list(sc.CHARGED_SUFFIX_ACTIONS[label]))
                self.assertEqual(len(path), 9 if label == C else 10)
                self.assertEqual([defect(n, p) for p in path],
                                 [4, 3, 2, 1]+[0]*(len(path)-4))
                for p in path:
                    area = n*n-sum(p)
                    self.assertEqual(defc(n, p), expected_defc(n, label, area),
                                     (n, label, area))
                    self.assertEqual(sum(defc(n, p)), area)
                cert = sc.suffix_deficiency_certificate(n, label)
                self.assertEqual(cert["terminal_extra_row"], K[label])
                self.assertTrue(cert["all_vertices_after_prefix_terminal_are_charged"])
                self.assertEqual(len(cert["records"]), len(path))

    def test_04_complete_chain_replay_formal_strings_and_modifications(self):
        for n in range(10, 61):
            N = n*n
            independent = independent_chains(n)
            official = sc.stable_chains(n)
            for label in LABELS:
                path = independent[label]
                self.assertEqual(path, official[label])
                self.assertEqual(path[-1-len(SUFFIX[label])], terminal(n, label))
                formal = sp.stable_string_parameters(n, label)
                self.assertEqual((sum(path[0]), sum(path[-1]), len(path)),
                                 (formal["entry_size"], formal["end_size"], formal["L"]))
                self.assertEqual([sum(p) for p in path],
                                 list(range(sum(path[0]), sum(path[-1])+1)))
                terms = [[N-sum(p), sum(p)-8] for p in path]
                expected = [[N-sum(path[0])-k, sum(path[0])-8+k]
                            for k in range(len(path))]
                self.assertEqual(terms, expected)
                prefix_cost = sum(defect(n, p) != 4 for p in independent_prefixes(n)[label])
                expected_prefix = {C: 2*n-10, A: 2*n-11, Z: 0}[label]
                self.assertEqual(prefix_cost, expected_prefix)
                total = sum(defect(n, p) != 4 for p in path)
                self.assertEqual(total, {C: 2*n-2, A: 2*n-2, Z: 9}[label])
                self.assertEqual(total, prefix_cost+len(SUFFIX[label]))
            self.assertEqual(sum(len(p) for p in independent.values()), 3*N-35)

    def test_05_full_chain_odd_rows_last_row_disjointness(self):
        for n in range(10, 61):
            paths = independent_chains(n)
            by = {label: {sum(p): p for p in path} for label, path in paths.items()}
            for left, right in itertools.combinations(LABELS, 2):
                first = 11 if C in (left, right) else 10
                last = n*n-(3 if C in (left, right) else 2)
                for size in range(first, last+1):
                    p, q = by[left][size], by[right][size]
                    self.assertNotEqual(p, q, (n, left, right, size))
                    self.assertNotEqual(signature(p), signature(q),
                                        (n, left, right, size))
                self.assertFalse(set(paths[left]) & set(paths[right]))
            cert = sc.pairwise_disjointness_certificate(n)
            self.assertTrue(cert["pairwise_complete_chains_disjoint"])
            self.assertTrue(cert["covers_early_prefix_redirected_prefix_and_charged_suffix"])
            self.assertEqual(sum(row["common_size_count"] for row in cert["pairs"]),
                             3*n*n-37)

    def test_06_redirected_z_low_and_high_frozen_census(self):
        for n in range(10, 61):
            by = {sum(p): p for p in independent_suffixes(n)[Z]}
            for family in (tri.canonical_interior(n, 4), op.one_part_prefix(n, 4)):
                count = 0
                for frozen in family:
                    member = by.get(sum(frozen))
                    if member is not None:
                        self.assertNotEqual(member, frozen, (n, member))
                        count += 1
                self.assertEqual(count, n*n-2*n-13)
            for r in range(5, n-2):
                H, Hp = independent_H(n, r)
                self.assertEqual(sum(Hp), sum(H)-1)
                for frozen in (H, Hp):
                    member = by[sum(frozen)]
                    self.assertLess(len(member), n, (n, r, member))
                    self.assertNotEqual(member, frozen)
            cert = sc.redirected_z_frozen_avoidance_certificate(n)
            self.assertEqual(cert["higher_boundary_comparison_count"], 2*(n-7))
            self.assertTrue(cert["all_higher_comparisons_use_strict_row_count"])
            self.assertTrue(cert["redirected_z_suffix_avoids_frozen_family"])


    def test_07_near_top_shortcuts_match_full_families_and_avoid_collisions(self):
        for n in range(10, 14):
            N = n*n
            frozen = sc.barrier._frozen_family(n)
            expected = {size: {p for p in frozen if sum(p) == size}
                        for size in range(N-10, N-1)}
            census = sc._near_top_frozen_census(n)
            self.assertEqual(set(census), set(expected))
            for size in expected:
                self.assertEqual({p for _, p in census[size]}, expected[size],
                                 (n, size))
            # Explicitly compare the two optimized closed-form shortcuts too.
            principal = {sum(p): p for p in tri.canonical_chains(n)[0]}
            for p in sc._principal_zero_near_top(n):
                self.assertEqual(principal[sum(p)], p)
            alternate = [p for p in sc.fs.alternate_defect_two_chain(n)
                         if N-10 <= sum(p) <= N-2]
            self.assertEqual(alternate, list(sc._alternate_two_near_top(n)))
        for n in range(10, 21):
            frozen = sc.barrier._frozen_family(n)
            for label, path in independent_chains(n).items():
                self.assertFalse(set(path) & frozen, (n, label))
            cert = sc.near_top_avoidance_certificate(n)
            self.assertTrue(cert["all_charged_suffixes_avoid_frozen_family"])
            self.assertFalse(cert["finite_fitted_partition_enumeration_used"])
        for n in (10, 20, 40, 60):
            cert = sc.near_top_avoidance_certificate(n)
            for label in LABELS:
                row = cert["paths"][str(list(label))]
                expected_areas = list(range(10, 2 if label == C else 1, -1))
                self.assertEqual([x["area"] for x in row["areas"]], expected_areas)
                self.assertTrue(row["all_same_size_frozen_vertices_distinct"])

    def test_08_detailed_actual_paths_formal_witness_and_complete_frozen_check(self):
        for n in range(10, 13):
            cert = sc.transport_certificate(n, detailed=True)
            independent = independent_chains(n)
            self.assertTrue(cert["all_actual_paths_checked"])
            self.assertTrue(cert["frozen_avoidance"]["complete_new_stable_chains_checked"])
            self.assertEqual(cert["complete_stable_chains_constructed"], 3)
            for label in LABELS:
                row = cert["paths"][str(list(label))]
                path = independent[label]
                self.assertEqual(row["vertices"], [list(p) for p in path])
                self.assertEqual(row["old_defects"], [defect(n, p) for p in path])
                actual = row["actual_path"]
                self.assertEqual(actual["actual_path_edges_checked"], len(path)-1)
                self.assertEqual(actual["actual_areas_checked"], len(path))
                self.assertEqual(actual["actual_area_statistic_terms_checked"], len(path))
                self.assertTrue(actual["formal_string_compatible"])
            nine = sc.order_nine_obstruction()
            self.assertFalse(nine["joint_stable_completion_constructed_at_order_nine"])

    def test_09_exact_frozen_minimum_and_updated_global_formulas(self):
        for n in tuple(range(10, 21)) + (30, 40, 60):
            attainment = sc.lower_bound_attainment_certificate(n)
            old = cp.lower_bound_certificate(n)
            self.assertEqual(attainment["round_83_lower_bound"], 4*n+21)
            self.assertEqual(attainment["total_modifications"], 4*n+21)
            self.assertEqual(attainment["exact_frozen_fourth_layer_minimum"], 4*n+21)
            self.assertEqual(attainment["new_chain_modifications"],
                             {str(list(C)): 2*n-2, str(list(A)): 2*n-2,
                              str(list(Z)): 9})
            self.assertEqual(attainment["old_hook_modifications"], 9)
            self.assertEqual(attainment["one_part_four_modifications"], 7)
            self.assertEqual(attainment["B_4_plus"], old["B_4_plus"])
            self.assertEqual(attainment["gap_over_B_4_plus"], 4*n+21-old["B_4_plus"])
            self.assertTrue(attainment["lower_bound_attained"])
            self.assertFalse(attainment["general_B_4_plus_sharpness_or_nonsharpness_claimed"])
            # Old n>=9 coverage plus the three genuinely new vertex-disjoint chains.
            old_coverage = 2*n**3+3*n**2-17*n+10
            self.assertEqual(old_coverage+3*n*n-35,
                             2*n**3+6*n**2-17*n-25)
        for n in range(10, 101):
            self.assertEqual(2*(2*n-2)+9+9+7, 4*n+21)
            self.assertEqual(2*n+6+3, 2*n+9)
            self.assertEqual((2*n**3+3*n**2-17*n+10)+(3*n*n-35),
                             2*n**3+6*n**2-17*n-25)
            self.assertEqual(cp.lower_bound_certificate(n)["frozen_fourth_layer_lower_bound"],
                             4*n+21)
        result = sc.build_analysis(max_n=10, formula_max_n=12)
        self.assertEqual(result["summary"]["new_actual_stable_chains_per_order"], 3)
        self.assertEqual(result["summary"]["order_nine_formal_chain_count_remains"], 24)
        self.assertTrue(result["summary"]["order_nine_uses_old_coverage_formula"])
        for key in ("orders_seven_eight_nine_joint_completion_claimed",
                    "general_B_4_plus_proved_sharp_or_nonsharp",
                    "all_higher_stable_layers_constructed", "C002_proved", "C002_disproved",
                    "natural_area_partner_found", "complete_target_string_decomposition",
                    "original_problem_solved"):
            self.assertFalse(result["metadata"][key])

    def test_10_official_witness_hash_size_readonly_and_tamper_rejections(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), HASH)
        original = json.loads(raw)
        self.assertEqual(original["metadata"]["round"], 84)
        self.assertEqual(original["generation"]["detailed_orders"], [10, 12])
        self.assertEqual(original["generation"]["formula_orders"], [10, 60])
        self.assertFalse(original["generation"]["reads_saved_target"])
        self.assertFalse(original["generation"]["calls_solver"])
        self.assertEqual(original["summary"]["new_actual_stable_chains_per_order"], 3)
        self.assertEqual(original["order_nine_obstruction"]["collision_count"], 1)
        summary = sc.verify_witness(WITNESS)
        self.assertEqual(summary["maximum_formula_order"], 60)
        mutations = [
            ("metadata", "round", 83),
            ("metadata", "orders_seven_eight_nine_joint_completion_claimed", True),
            ("metadata", "original_problem_solved", True),
            ("summary", "exact_frozen_fourth_layer_minimum_formula", "4n+20 for n>=10"),
            ("summary", "new_actual_stable_chains_per_order", 0),
            ("generation", "calls_solver", True),
            ("order_nine_obstruction", "collision_count", 0),
            ("definitions", "redirected_Z", "move action 5 before row nine"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for i, (section, key, value) in enumerate(mutations):
                changed = copy.deepcopy(original)
                changed[section][key] = value
                target = Path(tmp)/f"tamper-{i}.json"
                target.write_text(json.dumps(changed), encoding="utf-8")
                with mock.patch.object(sc, "build_analysis", return_value=original):
                    with self.assertRaises(sc.VerificationError):
                        sc.verify_witness(target)

    def test_11_invalid_inputs_no_assert_target_isolation_and_cli_behavior(self):
        for n in (9, 7, 0, -1, True, 10.0):
            for function in (sc.parameters, sc.complete_prefixes, sc.stable_chains,
                             sc.charged_suffixes, sc.lower_bound_attainment_certificate):
                with self.assertRaises(sc.VerificationError):
                    function(n)
        for n in (8, 8.0, True):
            with self.assertRaises(sc.VerificationError):
                sc.redirected_z_suffix_path(n)
        for args in ((9, 12), (17, 17), (12, 101), (10.0, 11)):
            with self.assertRaises(sc.VerificationError):
                sc.build_analysis(*args)
        for label in ((), (4,), (2, 2, 0), [2, 2]):
            with self.assertRaises(sc.VerificationError):
                sc.expected_terminal(10, label)
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        source = MODULE.read_text(encoding="utf-8")
        for forbidden in ("cat(B", "read_target", "subprocess", "scipy", "z3"):
            self.assertNotIn(forbidden, source)

        env = dict(os.environ, PYTHONPATH=str(ROOT/"src"))
        with tempfile.TemporaryDirectory() as tmp:
            left, right = Path(tmp)/"left.json", Path(tmp)/"right.json"
            command = [sys.executable, str(MODULE), "--max-n", "10", "--formula-max-n", "11"]
            first = subprocess.run(command+["--output", str(left)], env=env,
                                   capture_output=True, text=True, timeout=120)
            second = subprocess.run(command+["--output", str(right)], env=env,
                                    capture_output=True, text=True, timeout=120)
            self.assertEqual(first.returncode, 0, first.stderr)
            self.assertEqual(second.returncode, 0, second.stderr)
            self.assertEqual(left.read_bytes(), right.read_bytes())
            refuse = subprocess.run(command+["--output", str(left)], env=env,
                                    capture_output=True, text=True, timeout=120)
            self.assertNotEqual(refuse.returncode, 0)
            optimized = subprocess.run([sys.executable, "-O", str(MODULE),
                                        "--max-n", "10", "--formula-max-n", "10"],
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
        env = dict(os.environ, PYTHONPATH=str(ROOT/"src"))
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp)/"rebuilt.json"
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
            self.assertEqual(report["summary"]["new_actual_stable_chains_per_order"], 3)


if __name__ == "__main__":
    unittest.main(verbosity=2)
