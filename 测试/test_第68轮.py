#!/usr/bin/env python3
"""第 68 轮：零亏量定层图、实际跨链最长弦与移位表计数。"""

from __future__ import annotations

import ast
import collections
import copy
import hashlib
import json
import math
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from unittest import mock

from typeb.core import research
from typeb.chains import principal_chains as pc
from typeb.rowmotion import half_poset_extension as hpe
from typeb.rowmotion import zero_defect_layer_chains as zdl

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/zero-defect-layer-chains.json"
COMMITTED_HASH = "77ff8c515469937cde8f17e4a340c40b6b5b03047511b35ea6f4987f423cb3cb"
MODULE = ROOT / "src/typeb/rowmotion/zero_defect_layer_chains.py"


def independent_fitted(n):
    if n == 0:
        return [()]
    delta = tuple(range(2 * n - 1, 0, -2))
    out = []

    def visit(row, previous, prefix):
        out.append(prefix)
        if row == n:
            return
        upper = min(delta[row], previous - 1)
        for part in range(upper, 0, -1):
            visit(row + 1, part, prefix + (part,))

    visit(0, 2 * n, ())
    return out


def independent_shifted(partition):
    return frozenset((row, row + offset)
                     for row, part in enumerate(partition) for offset in range(part))


def independent_parameters(n, partition):
    r = sum(partition[1::2])
    w = 2 * n - 1 - (partition[0] if partition else 0)
    return r, w, min(r, w)


def independent_cover_edges(n):
    fitted = independent_fitted(n)
    cells = {partition: independent_shifted(partition) for partition in fitted}
    return [(parent, child) for parent in fitted for child in fitted
            if cells[parent] < cells[child] and
            len(cells[child] - cells[parent]) == 1]


def independent_tail_chains(m):
    target = () if m == 0 else tuple(range(2 * m - 1, 0, -2))
    if m == 0:
        return [[()]]
    adjacency = collections.defaultdict(list)
    for parent, child in independent_cover_edges(m):
        adjacency[parent].append(child)
    out = []

    def visit(chain):
        if chain[-1] == target:
            out.append(chain)
            return
        for child in adjacency[chain[-1]]:
            visit(chain + [child])

    visit([()])
    return out


def independent_product(m):
    value = Fraction(math.factorial(m * m), 1)
    for i in range(1, m + 1):
        value /= math.factorial(2 * m - 2 * i + 1)
    for i in range(1, m + 1):
        for j in range(i + 1, m + 1):
            value *= Fraction(j - i, 2 * m - i - j + 1)
    if value.denominator != 1:
        raise ValueError((m, value))
    return value.numerator


def independent_tableau(m, chain):
    shape = () if m == 0 else tuple(range(2 * m - 1, 0, -2))
    values = [[None] * part for part in shape]
    for step, (parent, child) in enumerate(zip(chain, chain[1:]), 1):
        added = independent_shifted(child) - independent_shifted(parent)
        if len(added) != 1:
            raise ValueError((m, parent, child, added))
        row, column = next(iter(added))
        values[row][column - row] = step
    return tuple(tuple(row) for row in values)


def independent_tableau_valid(m, tableau):
    shape = () if m == 0 else tuple(range(2 * m - 1, 0, -2))
    if tuple(map(len, tableau)) != shape:
        return False
    entries = [entry for row in tableau for entry in row]
    if sorted(entries) != list(range(1, m * m + 1)):
        return False
    if any(a >= b for row in tableau for a, b in zip(row, row[1:])):
        return False
    for row, values in enumerate(tableau[:-1]):
        for offset, entry in enumerate(values):
            column = row + offset
            below = column - row - 1
            if 0 <= below < len(tableau[row + 1]):
                if entry >= tableau[row + 1][below]:
                    return False
    return True


def independent_tableau_to_chain(m, tableau):
    chain = []
    for size in range(m * m + 1):
        row_lengths = [sum(entry <= size for entry in row) for row in tableau]
        while row_lengths and row_lengths[-1] == 0:
            row_lengths.pop()
        chain.append(tuple(row_lengths))
    return chain


def independent_path_partition(n, word):
    triangular = research.root_poset_cells(n)
    ideal = research.path_cells(word)
    transformed = frozenset((i, 2 * n - 1 - j)
                            for i, j in triangular - ideal)
    lengths = []
    row = 0
    while any(left == row for left, _ in transformed):
        cells = sorted(right for left, right in transformed if left == row)
        if cells != list(range(row, row + len(cells))):
            raise ValueError((n, word, "noncontiguous row"))
        lengths.append(len(cells))
        row += 1
    partition = tuple(lengths)
    if independent_shifted(partition) != transformed:
        raise ValueError((n, word, partition))
    return partition


class RoundSixtyEightTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = zdl.build_analysis(3, 2)
        cls.formal = json.loads(WITNESS.read_text(encoding="utf-8"))

    def test_zero_vertex_classification_from_all_fitted_partitions(self):
        for n in range(1, 8):
            fitted = independent_fitted(n)
            expected = {p for p in fitted if independent_parameters(n, p)[2] == 0}
            actual = set(zdl.zero_vertices(n))
            self.assertEqual(actual, expected, n)
            self.assertEqual(len(actual), 2 * n + math.comb(2 * n - 2, n - 1) - 1)
            one_row = {()} | {(part,) for part in range(1, 2 * n)}
            full_first = {(2 * n - 1,) + tail for tail in independent_fitted(n - 1)}
            self.assertEqual(expected, one_row | full_first)
            self.assertEqual(one_row & full_first, {(2 * n - 1,)})

    def test_induced_graph_and_lower_order_isomorphism_independently(self):
        for n in range(1, 7):
            zero = {p for p in independent_fitted(n)
                    if independent_parameters(n, p)[2] == 0}
            cells = {p: independent_shifted(p) for p in zero}
            expected = {(parent, child) for parent in zero for child in zero
                        if cells[parent] < cells[child] and
                        len(cells[child] - cells[parent]) == 1}
            graph = zdl.zero_graph(n)
            actual = {(tuple(edge["parent"]), tuple(edge["child"]))
                      for edge in graph["edges"]}
            self.assertEqual(actual, expected, n)
            self.assertEqual(graph["edge_count"],
                             2 * n - 1 + (n - 1) * math.comb(2 * n - 2, n - 1) // 2)
            lower = {( (2 * n - 1,) + parent, (2 * n - 1,) + child)
                     for parent, child in independent_cover_edges(n - 1)}
            trunk = {((part,), (part + 1,)) for part in range(1, 2 * n - 1)}
            trunk.add(((), (1,)))
            self.assertEqual(actual, lower | trunk, n)
            if n >= 2:
                self.assertIn(((2 * n - 1,), (2 * n - 1, 1)), lower)

    def test_source_sink_dp_and_product_formula_independently(self):
        expected_values = [1, 1, 2, 42, 24024, 701149020,
                           1671643033734960, 475073684264389879228560]
        self.assertEqual([independent_product(m) for m in range(8)], expected_values)
        self.assertEqual([zdl.shifted_product_count(m) for m in range(8)], expected_values)
        for n in range(1, 7):
            graph = zdl.zero_graph(n)
            adjacency = collections.defaultdict(list)
            vertices = {tuple(p) for p in graph["vertices"]}
            for edge in graph["edges"]:
                adjacency[tuple(edge["parent"])].append(tuple(edge["child"]))
            sink = tuple(range(2 * n - 1, 0, -2))
            memo = {}

            def paths(parent):
                if parent == sink:
                    return 1
                if parent not in memo:
                    memo[parent] = sum(paths(child) for child in adjacency[parent])
                return memo[parent]

            self.assertEqual(paths(()), independent_product(n - 1), n)
            self.assertEqual(graph["source_sink_chain_count"], independent_product(n - 1))
            self.assertEqual(graph["every_complete_chain_has_vertices"], n * n + 1)
            self.assertTrue(all(graph["vertex_count"] == len(vertices)
                                for _ in [0]))

    def test_every_low_order_chain_shares_the_complete_trunk(self):
        for n in (3, 4):
            chains = independent_tail_chains(n - 1)
            self.assertEqual(len(chains), independent_product(n - 1))
            constructed = [zdl.chain_from_tail(n, tail) for tail in chains]
            self.assertEqual(len({tuple(map(tuple, chain)) for chain in constructed}),
                             len(chains))
            trunk = [()] + [(part,) for part in range(1, 2 * n)]
            for chain in constructed:
                self.assertEqual(chain[:2 * n], trunk)
                self.assertEqual(chain[-1], tuple(range(2 * n - 1, 0, -2)))
                self.assertEqual(len(chain), n * n + 1)
            if len(constructed) > 1:
                shared = set(constructed[0]).intersection(*map(set, constructed[1:]))
                self.assertTrue(set(trunk) <= shared)
                self.assertGreater(len(shared), 1)

    def test_chain_tableau_bijection_with_independent_labels(self):
        for m in range(4):
            chains = independent_tail_chains(m)
            independent_tableaux = set()
            for chain in chains:
                tableau = independent_tableau(m, chain)
                self.assertTrue(independent_tableau_valid(m, tableau), (m, chain))
                self.assertEqual(independent_tableau_to_chain(m, tableau), chain)
                self.assertEqual(zdl.chain_to_tableau(m, chain), tableau)
                self.assertEqual(zdl.tableau_to_chain(m, tableau), chain)
                independent_tableaux.add(tableau)
            self.assertEqual(len(independent_tableaux), len(chains))
            self.assertEqual(len(chains), independent_product(m))
        row = self.formal["chain_tableau_regression"]["orders"][4]
        self.assertEqual(row["complete_tail_chains_enumerated"], 24024)
        self.assertEqual(row["distinct_standard_shifted_tableaux"], 24024)
        self.assertTrue(row["chain_tableau_bijection_and_inverse_checked_for_every_chain"])

    def test_actual_path_saturation_for_every_chain_through_order_four(self):
        totals = [0, 0]
        for n in range(1, 5):
            labels = {}
            for word in research.enumerate_paths(n):
                partition = independent_path_partition(n, word)
                self.assertNotIn(partition, labels)
                labels[partition] = word
            self.assertEqual(len(labels), math.comb(2 * n, n))
            for tail in independent_tail_chains(n - 1):
                chain = zdl.chain_from_tail(n, tail)
                words = [labels[p] for p in chain]
                cross = 0
                for k, (parent, child) in enumerate(zip(chain, chain[1:])):
                    self.assertEqual(research.area(words[k]), n * n - k)
                    self.assertEqual(research.area(words[k + 1]), n * n - k - 1)
                    self.assertIn(words[k], research.local_covers(words[k + 1]))
                    before = research.path_cells(words[k])
                    after = research.path_cells(words[k + 1])
                    self.assertLess(after, before)
                    self.assertEqual(len(before - after), 1)
                    changed = [i for i in range(len(child))
                               if i >= len(parent) or parent[i] != child[i]]
                    self.assertEqual(len(changed), 1)
                    cross += changed[0] != 0
                self.assertEqual(cross, (n - 1) ** 2)
                totals[0] += len(chain)
                totals[1] += cross
        self.assertEqual(totals[0], 2 + 5 + 2 * 10 + 42 * 17)
        self.assertEqual(totals[1], 0 + 1 + 2 * 4 + 42 * 9)

    def test_principal_membership_and_half_chain_nonmembership(self):
        for n in range(3, 7):
            principal = pc.principal_chain(n)
            partitions = [independent_path_partition(n, word) for word in principal]
            reversed_partitions = list(reversed(partitions))
            self.assertTrue(all(independent_parameters(n, p)[2] == 0
                                for p in reversed_partitions))
            tail = [p[1:] for p in reversed_partitions[2 * n - 1:]]
            self.assertEqual(tail, zdl.principal_tail_chain(n - 1))
            self.assertEqual(zdl.chain_from_tail(n, tail), reversed_partitions)
            half = hpe.half_poset_chain(n)
            failure = independent_path_partition(n, half[n - 1])
            expected_failure = tuple(range(2 * n - 2, 0, -2)) + (1,)
            self.assertEqual(failure, expected_failure)
            self.assertEqual(independent_parameters(n, failure)[2], 1)
            control = zdl.named_chain_control(n)
            self.assertTrue(control["P_reversed_is_in_zero_defect_source_sink_family"])
            self.assertFalse(control["H_is_in_zero_defect_source_sink_family"])
            self.assertEqual(control["H_first_nonmember_area"], n - 1)

    def test_formal_aggregate_counts_and_scope(self):
        rows = self.formal["graph_orders"]
        self.assertEqual([row["vertex_count"] for row in rows],
                         [2, 5, 11, 27, 79, 263, 937])
        self.assertEqual([row["edge_count"] for row in rows],
                         [1, 4, 11, 37, 149, 641, 2785])
        self.assertEqual([row["source_sink_chain_count"] for row in rows],
                         [1, 1, 2, 42, 24024, 701149020, 1671643033734960])
        self.assertEqual([row["cross_chain_edge_count"] for row in rows],
                         [0, 1, 6, 30, 140, 630, 2772])
        summary = self.formal["summary"]
        self.assertEqual(summary["zero_vertices_checked"], 1324)
        self.assertEqual(summary["zero_defect_preserving_edges_checked"], 3628)
        self.assertEqual(summary["canonical_actual_path_vertices_checked"], 147)
        self.assertEqual(summary["exhaustive_tableau_counts_m_0_through_4"],
                         [1, 1, 2, 42, 24024])
        self.assertTrue(summary["actual_cross_chain_longest_string_realizations_constructed"])
        self.assertFalse(summary["full_chains_form_a_vertex_disjoint_family"])
        self.assertFalse(summary["complete_target_string_decomposition"])
        self.assertFalse(summary["natural_area_partner_found"])
        self.assertFalse(summary["original_problem_solved"])

    def test_committed_hash_deterministic_verification_and_tampering(self):
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = zdl.verify_witness(WITNESS)
        self.assertEqual(summary["orders_checked"], [1, 7])
        self.assertEqual(summary["source_sink_chain_counts"][-1], 1671643033734960)
        self.assertTrue(summary["actual_cross_chain_longest_string_realizations_constructed"])
        self.assertFalse(summary["complete_target_string_decomposition"])
        mutations = [
            lambda value: value["graph_orders"][2].update(vertex_count=12),
            lambda value: value["graph_orders"][2]["edges"][0].update(region="wrong"),
            lambda value: value["graph_orders"][2].update(source_sink_chain_count=3),
            lambda value: value["chain_tableau_regression"]["orders"][2]
                         .update(tableau_digest_sha256="0" * 64),
            lambda value: value["named_chain_controls"][0]
                         .update(H_is_in_zero_defect_source_sink_family=True),
            lambda value: value["metadata"].update(C002_proved=True),
        ]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            for mutate in mutations:
                changed = copy.deepcopy(self.small)
                mutate(changed)
                path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                                encoding="utf-8")
                with self.assertRaises(zdl.VerificationError):
                    zdl.verify_witness(path)

    def test_build_and_verifier_are_target_and_solver_isolated(self):
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        source = MODULE.read_text(encoding="utf-8")
        for forbidden in ("data/polynomials.json", "load_targets(",
                          "linprog(", "milp("):
            self.assertNotIn(forbidden, source)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "isolated.json"
            with mock.patch.object(research, "load_targets",
                                   side_effect=AssertionError("main build read a target")):
                isolated = zdl.build_analysis(3, 1)
                path.write_text(json.dumps(isolated, ensure_ascii=False, indent=2) + "\n",
                                encoding="utf-8")
                zdl.verify_witness(path)
        metadata = self.small["metadata"]
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertFalse(metadata["solver_used_by_build_or_verify"])
        self.assertTrue(metadata["actual_cross_chain_longest_string_realization_for_every_n_at_least_2"])
        self.assertFalse(metadata["external_product_formula_newly_proved_in_this_project"])
        self.assertFalse(metadata["simultaneous_vertex_disjoint_selection_of_all_full_chains_constructed"])
        self.assertFalse(metadata["complete_target_string_decomposition_constructed"])
        self.assertFalse(metadata["simple_candidate_global_exclusion_withdrawn"])
        self.assertFalse(metadata["C002_proved"])
        self.assertFalse(metadata["C002_disproved"])
        self.assertFalse(metadata["original_problem_solved"])

    def test_invalid_inputs_and_explicit_checks(self):
        invalid_calls = [
            lambda: zdl.validate_staircase_order(-1),
            lambda: zdl.validate_staircase_order(True),
            lambda: zdl.fitted_with_zero(True),
            lambda: zdl.prepend_full_first(1, (1,)),
            lambda: zdl.zero_vertices(0),
            lambda: zdl.zero_graph(True),
            lambda: zdl.cover_count(-1),
            lambda: zdl.shifted_product_count(True),
            lambda: zdl.validate_tail_chain(1, []),
            lambda: zdl.principal_tail_chain(-1),
            lambda: zdl.chain_from_tail(2, []),
            lambda: zdl.longest_chain_certificate(2, zdl.principal_tail_chain(1), "yes"),
            lambda: zdl.chain_to_tableau(1, [(), (2,)]),
            lambda: zdl.tableau_to_chain(1, ((2, 1),)),
            lambda: zdl.tableau_to_chain(2, ((1, 3, 4), (2,))),
            lambda: zdl.named_chain_control(2),
            lambda: zdl.tableau_regression(5),
            lambda: zdl.build_analysis(2),
            lambda: zdl.build_analysis(8),
            lambda: zdl.build_analysis(3, 5),
        ]
        for call in invalid_calls:
            with self.assertRaises(ValueError):
                call()

    def test_cli_determinism_optimized_mode_and_overwrite_refusal(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "round68.json"
            command = [sys.executable,
                       "src/typeb/rowmotion/zero_defect_layer_chains.py",
                       "--max-n", "3", "--tableau-max-m", "2",
                       "--output", str(output)]
            env = dict(__import__("os").environ)
            env["PYTHONPATH"] = "src"
            first = subprocess.run(command, cwd=ROOT, env=env, text=True,
                                   capture_output=True, check=False)
            self.assertEqual(first.returncode, 0, first.stderr)
            initial = output.read_bytes()
            second = subprocess.run(command + ["--force"], cwd=ROOT, env=env,
                                    text=True, capture_output=True, check=False)
            self.assertEqual(second.returncode, 0, second.stderr)
            self.assertEqual(output.read_bytes(), initial)
            output.write_text("do not overwrite\n", encoding="utf-8")
            refused = subprocess.run(command, cwd=ROOT, env=env, text=True,
                                     capture_output=True, check=False)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("refusing to overwrite", refused.stderr)
            self.assertEqual(output.read_text(encoding="utf-8"), "do not overwrite\n")
        env = dict(__import__("os").environ)
        env["PYTHONPATH"] = "src"
        optimized = subprocess.run(
            [sys.executable, "-O",
             "src/typeb/rowmotion/zero_defect_layer_chains.py",
             "--verify", str(WITNESS)], cwd=ROOT, env=env, text=True,
            capture_output=True, check=False)
        self.assertNotEqual(optimized.returncode, 0)


if __name__ == "__main__":
    unittest.main()
