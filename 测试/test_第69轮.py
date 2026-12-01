#!/usr/bin/env python3
"""第 69 轮：单位亏量定层图、任意阶下一强制弦与两链不相交实现。"""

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
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import unit_defect_layer_chains as udl

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/unit-defect-layer-chains.json"
COMMITTED_HASH = "568a9947b03d018428aa9c7b1fd8f288f1f06307b083b252d626847b3caf9d51"
MODULE = ROOT / "src/typeb/rowmotion/unit_defect_layer_chains.py"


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


def independent_defect(n, partition):
    r = sum(partition[1::2])
    w = 2 * n - 1 - (partition[0] if partition else 0)
    return min(r, w)


def independent_cover_edges(n, vertices=None):
    fitted = independent_fitted(n) if vertices is None else list(vertices)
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


def independent_second_chain(n, tail_chain):
    trunk = [(part, 1) for part in range(2, 2 * n - 1)]
    near_full = [(2 * n - 2,) + tail for tail in tail_chain[1:]]
    if trunk[-1] != near_full[0]:
        raise ValueError((n, "attachment"))
    return trunk + near_full[1:]


class UnitDefectLayerTests(unittest.TestCase):
    maxDiff = None

    def test_01_independent_vertex_classification(self):
        expected_counts = [1, 7, 23, 75, 259, 933, 3443]
        for n in range(2, 9):
            direct = set(udl.unit_vertices(n))
            self.assertEqual(len(direct), expected_counts[n - 2])
            self.assertEqual(len(direct), 2 * n + math.comb(2 * n - 2, n - 1) - 5)
            if n <= 5:
                filtered = {p for p in independent_fitted(n) if independent_defect(n, p) == 1}
                trunk = {(a, 1) for a in range(2, 2 * n - 1)}
                near_full = {(2 * n - 2,) + tail
                             for tail in independent_fitted(n - 1) if tail}
                self.assertEqual(direct, filtered)
                self.assertEqual(filtered, trunk | near_full)
                self.assertEqual(trunk & near_full, {(2 * n - 2, 1)})

    def test_02_independent_induced_graph_and_exact_regions(self):
        for n in range(2, 6):
            graph = udl.unit_graph(n)
            vertices = {p for p in independent_fitted(n) if independent_defect(n, p) == 1}
            edges = {(tuple(edge["parent"]), tuple(edge["child"]))
                     for edge in graph["edges"]}
            independent = {(parent, child)
                           for parent, child in independent_cover_edges(n, vertices)}
            self.assertEqual(edges, independent)
            self.assertEqual(graph["edge_count"], len(independent))
            self.assertEqual(graph["edge_count"],
                             2 * n - 5 + (n - 1) * math.comb(2 * n - 2, n - 1) // 2)
            trunk = {(parent, child) for parent, child in independent
                     if len(parent) == len(child) == 2 and parent[1] == child[1] == 1}
            punctured = independent - trunk
            expected_punctured = {
                ((2 * n - 2,) + parent, (2 * n - 2,) + child)
                for parent, child in independent_cover_edges(n - 1)
                if parent
            }
            self.assertEqual(trunk, set(zip(udl.unit_trunk(n), udl.unit_trunk(n)[1:])))
            self.assertEqual(punctured, expected_punctured)
            self.assertEqual(len(punctured),
                             (n - 1) * math.comb(2 * n - 2, n - 1) // 2 - 1)
            self.assertTrue(all(independent_defect(n, p) == independent_defect(n, q) == 1
                                for p, q in independent))

    def test_03_independent_source_sink_dynamic_programming(self):
        expected_counts = [1, 2, 42, 24024, 701149020, 1671643033734960]
        for n in range(2, 8):
            graph = udl.unit_graph(n)
            vertices = [tuple(p) for p in graph["vertices"]]
            edges = {(tuple(edge["parent"]), tuple(edge["child"]))
                     for edge in graph["edges"]}
            adjacency = collections.defaultdict(list)
            indegree = collections.Counter()
            outdegree = collections.Counter()
            for parent, child in edges:
                adjacency[parent].append(child)
                indegree[child] += 1
                outdegree[parent] += 1
            source, sink = (2, 1), (2 * n - 2,) + tuple(range(2 * n - 3, 0, -2))
            self.assertEqual([p for p in vertices if not indegree[p]], [source])
            self.assertEqual([p for p in vertices if not outdegree[p]], [sink])
            forward = collections.Counter({source: 1})
            backward = collections.Counter({sink: 1})
            for parent in sorted(vertices, key=lambda p: (sum(p), p)):
                for child in adjacency[parent]:
                    forward[child] += forward[parent]
            for parent in sorted(vertices, key=lambda p: (sum(p), p), reverse=True):
                if parent != sink:
                    backward[parent] = sum(backward[child] for child in adjacency[parent])
            self.assertEqual(forward[sink], backward[source])
            self.assertEqual(forward[sink], independent_product(n - 1))
            self.assertEqual(forward[sink], expected_counts[n - 2])
            self.assertTrue(all(forward[p] and backward[p] for p in vertices))
            self.assertEqual(graph["source_sink_chain_count"], forward[sink])
            self.assertEqual(graph["every_complete_chain_has_vertices"], n * n - 3)
            self.assertEqual([tuple(p) for p in graph["shared_trunk_vertices"]],
                             udl.unit_trunk(n))

    def test_04_every_low_order_chain_gives_an_actual_second_string(self):
        total_chains = 0
        total_vertices = 0
        for n in range(2, 5):
            chains = independent_tail_chains(n - 1)
            self.assertEqual(len(chains), independent_product(n - 1))
            for tail in chains:
                members = independent_second_chain(n, tail)
                N = n * n
                self.assertEqual(len(members), N - 3)
                self.assertEqual([sum(p) for p in members], list(range(3, N)))
                self.assertTrue(all(independent_defect(n, p) == 1 for p in members))
                terms = [[N - sum(p), sum(p) - 2] for p in members]
                self.assertEqual(terms, [[N - 3 - j, 1 + j] for j in range(N - 3)])
                words = [gsp.path_from_partition(n, p) for p in members]
                cross = 0
                for j, (parent, child) in enumerate(zip(members, members[1:])):
                    changed = [row for row in range(len(child))
                               if row >= len(parent) or parent[row] != child[row]]
                    self.assertEqual(len(changed), 1)
                    cross += changed[0] != 0
                    self.assertEqual(research.area(words[j]), N - 3 - j)
                    self.assertIn(words[j], research.local_covers(words[j + 1]))
                    before = research.path_cells(words[j])
                    after = research.path_cells(words[j + 1])
                    self.assertTrue(after < before)
                    self.assertEqual(len(before - after), 1)
                self.assertEqual(cross, n * (n - 2))
                total_chains += 1
                total_vertices += len(members)
        self.assertEqual(total_chains, 45)
        self.assertEqual(total_vertices, 559)

    def test_05_canonical_certificates_and_endpoint_equation(self):
        for n in range(2, 8):
            tail = udl.zdl.principal_tail_chain(n - 1)
            certificate = udl.second_string_certificate(n, tail)
            N = n * n
            self.assertEqual(certificate["vertex_count"], N - 3)
            self.assertEqual(certificate["cross_chain_edge_count"], n * (n - 2))
            self.assertEqual((3 + N - 1 - N) // 2, 1)
            self.assertEqual(certificate["area_statistic_terms_in_size_increasing_order"],
                             [[N - 3 - j, 1 + j] for j in range(N - 3)])
            self.assertTrue(certificate["general_string_criterion_compatible"])
            self.assertEqual(certificate["is_actual_cross_chain_second_string_realization"], n >= 3)
            self.assertFalse(certificate["complete_target_decomposition_claimed"])

    def test_06_depth_three_forcing_for_arbitrary_orders(self):
        for n in [2, 3, 4, 5, 6, 7, 17, 40, 137]:
            row = udl.second_string_forcing_certificate(n)
            N = n * n
            self.assertEqual(row["high_area_counts_at_depths_0_through_3"], [1, 1, 1, 2])
            self.assertEqual(row["gaussian_diagonal_differences_d0_d1_d2"], [1, 0, 1])
            self.assertEqual(row["top_depth_total_multiplicities_S0_through_S3"],
                             {"0": 1, "1": 0, "2": 0, "3": 1})
            self.assertEqual(row["remaining_second_diagonal_position"], [1, 3])
            self.assertEqual(row["forced_second_string"],
                             {"kappa": 2, "u": 1, "v": 3, "coefficient": 1,
                              "m": 1, "M": N - 3, "L": N - 3})
            self.assertTrue(row["uses_only_depth_at_most_three"])
            self.assertFalse(row["deeper_round56_conclusions_extended_to_small_orders"])
            self.assertFalse(row["reads_saved_target_coefficients"])

    def test_07_two_forced_strings_are_actually_disjoint(self):
        for n in range(2, 8):
            tail = udl.zdl.principal_tail_chain(n - 1)
            pair = udl.paired_string_certificate(n, tail)
            zero = udl.zdl.longest_chain_certificate(n, tail)
            unit = udl.second_string_certificate(n, tail)
            self.assertTrue(set(zero["path_words_in_area_increasing_order"]).isdisjoint(
                unit["path_words_in_area_increasing_order"]))
            self.assertTrue(set(map(tuple, zero["partition_chain_in_size_increasing_order"])).isdisjoint(
                set(map(tuple, unit["partition_chain_in_size_increasing_order"]))))
            self.assertEqual(pair["combined_vertex_count"], 2 * n * n - 2)
            counts = collections.Counter(map(tuple, pair["combined_area_statistic_terms"]))
            self.assertTrue(all(value == 1 for value in counts.values()))
            self.assertEqual(len(counts), 2 * n * n - 2)
            self.assertTrue(pair["two_forced_strings_simultaneously_realized"])
            self.assertFalse(pair["complete_target_string_decomposition_constructed"])
            self.assertFalse(pair["remaining_paths_assigned"])

    def test_08_formal_witness_hash_summary_and_evidence_boundary(self):
        raw_bytes = WITNESS.read_bytes()
        self.assertEqual(hashlib.sha256(raw_bytes).hexdigest(), COMMITTED_HASH)
        raw = json.loads(raw_bytes)
        self.assertEqual(raw["metadata"]["round"], 69)
        self.assertEqual(raw["summary"]["unit_vertices_checked"], 1298)
        self.assertEqual(raw["summary"]["unit_defect_preserving_edges_checked"], 3603)
        self.assertEqual(raw["summary"]["source_sink_chain_counts"],
                         [1, 2, 42, 24024, 701149020, 1671643033734960])
        self.assertEqual(raw["summary"]["exhaustive_complete_chains_checked"], 45)
        self.assertEqual(raw["summary"]["exhaustive_actual_path_chain_vertices_checked"], 559)
        for key in ["complete_target_string_decomposition_constructed",
                    "simple_candidate_global_exclusion_withdrawn", "C002_proved",
                    "C002_disproved", "natural_area_partner_found", "original_problem_solved"]:
            self.assertFalse(raw["metadata"][key])
        self.assertFalse(raw["summary"]["full_chains_form_a_vertex_disjoint_family"])

    def test_09_readonly_reconstruction_and_tamper_rejection(self):
        summary = udl.verify_witness(WITNESS)
        self.assertEqual(summary["forcing_orders_checked"], [2, 40])
        rebuilt = udl.build_analysis(max_n=5, forcing_max_n=11, exhaustive_max_n=4)
        self.assertEqual(rebuilt["summary"]["orders_checked"], [2, 5])
        self.assertEqual(rebuilt["summary"]["forcing_orders_checked"], [2, 11])
        raw = json.loads(WITNESS.read_text(encoding="utf-8"))
        mutations = []
        changed = copy.deepcopy(raw)
        changed["graph_orders"][1]["vertices"][0] = [999]
        mutations.append(changed)
        changed = copy.deepcopy(raw)
        changed["graph_orders"][2]["edge_count"] += 1
        mutations.append(changed)
        changed = copy.deepcopy(raw)
        changed["forcing_certificates"][0]["forced_second_string"]["M"] = 0
        mutations.append(changed)
        changed = copy.deepcopy(raw)
        changed["paired_string_certificates"][0]["actual_path_vertex_sets_are_disjoint"] = False
        mutations.append(changed)
        changed = copy.deepcopy(raw)
        changed["metadata"]["complete_target_string_decomposition_constructed"] = True
        mutations.append(changed)
        changed = copy.deepcopy(raw)
        changed["summary"]["original_problem_solved"] = True
        mutations.append(changed)
        with tempfile.TemporaryDirectory() as folder:
            for index, mutation in enumerate(mutations):
                path = Path(folder) / f"bad-{index}.json"
                path.write_text(json.dumps(mutation, ensure_ascii=False), encoding="utf-8")
                with self.subTest(index=index):
                    with self.assertRaises(udl.VerificationError):
                        udl.verify_witness(path)

    def test_10_explicit_rejections_and_no_assert_statements(self):
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        for function in [udl.unit_vertices, udl.unit_graph, udl.second_string_forcing_certificate]:
            for bad in [True, 1, 0, -1, 2.0, "2"]:
                with self.subTest(function=function.__name__, bad=bad):
                    with self.assertRaises(udl.VerificationError):
                        function(bad)
        tail = udl.zdl.principal_tail_chain(2)
        for bad in [True, 1, 0, 2.0, "2"]:
            with self.assertRaises(udl.VerificationError):
                udl.chain_from_tail(bad, tail)
        with self.assertRaises(udl.VerificationError):
            udl.second_string_certificate(3, tail, check_actual_paths="yes")
        with self.assertRaises(udl.VerificationError):
            udl.chain_from_tail(3, [(), (2,)])
        with self.assertRaises(udl.VerificationError):
            udl.prepend_near_full(3, (99,))
        for arguments in [(1, 40, 4), (8, 40, 4), (7, 1, 4), (7, 1001, 4), (7, 40, 5)]:
            with self.assertRaises(udl.VerificationError):
                udl.build_analysis(*arguments)

    def test_11_target_solver_isolation(self):
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported.add(node.module)
        self.assertNotIn("typeb.target", imported)
        self.assertFalse(any("solver" in name.lower() for name in imported))
        original_read_text = Path.read_text
        with mock.patch.object(Path, "read_text",
                               side_effect=AssertionError("unexpected file read during construction")):
            graph = udl.unit_graph(3)
            forcing = udl.second_string_forcing_certificate(3)
            pair = udl.paired_string_certificate(3, udl.zdl.principal_tail_chain(2))
        self.assertEqual(graph["vertex_count"], 7)
        self.assertEqual(forcing["forced_second_string"]["L"], 6)
        self.assertEqual(pair["combined_vertex_count"], 16)
        self.assertTrue(callable(original_read_text))

    def test_12_cli_determinism_overwrite_refusal_and_optimized_refusal(self):
        command = [sys.executable, str(MODULE), "--max-n", "2", "--forcing-max-n", "2",
                   "--exhaustive-max-n", "2"]
        environment = None
        with tempfile.TemporaryDirectory() as folder:
            first = Path(folder) / "first.json"
            second = Path(folder) / "second.json"
            for output in [first, second]:
                completed = subprocess.run(command + ["--output", str(output)], cwd=ROOT,
                                           env=environment, capture_output=True, text=True,
                                           timeout=120)
                self.assertEqual(completed.returncode, 0, completed.stderr)
            self.assertEqual(first.read_bytes(), second.read_bytes())
            completed = subprocess.run(command + ["--output", str(first)], cwd=ROOT,
                                       capture_output=True, text=True, timeout=120)
            self.assertNotEqual(completed.returncode, 0)
            self.assertIn("refusing to overwrite", completed.stderr)
            completed = subprocess.run([sys.executable, str(MODULE), "--verify", str(first)],
                                       cwd=ROOT, capture_output=True, text=True, timeout=120)
            self.assertEqual(completed.returncode, 0, completed.stderr)
            self.assertEqual(json.loads(completed.stdout)["orders_checked"], [2, 2])
            completed = subprocess.run([sys.executable, "-O", str(MODULE), "--max-n", "2",
                                        "--forcing-max-n", "2", "--exhaustive-max-n", "2"],
                                       cwd=ROOT, capture_output=True, text=True, timeout=120)
            self.assertNotEqual(completed.returncode, 0)
            self.assertIn("optimized mode is refused", completed.stderr)

    def test_13_direct_round68_and_round67_regressions(self):
        for n in range(2, 6):
            zero = udl.zdl.zero_graph(n)
            unit = udl.unit_graph(n)
            self.assertEqual(zero["source_sink_chain_count"], unit["source_sink_chain_count"])
            self.assertTrue(set(map(tuple, zero["vertices"])).isdisjoint(
                set(map(tuple, unit["vertices"]))))
            tail = udl.zdl.principal_tail_chain(n - 1)
            longest = udl.zdl.longest_chain_certificate(n, tail)
            self.assertEqual(longest["cross_chain_edge_count"], (n - 1) ** 2)
            for parent, child in zip(tail, tail[1:]):
                transition = udl.dpr.simple_transition(n - 1, parent, child)
                self.assertEqual(transition["defect_delta"],
                                 transition["child_r_w_defect"][2] -
                                 transition["parent_r_w_defect"][2])


if __name__ == "__main__":
    unittest.main(verbosity=2)
