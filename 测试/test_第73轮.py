#!/usr/bin/env python3
"""Independent Round-73 tests for triangular transport through all defect layers."""

from __future__ import annotations

import ast
import collections
import copy
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from typeb.core import research
from typeb.rowmotion import five_string_boundary_transport as fs
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import three_string_boundary_transport as bt
from typeb.rowmotion import triangular_layer_transport as tri
from typeb.rowmotion import zero_defect_layer_chains as zdl

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/triangular-layer-transport.json"
COMMITTED_HASH = "910862facb457f376221bc7e9e70d998d70ed60a9036d66900636a839fcc4bf6"
AUDIT_WITNESS = ROOT / "见证/行运动/triangular-layer-target-audit.json"
AUDIT_HASH = "7a197471d41d64f12c6924fecf47254001f8c22174e334d0dad2265baeac40b0"


def independent_defect(n, partition):
    r = sum(partition[1::2])
    w = 2 * n - 1 - (partition[0] if partition else 0)
    return min(r, w)


def independent_extremal(n, d):
    return tuple(2 * n - d - i if i <= d else 2 * n + 1 - 2 * i
                 for i in range(1, n + 1))


def independent_boundary(n, d):
    prefix = list(independent_extremal(n, d))
    result = []
    for row in range(d - 1):
        for _ in range(d - row):
            prefix[row] += 1
            result.append(tuple(prefix))
    return result


def independent_interior(n, d):
    target = independent_extremal(n, d)
    prefix = [d + 1, d]
    result = [tuple(prefix)]
    for row in range(2):
        for value in range(prefix[row] + 1, target[row] + 1):
            prefix[row] = value
            result.append(tuple(prefix))
    for row in range(2, n):
        for value in range(1, target[row] + 1):
            if len(prefix) == row:
                prefix.append(value)
            else:
                prefix[row] = value
            result.append(tuple(prefix))
    return result


def independent_chain(n, d):
    return independent_interior(n, d) + independent_boundary(n, d)


def independent_zero(n):
    prefix = []
    result = [()]
    for row in range(n):
        for value in range(1, 2 * n - 2 * row):
            if len(prefix) == row:
                prefix.append(value)
            else:
                prefix[row] = value
            result.append(tuple(prefix))
    return result


def independent_terms(n, augmented=False):
    N = n * n
    terms = [(N - k, k) for k in range(N + 1)]
    terms.extend((N - k, k - 2 * d)
                 for d in range(1, n) for k in range(2 * d + 1, N))
    if augmented:
        terms.extend((N - k, k - 4) for k in range(6, N - 1))
    return terms


def assert_cover(testcase, n, parent, child):
    testcase.assertEqual(sum(child), sum(parent) + 1)
    testcase.assertLessEqual(len(child), n)
    testcase.assertTrue(all(child[i] > child[i + 1] for i in range(len(child) - 1)))
    testcase.assertTrue(all(part <= 2 * n - 1 - 2 * row
                            for row, part in enumerate(child)))
    if len(child) == len(parent) + 1:
        testcase.assertEqual(child[:-1], parent)
        testcase.assertEqual(child[-1], 1)
    else:
        testcase.assertEqual(len(child), len(parent))
        differences = [i for i in range(len(parent)) if parent[i] != child[i]]
        testcase.assertEqual(len(differences), 1)
        testcase.assertEqual(child[differences[0]], parent[differences[0]] + 1)


class RoundSeventyThreeTests(unittest.TestCase):
    def test_01_independent_all_layer_chains_and_old_defects(self):
        for n in range(2, 13):
            self.assertEqual(independent_zero(n), tri.canonical_chains(n)[0])
            for d in range(1, n):
                interior = independent_interior(n, d)
                boundary = independent_boundary(n, d)
                chain = interior + boundary
                self.assertEqual(chain, tri.canonical_chain(n, d))
                self.assertEqual(interior[-1], independent_extremal(n, d))
                self.assertEqual(len(chain), n * n - 2 * d - 1)
                for k, member in enumerate(interior):
                    self.assertEqual(sum(member), 2 * d + 1 + k)
                    self.assertEqual(independent_defect(n, member), d)
                    self.assertEqual(len(member) < n, k < len(interior) - 1)
                for x, member in enumerate(boundary, 1):
                    self.assertEqual(sum(member), n * n - d * (d + 1) // 2 + x)
                    self.assertEqual(independent_defect(n, member), d - x if x <= d else 0)
                    self.assertEqual(len(member), n)
                for parent, child in zip(chain, chain[1:]):
                    assert_cover(self, n, parent, child)

    def test_02_triangular_prefix_formula_endpoint_and_corrections(self):
        for n in range(2, 13):
            support = []
            for d in range(1, n):
                boundary = independent_boundary(n, d)
                self.assertEqual(len(boundary), d * (d + 1) // 2 - 1)
                support.extend(boundary)
                for x, member in enumerate(boundary, 1):
                    deficiency = d * (d + 1) // 2 - x
                    kappa = next(k for k in range(1, d + 1)
                                 if k * (k + 1) // 2 >= deficiency)
                    self.assertEqual(tri.boundary_prefix_length(n, d, x), d - kappa)
                    correction = d - independent_defect(n, member)
                    self.assertEqual(correction, x if x <= d else d)
                if boundary:
                    delta = list(independent_extremal(n, 0))
                    delta[d - 1] -= 1
                    self.assertEqual(boundary[-1], tuple(delta))
            self.assertEqual(len(support), (n - 1) * (n + 3) * (n - 2) // 6)
            self.assertEqual(support, tri.triangular_support(n))

    def test_03_canonical_pairwise_disjointness_independent(self):
        for n in range(2, 13):
            chains = [independent_zero(n)] + [independent_chain(n, d) for d in range(1, n)]
            self.assertEqual(chains, tri.canonical_chains(n))
            for i, left in enumerate(chains):
                for right in chains[:i]:
                    self.assertFalse(set(left) & set(right), (n, i))
            self.assertEqual(sum(map(len, chains)), n ** 3 - n ** 2 + 2)

    def test_04_canonical_string_terms_totals_and_formula_orders(self):
        for n in range(2, 41):
            terms = independent_terms(n)
            counts = collections.Counter(terms)
            self.assertEqual(len(terms), n ** 3 - n ** 2 + 2)
            self.assertEqual(len(counts), len(terms))
            self.assertEqual(len(terms) == math.comb(2 * n, n), n <= 3)
            row = tri.formula_order_certificate(n)
            self.assertEqual(row["canonical_vertex_count"], len(terms))
            self.assertEqual(row["canonical_support_size"],
                             (n - 1) * (n + 3) * (n - 2) // 6)
            self.assertTrue(row["minimum_lower_bound_attained"])
            for d in range(1, n):
                chain = independent_chain(n, d)
                expected = [(n * n - sum(p), sum(p) - 2 * d) for p in chain]
                self.assertEqual(expected, [(n * n - k, k - 2 * d)
                                            for k in range(2 * d + 1, n * n)])

    def test_05_sharp_lower_bound_and_independent_exhaustive_support(self):
        for n in range(2, 8):
            independent_support = {p for d in range(1, n) for p in independent_boundary(n, d)}
            differences = set()
            for p in zdl.fitted_with_zero(n):
                new_defect = next((d for d in range(1, n) if p in independent_boundary(n, d)),
                                  independent_defect(n, p))
                if new_defect != independent_defect(n, p):
                    differences.add(p)
            self.assertEqual(differences, independent_support)
            self.assertEqual(differences, set(tri.triangular_support(n)))
            by_deficiency = sum(sum(1 for d in range(1, n) if d * (d + 1) // 2 > j)
                                for j in range(1, n * n))
            self.assertEqual(by_deficiency, len(independent_support))
            minimum = tri.minimal_transport_certificate(n)
            self.assertTrue(minimum["canonical_selected_support_attains_lower_bound"])
            self.assertFalse(minimum["support_locations_or_chains_unique"])

    def test_06_augmented_family_disjointness_and_double_multiplicity(self):
        for n in range(5, 13):
            chains = [independent_zero(n)] + [independent_chain(n, d) for d in range(1, n)]
            alternate = fs.alternate_defect_two_chain(n)
            for i, chain in enumerate(chains):
                self.assertFalse(set(chain) & set(alternate), (n, i))
            terms = independent_terms(n, True)
            counts = collections.Counter(terms)
            self.assertEqual(len(terms), n ** 3 - 5)
            self.assertEqual(max(counts.values()), 2)
            self.assertTrue(all(value <= 2 for value in counts.values()))
            self.assertEqual(tri.support_size_formula(n, True),
                             tri.support_size_formula(n) + 2)
            record = tri.augmented_family_certificate(n, check_actual_paths=False)
            self.assertEqual(record["chain_count"], n + 1)
            self.assertEqual(record["total_vertex_count"], n ** 3 - 5)

    def test_07_actual_path_saturation_and_disjointness(self):
        for n in range(2, 7):
            chains = [independent_zero(n)] + [independent_chain(n, d) for d in range(1, n)]
            if n >= 5:
                chains.append(fs.alternate_defect_two_chain(n))
            word_sets = []
            for chain in chains:
                words = [gsp.path_from_partition(n, p) for p in chain]
                for k, (parent, child) in enumerate(zip(chain, chain[1:])):
                    self.assertIn(words[k], research.local_covers(words[k + 1]))
                    before, after = research.path_cells(words[k]), research.path_cells(words[k + 1])
                    self.assertLess(after, before)
                    self.assertEqual(len(before - after), 1)
                    self.assertEqual(research.area(words[k]), n * n - sum(parent))
                current = set(words)
                self.assertEqual(len(current), len(chain))
                for previous in word_sets:
                    self.assertFalse(current & previous)
                word_sets.append(current)
            if n <= 3:
                self.assertEqual(len(set().union(*word_sets)), math.comb(2 * n, n))

    def test_08_separate_saved_target_audit_and_order_four_counterexample(self):
        audit = tri.target_audit(6)
        saved_audit = json.loads(AUDIT_WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(hashlib.sha256(AUDIT_WITNESS.read_bytes()).hexdigest(), AUDIT_HASH)
        self.assertEqual(AUDIT_WITNESS.stat().st_size, 6602)
        self.assertEqual(saved_audit, tri.target_audit(9))
        self.assertEqual(saved_audit["conditional_source_orders"], [7, 8, 9])
        self.assertEqual(audit["canonical_complete_saved_target_orders"], [2, 3])
        self.assertEqual(audit["global_failure_begins_at_order"], 4)
        self.assertEqual(audit["order_four_example"]["(area,s)=(2,12)"],
                         {"transport": 2, "saved_target": 1})
        self.assertEqual(audit["order_four_example"]["(area,s)=(2,6)"],
                         {"transport": 0, "saved_target": 1})
        self.assertFalse(audit["independent_target_recomputation_claimed"])
        targets = research.load_targets(ROOT / "data/polynomials.json")
        full = collections.Counter()
        support = {p: d for d in range(1, 4) for p in independent_boundary(4, d)}
        for p in zdl.fitted_with_zero(4):
            defect = support.get(p, independent_defect(4, p))
            full[(16 - sum(p), sum(p) - 2 * defect)] += 1
        self.assertEqual(full[(2, 12)], 2)
        self.assertEqual(targets[4][(2, 12)], 1)
        self.assertEqual(sum((full - targets[4]).values()), 14)
        self.assertEqual(sum((targets[4] - full).values()), 14)

    def test_09_formal_witness_hash_summary_and_evidence_boundary(self):
        raw = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(WITNESS.stat().st_size, 367314)
        self.assertEqual(raw["summary"]["detailed_orders_checked"], [2, 8])
        self.assertEqual(raw["summary"]["formula_orders_checked"], [2, 60])
        self.assertEqual(raw["summary"]["fitted_vertices_exhausted"], 17574)
        self.assertEqual(raw["summary"]["canonical_minimum_support_at_maximum_order"], 77)
        self.assertEqual(raw["summary"]["augmented_minimum_support_at_maximum_order"], 79)
        self.assertEqual(raw["summary"]["canonical_complete_path_cover_at_orders"], [2, 3])
        self.assertFalse(raw["metadata"]["naturalness_proved"])
        self.assertFalse(raw["metadata"]["original_problem_solved"])
        self.assertTrue(raw["metadata"]["global_transport_order_four_failure_recorded_in_separate_audit"])

    def test_10_readonly_reconstruction_and_six_tamper_rejections(self):
        self.assertTrue(tri.verify_witness(WITNESS)["canonical_chains_pairwise_disjoint"])
        raw = json.loads(WITNESS.read_text(encoding="utf-8"))
        mutations = [
            lambda x: x["metadata"].__setitem__("naturalness_proved", True),
            lambda x: x["summary"].__setitem__("canonical_total_vertices_at_maximum_order", 451),
            lambda x: x["detailed_orders"][0]["minimum"].__setitem__("canonical_lower_bound", 1),
            lambda x: x["detailed_orders"][-1]["canonical"].__setitem__("joint_term_digest_sha256", "0" * 64),
            lambda x: x["detailed_orders"][-1]["augmented"]["actual_path_digests_sha256"].__setitem__(0, "0" * 64),
            lambda x: x["exhaustive_support_regression"]["orders"][-1].__setitem__("canonical_difference_count", 78),
        ]
        with tempfile.TemporaryDirectory() as directory:
            for k, mutate in enumerate(mutations):
                changed = copy.deepcopy(raw)
                mutate(changed)
                path = Path(directory) / f"tampered-{k}.json"
                path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
                with self.assertRaises(Exception, msg=f"tamper {k}"):
                    tri.verify_witness(path)

    def test_11_invalid_inputs_no_assert_and_build_target_solver_isolation(self):
        for n, d in ((1, 1), (2, 0), (2, 2), (3, -1), (3, 3)):
            with self.assertRaises(Exception):
                tri.canonical_chain(n, d)
        for n in (0, 1, -2, 2.0, True):
            with self.assertRaises(Exception):
                tri.canonical_chains(n)
        with self.assertRaises(Exception):
            tri.augmented_chains(4)
        with self.assertRaises(Exception):
            tri.boundary_prefix_length(3, 1, 1)
        source = (ROOT / "src/typeb/rowmotion/triangular_layer_transport.py").read_text(encoding="utf-8")
        tree = ast.parse(source)
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        for name in ("build_analysis", "verify_witness"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            calls = [node for node in ast.walk(function)
                     if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)]
            self.assertFalse(any(node.func.attr in ("load_targets", "target_audit") for node in calls))
        self.assertNotIn("target_audit(", ast.get_source_segment(source, next(
            node for node in tree.body if isinstance(node, ast.FunctionDef) and
            node.name == "build_analysis")))

    def test_12_cli_determinism_overwrite_optimized_and_legacy_interfaces(self):
        env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
        with tempfile.TemporaryDirectory() as directory:
            first = Path(directory) / "first.json"
            second = Path(directory) / "second.json"
            command = [sys.executable, "src/typeb/rowmotion/triangular_layer_transport.py",
                       "--max-n", "4", "--formula-max-n", "5"]
            subprocess.run(command + ["--output", str(first)], cwd=ROOT, env=env, check=True,
                           stdout=subprocess.DEVNULL)
            subprocess.run(command + ["--output", str(second)], cwd=ROOT, env=env, check=True,
                           stdout=subprocess.DEVNULL)
            self.assertEqual(first.read_bytes(), second.read_bytes())
            self.assertNotEqual(subprocess.run(command + ["--output", str(first)], cwd=ROOT, env=env,
                                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode, 0)
            self.assertNotEqual(subprocess.run([sys.executable, "-O",
                                                "src/typeb/rowmotion/triangular_layer_transport.py",
                                                "--max-n", "2", "--formula-max-n", "2"],
                                               cwd=ROOT, env=env, stdout=subprocess.DEVNULL,
                                               stderr=subprocess.DEVNULL).returncode, 0)
        for n in range(5, 9):
            chains = tri.canonical_chains(n)
            self.assertEqual(chains[2], bt.third_chain(n))
            self.assertEqual(chains[3], fs.defect_three_chain(n))
            five = fs.five_chains(n)
            self.assertEqual(chains[:3], five[:3])
            self.assertEqual(chains[3], five[4])
            for p in chains[-1]:
                self.assertEqual(gsp.root_filter_partition(n, gsp.path_from_partition(n, p)), p)


if __name__ == "__main__":
    unittest.main()
