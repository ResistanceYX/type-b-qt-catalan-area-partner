#!/usr/bin/env python3
"""Independent Round-75 tests for the post-extremal census and sharp layers."""

from __future__ import annotations

import ast
import collections
import copy
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from typeb.core import research
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import post_extremal_census as pc
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/post-extremal-census.json"
COMMITTED_HASH = "01f6479af445373fc63d72aaa0bcbefee4055df7463d8a7e7973c5315acaf4c2"
COMMITTED_BYTES = 693445


def independent_defect(n, partition):
    even_sum = sum(partition[1::2])
    width = 2 * n - 1 - (partition[0] if partition else 0)
    return min(even_sum, width)


@lru_cache(maxsize=None)
def independent_fitted(n):
    """Generate all strict fitted partitions by row recursion, independently."""
    out = [()]

    def visit(prefix):
        index = len(prefix)
        if index == n:
            return
        upper = 2 * n - 1 - 2 * index
        if prefix:
            upper = min(upper, prefix[-1] - 1)
        for value in range(1, upper + 1):
            child = prefix + (value,)
            out.append(child)
            visit(child)

    visit(())
    return tuple(out)


def independent_extremal(n, r):
    return tuple(2 * n - r - i if i <= r else 2 * n + 1 - 2 * i
                 for i in range(1, n + 1))


def independent_post_extremal(n, r):
    extremal = independent_extremal(n, r)
    out = []
    for k in range(r + 1, n + 1):
        row = list(extremal)
        row[k - 1] -= 1
        out.append(tuple(value for value in row if value))
    return tuple(out)


def independent_covers(n, partition):
    """Add one ordinary cell, then check strictness and the delta_n bounds."""
    out = []
    for index in range(len(partition) + 1):
        if index == len(partition):
            if len(partition) >= n or (partition and partition[-1] == 1):
                continue
            child = partition + (1,)
        else:
            if index and partition[index - 1] <= partition[index] + 1:
                continue
            row = list(partition)
            row[index] += 1
            child = tuple(row)
        if any(value > 2 * n - 1 - 2 * i for i, value in enumerate(child)):
            continue
        if any(child[i] <= child[i + 1] for i in range(len(child) - 1)):
            continue
        out.append(child)
    return tuple(out)


def euler_partition_totals(maximum):
    sigma = [sum(d for d in range(1, k + 1) if k % d == 0)
             for k in range(maximum + 1)]
    p = [0] * (maximum + 1)
    p[0] = 1
    for r in range(1, maximum + 1):
        p[r] = sum(sigma[k] * p[r - k] for k in range(1, r + 1)) // r
    largest = [0]
    for r in range(1, maximum + 1):
        largest.append(sum(p[r - j * k]
                           for j in range(1, r + 1)
                           for k in range(1, r // j + 1)))
    return p, largest


def independent_bounded_paths(label, budget):
    """Second implementation of the order-five frozen-prefix enumeration."""
    n = 5
    N = n * n
    target_size = N - 7
    a = label[0]
    entry_size = 6 + a
    old = {vertex for chain in tri.augmented_chains(n) for vertex in chain}
    fitted = independent_fitted(n)
    children = {
        partition: tuple(child for child in independent_covers(n, partition)
                         if child not in old and sum(child) <= target_size)
        for partition in fitted
    }
    out = {}

    def visit(path, cost):
        current = path[-1]
        if sum(current) == target_size:
            out[path] = cost
            return
        for child in children[current]:
            new_cost = cost + int(independent_defect(n, child) != 3)
            if new_cost <= budget:
                visit(path + (child,), new_cost)

    for entry in fitted:
        if sum(entry) != entry_size or entry in old:
            continue
        initial = int(independent_defect(n, entry) != 3)
        if initial <= budget:
            visit((entry,), initial)
    return out


class RoundSeventyFiveTests(unittest.TestCase):
    def test_01_independent_post_extremal_census_through_order_eight(self):
        total = 0
        for n in range(2, 9):
            fitted = independent_fitted(n)
            self.assertEqual(set(fitted), set(gsp.fitted_strict_partitions(n)))
            total += len(fitted)
            for r in range(1, n - 1):
                size = n * n - r * (r + 1) // 2 - 1
                actual = tuple(partition for partition in fitted
                               if sum(partition) == size and
                               independent_defect(n, partition) == r)
                expected = independent_post_extremal(n, r)
                self.assertEqual(set(actual), set(expected), (n, r))
                self.assertEqual(len(actual), n - r)
                self.assertEqual(pc.post_extremal_vertices(n, r), expected)
                certificate = pc.census_certificate(n, r)
                self.assertEqual(certificate["vertices"], [list(x) for x in expected])
        self.assertEqual(total, 17574)

    def test_02_candidate_defects_and_deleted_row_parity(self):
        for n in range(2, 31):
            for r in range(1, n - 1):
                extremal = independent_extremal(n, r)
                self.assertGreaterEqual(extremal[1], n - 1)
                self.assertGreaterEqual(n - 1, r + 1)
                self.assertGreaterEqual(sum(extremal[1::2]), r + 1)
                for k, partition in enumerate(independent_post_extremal(n, r), r + 1):
                    self.assertTrue(all(partition[i] > partition[i + 1]
                                        for i in range(len(partition) - 1)))
                    self.assertTrue(all(value <= 2 * n - 1 - 2 * i
                                        for i, value in enumerate(partition)))
                    self.assertLessEqual(len(partition), n)
                    self.assertEqual(independent_defect(n, partition), r)
                    self.assertEqual(sum(partition),
                                     n * n - r * (r + 1) // 2 - 1)
                    if k % 2 == 0:
                        self.assertEqual(sum(partition[1::2]),
                                         sum(extremal[1::2]) - 1)
                    else:
                        self.assertEqual(sum(partition[1::2]), sum(extremal[1::2]))
                for k in range(2, r + 1):
                    row = list(extremal)
                    row[k - 1] -= 1
                    self.assertEqual(row[k - 1], row[k])

    def test_03_strengthened_bounds_by_euler_partition_totals(self):
        p, largest = euler_partition_totals(58)
        for n in range(2, 61):
            formula = pc.formula_order_certificate(n)
            direct_sum = 0
            direct_plus = 0
            direct_frozen = 0
            direct_frozen_plus = 0
            for r, row in zip(range(1, n - 1), formula["layers"]):
                T = r * (r + 1) // 2
                B = (T + 1) * p[r] - largest[r] - 1
                correction = max(0, p[r] - n + r)
                frozen = (T + 1) * (p[r] - 1) + 1 - largest[r]
                self.assertEqual((row["B_r"], row["post_extremal_correction"],
                                  row["B_r_plus"], row["frozen_delta_r"],
                                  row["frozen_delta_r_plus"]),
                                 (B, correction, B + correction,
                                  frozen, frozen + correction))
                self.assertEqual(row["B_r_attainable_necessary_condition"],
                                 n >= r + p[r])
                direct_sum += B
                direct_plus += B + correction
                direct_frozen += frozen
                direct_frozen_plus += frozen + correction
            self.assertEqual(formula["sum_B_r"], direct_sum)
            self.assertEqual(formula["sum_B_r_plus"], direct_plus)
            self.assertEqual(formula["sum_frozen_delta_r"], direct_frozen)
            self.assertEqual(formula["sum_frozen_delta_r_plus"], direct_frozen_plus)

    def test_04_minimum_stable_order_and_third_layer_values(self):
        p, _ = euler_partition_totals(30)
        for r in range(3, 29):
            row = pc.strengthened_layer_bound(r + 2, r)
            self.assertEqual(row["post_extremal_old_defect_vertices"], 2)
            self.assertEqual(row["post_extremal_correction"], p[r] - 2)
            self.assertGreater(row["B_r_plus"], row["B_r"])
            self.assertFalse(row["B_r_attainable_necessary_condition"])
        five = pc.strengthened_layer_bound(5, 3)
        six = pc.strengthened_layer_bound(6, 3)
        self.assertEqual((five["B_r"], five["B_r_plus"],
                          five["frozen_delta_r"], five["frozen_delta_r_plus"]),
                         (14, 15, 9, 10))
        self.assertEqual((six["B_r"], six["B_r_plus"],
                          six["frozen_delta_r"], six["frozen_delta_r_plus"]),
                         (14, 14, 9, 9))

    def test_05_explicit_chains_independent_geometry_and_strings(self):
        expected = {
            5: {"[3]": (14, 7, (5, 3, 1), (9, 7, 4, 2)),
                "[2, 1]": (16, 5, (4, 3, 1), (9, 6, 5, 2, 1))},
            6: {"[3]": (25, 4, (4, 3, 2), (11, 8, 6, 4, 3, 1)),
                "[2, 1]": (27, 5, (4, 3, 1), (11, 9, 6, 5, 2, 1))},
        }
        for n in (5, 6):
            result = pc.explicit_third_layer(n)
            N = n * n
            old_sets = [set(chain) for chain in tri.augmented_chains(n)]
            new_sets = []
            for label, row in result["chains"].items():
                length, modifications, entry, end = expected[n][label]
                vertices = tuple(tuple(vertex) for vertex in row["vertices"])
                a = 3 if label == "[3]" else 2
                v = 6 + a
                e = N - a
                self.assertEqual((len(vertices), row["modification_count"],
                                  vertices[0], vertices[-1]),
                                 (length, modifications, entry, end))
                self.assertEqual((sum(vertices[0]), sum(vertices[-1])), (v, e))
                self.assertEqual(len(vertices), e - v + 1)
                self.assertEqual(len(vertices), len(set(vertices)))
                for parent, child in zip(vertices, vertices[1:]):
                    self.assertIn(child, independent_covers(n, parent))
                for index, vertex in enumerate(vertices):
                    self.assertIn(vertex, independent_fitted(n))
                    word = gsp.path_from_partition(n, vertex)
                    self.assertEqual(research.area(word), N - sum(vertex))
                    self.assertEqual(row["terms"][index],
                                     [N - v - index, a + index])
                defects = [independent_defect(n, vertex) for vertex in vertices]
                self.assertEqual(defects, row["old_defects"])
                self.assertEqual(sum(defect != 3 for defect in defects), modifications)
                current = set(vertices)
                new_sets.append(current)
                for old in old_sets:
                    self.assertFalse(current & old, (n, label))
            self.assertFalse(new_sets[0] & new_sets[1])
            self.assertEqual(result["old_hook_modifications"], 5)
            self.assertEqual(result["total_third_layer_modifications"],
                             17 if n == 5 else 14)

    def test_06_order_five_baseline_and_extra_cost_decomposition(self):
        result = pc.explicit_third_layer(5)
        extras = {}
        baselines = {}
        for label, row in result["chains"].items():
            vertices = [tuple(vertex) for vertex in row["vertices"]]
            split = next(i for i, vertex in enumerate(vertices) if sum(vertex) == 18)
            prefix = vertices[:split + 1]
            suffix = vertices[split + 1:]
            self.assertEqual([sum(vertex) for vertex in prefix],
                             list(range(sum(prefix[0]), 19)))
            extras[label] = sum(independent_defect(5, vertex) != 3
                                for vertex in prefix)
            baselines[label] = sum(independent_defect(5, vertex) != 3
                                   for vertex in suffix)
            self.assertEqual(row["modification_count"],
                             extras[label] + baselines[label])
        self.assertEqual(extras, {"[3]": 3, "[2, 1]": 0})
        self.assertEqual(baselines, {"[3]": 4, "[2, 1]": 5})
        self.assertEqual(5 + sum(baselines.values()), 14)
        self.assertEqual(5 + sum(baselines.values()) + sum(extras.values()), 17)

    def test_07_independent_budget_two_enumeration_and_no_pairs(self):
        for label in ((3,), (2, 1)):
            independent = independent_bounded_paths(label, 2)
            saved = pc._bounded_internal_paths(5, label, 2)
            saved_dict = {row["vertices"]: row["cost"] for row in saved}
            self.assertEqual(len(saved), len(saved_dict))
            self.assertEqual(independent, saved_dict)
            self.assertEqual(len(saved), 195)
            self.assertEqual(collections.Counter(independent.values()),
                             {0: 29, 1: 35, 2: 131})
        left = independent_bounded_paths((3,), 2)
        right = independent_bounded_paths((2, 1), 2)
        pairs = [(a, b) for a, ca in left.items() for b, cb in right.items()
                 if ca + cb <= 2 and not set(a) & set(b)]
        self.assertEqual(pairs, [])

    def test_08_independent_budget_three_minimum_and_six_order_sharpness(self):
        left = independent_bounded_paths((3,), 3)
        right = independent_bounded_paths((2, 1), 3)
        disjoint_costs = [ca + cb for a, ca in left.items()
                          for b, cb in right.items() if not set(a) & set(b)]
        self.assertTrue(disjoint_costs)
        self.assertEqual(min(disjoint_costs), 3)
        five = pc.order_five_sharpness()
        self.assertEqual(five["disjoint_pairs_with_at_most_two_internal_extra_modifications"], 0)
        self.assertEqual(five["sharp_frozen_augmented_third_layer_modifications"], 17)
        six = pc.explicit_third_layer(6)
        self.assertEqual(six["total_third_layer_modifications"], 14)
        self.assertEqual(six["total_third_layer_modifications"],
                         pc.strengthened_layer_bound(6, 3)["B_r_plus"])

    def test_09_formal_witness_hash_summary_and_evidence_boundary(self):
        raw = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(WITNESS.stat().st_size, COMMITTED_BYTES)
        metadata = raw["metadata"]
        self.assertEqual(metadata["round"], 75)
        self.assertEqual(metadata["witness_kind"], "post-extremal-census-round75-v1")
        self.assertEqual(raw["generation"]["detailed_census_orders"], [2, 8])
        self.assertEqual(raw["generation"]["formula_orders"], [2, 60])
        for key in ("construction_reads_target_coefficients",
                    "target_file_read_by_build_or_verify",
                    "solver_used_by_build_or_verify",
                    "arbitrary_order_nonhook_chains_constructed",
                    "general_B_r_plus_proved_sharp", "C002_proved", "C002_disproved",
                    "natural_area_partner_found", "complete_target_string_decomposition",
                    "original_problem_solved"):
            self.assertFalse(metadata[key])
        summary = raw["summary"]
        self.assertEqual(summary["census_layers_checked"], 21)
        self.assertEqual(summary["fitted_vertices_exhausted"], 17574)
        self.assertEqual(summary["order_five_path_counts"], {"[3]": 195, "[2, 1]": 195})
        self.assertEqual(summary["order_five_sharp_modifications"], 17)
        self.assertEqual(summary["order_six_sharp_modifications"], 14)

    def test_10_readonly_reconstruction_and_six_tamper_rejections(self):
        summary = pc.verify_witness(WITNESS)
        self.assertEqual(summary["formula_orders_checked"], [2, 60])
        raw = json.loads(WITNESS.read_text(encoding="utf-8"))
        mutations = [
            lambda x: x["metadata"].__setitem__("original_problem_solved", True),
            lambda x: x["summary"].__setitem__("order_five_sharp_modifications", 16),
            lambda x: x["order_five_sharpness"]["internal_path_counts"].__setitem__("[3]", 194),
            lambda x: x["detailed_census"][-1].__setitem__("old_defect_vertex_count", 0),
            lambda x: x["order_six_explicit_third_layer"]["chains"]["[3]"]
                      .__setitem__("modification_count", 3),
            lambda x: x["formula_orders"][-1].__setitem__(
                "sum_B_r_plus", x["formula_orders"][-1]["sum_B_r_plus"] + 1),
        ]
        with tempfile.TemporaryDirectory() as directory:
            for k, mutate in enumerate(mutations):
                changed = copy.deepcopy(raw)
                mutate(changed)
                path = Path(directory) / f"tampered-{k}.json"
                path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
                with self.assertRaises(Exception, msg=f"tamper {k}"):
                    pc.verify_witness(path)

    def test_11_invalid_inputs_no_assert_and_target_solver_isolation(self):
        for n, r in ((1, 1), (5, 0), (5, 4), (5.0, 3), (5, True)):
            with self.assertRaises(Exception):
                pc.validate_scope(n, r)
        with self.assertRaises(Exception):
            pc.explicit_third_layer(4)
        with self.assertRaises(Exception):
            pc._bounded_internal_paths(5, (3,), 3)
        with self.assertRaises(Exception):
            pc.build_analysis(5, 10)
        source = (ROOT / "src/typeb/rowmotion/post_extremal_census.py").read_text(encoding="utf-8")
        tree = ast.parse(source)
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        self.assertNotIn("load_targets", source)
        self.assertNotIn("target_audit", source)
        self.assertNotIn("polynomials.json", source)
        self.assertNotIn("milp", source.lower())
        for name in ("build_analysis", "verify_witness"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            calls = [node for node in ast.walk(function)
                     if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)]
            self.assertFalse(any(node.func.attr in ("load_targets", "target_audit")
                                 for node in calls))

    def test_12_cli_determinism_verification_overwrite_and_optimized_refusal(self):
        env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
        with tempfile.TemporaryDirectory() as directory:
            first = Path(directory) / "first.json"
            second = Path(directory) / "second.json"
            command = [sys.executable, "src/typeb/rowmotion/post_extremal_census.py",
                       "--max-n", "6", "--formula-max-n", "10"]
            subprocess.run(command + ["--output", str(first)], cwd=ROOT, env=env, check=True,
                           stdout=subprocess.DEVNULL)
            subprocess.run(command + ["--output", str(second)], cwd=ROOT, env=env, check=True,
                           stdout=subprocess.DEVNULL)
            self.assertEqual(first.read_bytes(), second.read_bytes())
            self.assertNotEqual(subprocess.run(command + ["--output", str(first)], cwd=ROOT, env=env,
                                               stdout=subprocess.DEVNULL,
                                               stderr=subprocess.DEVNULL).returncode, 0)
            verified = subprocess.run([sys.executable,
                                       "src/typeb/rowmotion/post_extremal_census.py",
                                       "--verify", str(first)], cwd=ROOT, env=env, check=True,
                                      capture_output=True, text=True)
            self.assertEqual(json.loads(verified.stdout)["formula_orders_checked"], [2, 10])
            self.assertNotEqual(subprocess.run([sys.executable, "-O",
                                                "src/typeb/rowmotion/post_extremal_census.py",
                                                "--max-n", "6", "--formula-max-n", "6"],
                                               cwd=ROOT, env=env, stdout=subprocess.DEVNULL,
                                               stderr=subprocess.DEVNULL).returncode, 0)
        official = subprocess.run([sys.executable,
                                   "src/typeb/rowmotion/post_extremal_census.py",
                                   "--verify", str(WITNESS)], cwd=ROOT, env=env, check=True,
                                  capture_output=True, text=True)
        self.assertEqual(json.loads(official.stdout)["formula_orders_checked"], [2, 60])


if __name__ == "__main__":
    unittest.main()
