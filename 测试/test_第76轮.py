#!/usr/bin/env python3
"""Independent Round-76 tests for arbitrary-order third-layer double transport."""

from __future__ import annotations

import ast
import copy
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
from typeb.rowmotion import third_layer_double_transport as td
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/third-layer-double-transport.json"
COMMITTED_HASH = "5d40598be4ba80fedbfa3ef4abeed500cbd3b3a01ec97beb294b46451f14fd88"
COMMITTED_BYTES = 504405


def independent_defect(n, partition):
    return min(sum(partition[1::2]), 2 * n - 1 - partition[0])


def independent_fitted(n, partition):
    return (type(partition) is tuple and 1 <= len(partition) <= n and
            all(type(x) is int and x > 0 for x in partition) and
            all(partition[i] > partition[i + 1] for i in range(len(partition) - 1)) and
            all(x <= 2 * n - 1 - 2 * i for i, x in enumerate(partition)))


def independent_apply(n, partition, action):
    assert independent_fitted(n, partition)
    assert type(action) is int and 1 <= action <= len(partition) + 1
    row = list(partition)
    if action == len(partition) + 1:
        row.append(1)
    else:
        row[action - 1] += 1
    child = tuple(row)
    assert independent_fitted(n, child)
    assert sum(child) == sum(partition) + 1
    return child


BASE_SECOND = {
    6: [2, 3, 3, 2, 4, 4, 3, 4, 2, 5, 3, 5, 4, 2, 3, 6, 4],
    7: [2, 3, 3, 2, 4, 4, 3, 4, 2, 5, 5, 3, 4, 5, 2,
        6, 3, 6, 4, 5, 6, 2, 3, 4, 2, 3, 7, 4],
}


def independent_actions(n, label):
    if label == (3,):
        out = []
        for k in range(4, n):
            out += [k] + list(range(2, k + 1))
        for j in range(n, 4, -1):
            out += [2, j] + list(range(3, j - 1))
        return out
    if n in BASE_SECOND:
        return list(BASE_SECOND[n])
    out = [2, 3, 3, 2]
    for k in range(4, n - 1):
        out += [k, k] + list(range(3, k + 1)) + [2]
    out += [n - 1, 3, n - 1] + list(range(4, n)) + [2]
    out += list(range(3, n - 1))
    for m in list(range(n - 3, 5, -1)) + [4]:
        out += list(range(2, m + 1))
    return out + [2, 3, n, 4]


def independent_chain(n, label):
    p = (4, 3, 2) if label == (3,) else (4, 3, 1)
    out = [p]
    for _ in range(2 * n - 8):
        p = independent_apply(n, p, 1)
        out.append(p)
    for action in independent_actions(n, label):
        p = independent_apply(n, p, action)
        out.append(p)
    for action in ([1, 1, 1, 2] if label == (3,) else [1, 1, 1, 2, 2]):
        p = independent_apply(n, p, action)
        out.append(p)
    return out


def independent_extremal(n, d):
    return tuple(2 * n - d - i if i <= d else 2 * n + 1 - 2 * i
                 for i in range(1, n + 1))


def independent_target(n, label):
    row = list(independent_extremal(n, 3))
    row[3 if label == (3,) else 4] -= 1
    return tuple(row)


def pad(n, p):
    return p + (0,) * (n - len(p))


class Round76Tests(unittest.TestCase):
    def test_01_closed_actions_lengths_and_independent_replay(self):
        for n in range(6, 21):
            for label in ((3,), (2, 1)):
                actions = independent_actions(n, label)
                self.assertEqual(list(td.prefix_actions(n, label)), actions)
                self.assertEqual(len(actions), n * n - 2 * n - 8 + int(label == (2, 1)))
                chain = independent_chain(n, label)
                self.assertEqual(chain, td.third_layer_chain(n, label))
                self.assertEqual(len(chain), n * n - (11 if label == (3,) else 9))
                self.assertEqual(chain[0], (4, 3, 2) if label == (3,) else (4, 3, 1))
                prefix_length = n * n - (15 if label == (3,) else 14)
                self.assertEqual(chain[prefix_length - 1], independent_target(n, label))
                self.assertEqual(sum(chain[-1]), n * n - (3 if label == (3,) else 2))

    def test_02_prefix_defect_and_modification_counts(self):
        for n in range(6, 31):
            counts = []
            for label in ((3,), (2, 1)):
                chain = independent_chain(n, label)
                prefix_length = n * n - (15 if label == (3,) else 14)
                self.assertTrue(all(independent_defect(n, p) == 3
                                    for p in chain[:prefix_length]))
                modified = [p for p in chain if independent_defect(n, p) != 3]
                self.assertEqual(modified, chain[prefix_length:])
                self.assertEqual(len(modified), 4 if label == (3,) else 5)
                counts.append(len(modified))
            old_hook = tri.canonical_chain(n, 3)
            old_modified = sum(independent_defect(n, p) != 3 for p in old_hook)
            self.assertEqual(old_modified, 5)
            self.assertEqual(old_modified + sum(counts), 14)

    def test_03_synchronized_difference_invariant(self):
        for n in range(6, 31):
            left = independent_chain(n, (3,))
            right = independent_chain(n, (2, 1))
            left = left[:n * n - 15]
            right = right[:n * n - 14]
            a = {sum(p): p for p in left}
            b = {sum(p): p for p in right}
            common = sorted(set(a) & set(b))
            self.assertEqual(common, list(range(9, n * n - 6)))
            for size in common:
                difference = tuple(x - y for x, y in zip(pad(n, a[size]), pad(n, b[size])))
                self.assertEqual(sorted(x for x in difference if x), [-1, 1], (n, size))
            final = tuple(x - y for x, y in zip(pad(n, left[-1]), pad(n, right[-1])))
            expected = [0] * n
            expected[3], expected[4] = -1, 1
            self.assertEqual(list(final), expected)

    def test_04_pairwise_and_complete_old_family_disjointness(self):
        for n in range(6, 13):
            new = [independent_chain(n, label) for label in ((3,), (2, 1))]
            self.assertFalse(set(new[0]) & set(new[1]))
            old = tri.augmented_chains(n)
            for chain in new:
                for old_chain in old:
                    self.assertFalse(set(chain) & set(old_chain), (n, chain[0]))

    def test_05_old_hook_row_count_comparison(self):
        for n in range(7, 25):
            old = {sum(p): p for p in tri.canonical_chain(n, 3)}
            for label in ((3,), (2, 1)):
                prefix = independent_chain(n, label)[:n * n - (15 if label == (3,) else 14)]
                exceptions = []
                for p in prefix:
                    q = old.get(sum(p))
                    if q is not None:
                        self.assertNotEqual(p, q)
                        if len(p) <= len(q):
                            exceptions.append((sum(p), label))
                if label == (3,):
                    self.assertFalse(exceptions)
                else:
                    self.assertEqual(exceptions, [(n * n - 9, (2, 1))])
                    p = next(p for p in prefix if sum(p) == n * n - 9)
                    q = old[n * n - 9]
                    self.assertEqual(p[4], independent_extremal(n, 3)[4] - 1)
                    self.assertEqual(q[4], independent_extremal(n, 3)[4])

    def test_06_higher_boundary_identity_and_second_row_count(self):
        for n in range(6, 41):
            prefixes = [{sum(p): p for p in independent_chain(n, label)}
                        for label in ((3,), (2, 1))]
            for d in range(4, n):
                v = list(independent_extremal(n, d))
                v[0] += d - 3
                v = tuple(v)
                self.assertEqual(independent_defect(n, v), 3)
                size = sum(v)
                difference = tuple(x - y for x, y in
                                   zip(pad(n, prefixes[0][size]), pad(n, v)))
                expected = [0] * n
                expected[1], expected[d] = 1, -1
                self.assertEqual(list(difference), expected, (n, d))
                self.assertLess(len(prefixes[1][size]), n)

    def test_07_terminal_deficiencies_and_formal_string_terms(self):
        for n in range(6, 21):
            N = n * n
            for label in ((3,), (2, 1)):
                chain = independent_chain(n, label)
                suffix = chain[-(5 if label == (3,) else 6):]
                for k, p in enumerate(suffix):
                    delta = tuple(2 * n + 1 - 2 * i for i in range(1, n + 1))
                    actual = tuple(x - y for x, y in zip(delta, pad(n, p)))
                    if label == (3,):
                        expected = [3 - min(k, 3), 2 - int(k == 4), 1, 1] + [0] * (n - 4)
                    else:
                        expected = [3 - min(k, 3), max(0, 3 - k), 1, 0, 1] + [0] * (n - 5)
                        # The second deficiency is 2,2,2,2,1,0.
                        expected[1] = 2 - max(0, k - 3)
                    self.assertEqual(list(actual), expected, (n, label, k))
                length = len(chain)
                entry, end = sum(chain[0]), sum(chain[-1])
                terms = [[N - sum(p), sum(p) - 6] for p in chain]
                expected_terms = [[N - entry - k, N - end + k] for k in range(length)]
                self.assertEqual(terms, expected_terms)
                self.assertEqual((entry + end - N) // 2, 3)

    def test_08_actual_path_covers_and_area(self):
        for n in range(6, 11):
            for label in ((3,), (2, 1)):
                chain = independent_chain(n, label)
                words = [gsp.path_from_partition(n, p) for p in chain]
                for parent, child in zip(words, words[1:]):
                    before, after = research.path_cells(parent), research.path_cells(child)
                    self.assertLess(after, before)
                    self.assertEqual(len(before - after), 1)
                for p, word in zip(chain, words):
                    self.assertEqual(research.area(word), n * n - sum(p))

    def test_09_official_witness_hash_scope_and_content(self):
        data = WITNESS.read_bytes()
        self.assertEqual(len(data), COMMITTED_BYTES)
        self.assertEqual(hashlib.sha256(data).hexdigest(), COMMITTED_HASH)
        raw = json.loads(data)
        self.assertEqual(raw["metadata"]["witness_kind"], "third-layer-double-transport-round76-v1")
        self.assertEqual(raw["generation"]["detailed_chain_orders"], [6, 12])
        self.assertEqual(raw["generation"]["formula_orders"], [6, 80])
        self.assertEqual(raw["summary"]["vertices_in_detailed_new_chains"], 1050)
        self.assertEqual(raw["summary"]["higher_boundary_identities_checked"], 35)
        for key in ("construction_reads_target_coefficients", "target_file_read_by_build_or_verify",
                    "solver_used_by_build_or_verify", "all_stable_layers_constructed",
                    "C002_proved", "C002_disproved", "natural_area_partner_found",
                    "complete_target_string_decomposition", "original_problem_solved"):
            self.assertFalse(raw["metadata"][key])
        self.assertTrue(raw["metadata"]["arbitrary_order_nonhook_chains_constructed"])
        self.assertEqual(raw["metadata"]["arbitrary_order_third_layer_sharp_modifications"], 14)

    def test_10_readonly_reconstruction_and_tamper_rejection(self):
        summary = td.verify_witness(WITNESS)
        self.assertEqual(summary["formula_orders_checked"], [6, 80])
        raw = json.loads(WITNESS.read_text(encoding="utf-8"))
        mutations = [
            lambda x: x["metadata"].__setitem__("original_problem_solved", True),
            lambda x: x["summary"].__setitem__("vertices_in_detailed_new_chains", 1049),
            lambda x: x["detailed_orders"][0]["chains"]["[3]"].__setitem__("modification_count", 3),
            lambda x: x["detailed_orders"][0]["synchronized_differences"]["records"][0]
                      .__setitem__("difference", [0, 0, 0]),
            lambda x: x["detailed_orders"][-1]["higher_boundaries"]["records"][0]
                      .__setitem__("second_prefix_row_count", 12),
            lambda x: x["formula_orders"][-1].__setitem__("B_3_attained", False),
        ]
        with tempfile.TemporaryDirectory() as directory:
            for k, mutate in enumerate(mutations):
                changed = copy.deepcopy(raw)
                mutate(changed)
                path = Path(directory) / f"tampered-{k}.json"
                path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
                with self.assertRaises(Exception, msg=f"tamper {k}"):
                    td.verify_witness(path)

    def test_11_invalid_inputs_no_assert_and_target_solver_isolation(self):
        for n, label in ((5, (3,)), (6, (4,)), (6, [3]), (6.0, (3,)), (True, (3,))):
            with self.assertRaises(Exception):
                td.validate_scope(n, label)
        with self.assertRaises(Exception):
            td.apply_action(6, (4, 3, 2, 1), 4)
        with self.assertRaises(Exception):
            td.build_analysis(5, 10)
        source = (ROOT / "src/typeb/rowmotion/third_layer_double_transport.py").read_text(encoding="utf-8")
        tree = ast.parse(source)
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        for forbidden in ("load_targets", "target_audit", "polynomials.json", "milp", "greedy"):
            self.assertNotIn(forbidden, source.lower())
        for name in ("build_analysis", "verify_witness"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == name)
            calls = [node for node in ast.walk(function)
                     if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)]
            self.assertFalse(any(node.func.attr in ("load_targets", "target_audit") for node in calls))

    def test_12_cli_determinism_overwrite_and_optimized_refusal(self):
        env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
        with tempfile.TemporaryDirectory() as directory:
            first = Path(directory) / "first.json"
            second = Path(directory) / "second.json"
            command = [sys.executable, "src/typeb/rowmotion/third_layer_double_transport.py",
                       "--max-n", "6", "--formula-max-n", "10"]
            subprocess.run(command + ["--output", str(first)], cwd=ROOT, env=env, check=True,
                           stdout=subprocess.DEVNULL)
            subprocess.run(command + ["--output", str(second)], cwd=ROOT, env=env, check=True,
                           stdout=subprocess.DEVNULL)
            self.assertEqual(first.read_bytes(), second.read_bytes())
            self.assertNotEqual(subprocess.run(command + ["--output", str(first)], cwd=ROOT, env=env,
                                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode, 0)
            verified = subprocess.run([sys.executable,
                                       "src/typeb/rowmotion/third_layer_double_transport.py",
                                       "--verify", str(first)], cwd=ROOT, env=env, check=True,
                                      capture_output=True, text=True)
            self.assertEqual(json.loads(verified.stdout)["formula_orders_checked"], [6, 10])
            self.assertNotEqual(subprocess.run([sys.executable, "-O",
                                                "src/typeb/rowmotion/third_layer_double_transport.py",
                                                "--max-n", "6", "--formula-max-n", "6"],
                                               cwd=ROOT, env=env, stdout=subprocess.DEVNULL,
                                               stderr=subprocess.DEVNULL).returncode, 0)
        official = subprocess.run([sys.executable,
                                   "src/typeb/rowmotion/third_layer_double_transport.py",
                                   "--verify", str(WITNESS)], cwd=ROOT, env=env, check=True,
                                  capture_output=True, text=True)
        self.assertEqual(json.loads(official.stdout)["formula_orders_checked"], [6, 80])


if __name__ == "__main__":
    unittest.main()
