#!/usr/bin/env python3
"""第 66 轮：全路径首部分饱和链、高位接口与唯一最长弦障碍。"""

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
from pathlib import Path
from unittest import mock

from typeb.core import research
from typeb.rowmotion import global_first_part_chains as gfc

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/global-first-part-chains.json"
COMMITTED_HASH = "c081cbb0c7bb5ebed937f244becc40c95447d6a0b38b8ecc64fe97a9d701e78d"
MODULE = ROOT / "src/typeb/rowmotion/global_first_part_chains.py"


def independent_alpha(partition):
    return sum(partition[::2]) - sum(partition[1::2])


def independent_shifted(partition):
    return frozenset((row, row + offset)
                     for row, part in enumerate(partition) for offset in range(part))


def independent_fitted(n):
    """Generate staircase-fitted strict partitions without module code."""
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


def independent_strict_partitions(size):
    if size == 0:
        return [()]
    out = []

    def visit(remaining, minimum, prefix):
        if remaining == 0:
            out.append(tuple(reversed(prefix)))
            return
        for part in range(minimum, remaining + 1):
            visit(remaining - part, part + 1, prefix + (part,))

    visit(size, 1, ())
    return out


def independent_grouped_chains(n):
    grouped = collections.defaultdict(list)
    for partition in independent_fitted(n):
        tail = partition[1:] if len(partition) >= 2 else ()
        grouped[tail].append(partition)
    for members in grouped.values():
        members.sort(key=sum)
    return dict(grouped)


def independent_path_partition(n, word):
    """Read root-filter row lengths directly from an actual path word."""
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
        raise ValueError((n, word, partition, "shifted diagram mismatch"))
    return partition


class RoundSixtySixTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.analysis = gfc.build_analysis(6, 12)

    def test_independent_cover_and_tail_staircase_equivalence(self):
        for n in range(1, 8):
            partitions = independent_fitted(n)
            self.assertEqual(len(partitions), math.comb(2 * n, n))
            grouped = independent_grouped_chains(n)
            self.assertEqual(set(grouped), set(independent_fitted(n - 1)))
            self.assertEqual(len(grouped), math.comb(2 * n - 2, n - 1))
            for tail, members in grouped.items():
                self.assertEqual(gfc.chain_members(n, tail), members, (n, tail))
            flattened = [partition for members in grouped.values() for partition in members]
            self.assertEqual(len(flattened), len(set(flattened)))
            self.assertEqual(set(flattened), set(partitions))
            for partition in partitions:
                tail, k = gfc.chain_decompose(n, partition)
                self.assertEqual(grouped[tail][k], partition)

    def test_lengths_endpoints_and_area_alpha_invariant(self):
        for n in range(1, 9):
            N = n * n
            for tail in independent_fitted(n - 1):
                members = gfc.chain_members(n, tail)
                length = 2 * n if not tail else 2 * n - 1 - tail[0]
                self.assertEqual(len(members), length)
                r = sum(tail[::2])
                u = 0 if not tail else tail[0] + 1 - independent_alpha(tail)
                v = 0 if not tail else sum(tail) + tail[0] + 1
                self.assertEqual(v - u, 2 * r)
                for k, partition in enumerate(members):
                    self.assertEqual(sum(partition), v + k)
                    self.assertEqual(independent_alpha(partition), u + k)
                    self.assertEqual(N - sum(partition) + independent_alpha(partition),
                                     N - 2 * r)
                end = members[-1]
                self.assertEqual(end, (2 * n - 1,) + tail if tail else (2 * n - 1,))
                self.assertEqual(sum(end), 2 * n - 1 + sum(tail))
                self.assertEqual(independent_alpha(end), 2 * n - 1 - independent_alpha(tail))
                self.assertEqual(N - sum(end), (n - 1) ** 2 - sum(tail))

    def test_every_shifted_edge_is_an_independent_one_cell_cover(self):
        edges = 0
        for n in range(1, 8):
            for tail in independent_fitted(n - 1):
                members = gfc.chain_members(n, tail)
                for before, after in zip(members, members[1:]):
                    old = independent_shifted(before)
                    new = independent_shifted(after)
                    self.assertLess(old, new)
                    self.assertEqual(len(new - old), 1)
                    expected_first = before[0] if before else 0
                    self.assertEqual(new - old, {(0, expected_first)})
                    edges += 1
        self.assertEqual(edges, 3431)

    def test_high_segments_post_high_growth_and_outside_count(self):
        for n in range(1, 9):
            high_chains = 0
            high_vertices = 0
            post_high = 0
            tails = independent_fitted(n - 1)
            for tail in tails:
                members = gfc.chain_members(n, tail)
                high = [partition for partition in members if sum(partition) < 2 * n]
                v = 0 if not tail else sum(tail) + tail[0] + 1
                self.assertEqual(len(high), max(0, 2 * n - v))
                if high:
                    high_chains += 1
                    high_vertices += len(high)
                    self.assertEqual(sum(high[-1]), 2 * n - 1)
                    self.assertEqual(len(members) - len(high), sum(tail))
                    post_high += sum(tail)
            boundary_count = len(independent_strict_partitions(2 * n - 1))
            self.assertEqual(high_chains, boundary_count)
            self.assertEqual(len(tails) - high_chains,
                             math.comb(2 * n - 2, n - 1) - boundary_count)
            row = self.analysis["chain_regression"]["orders"][n - 1] if n <= 6 else None
            if row is not None:
                self.assertEqual(row["high_area_paths_checked"], high_vertices)
                self.assertEqual(row["high_area_chains_checked"], high_chains)
                self.assertEqual(row["post_high_vertices_on_intersecting_chains"], post_high)

    def test_actual_path_cover_and_root_ideal_saturation(self):
        for n in range(1, 6):
            actual = {}
            for word in research.enumerate_paths(n):
                partition = independent_path_partition(n, word)
                self.assertNotIn(partition, actual)
                actual[partition] = word
            generated = {}
            for tail in independent_fitted(n - 1):
                members = gfc.chain_members(n, tail)
                previous_word = None
                for partition in members:
                    self.assertIn(partition, actual)
                    word = actual[partition]
                    self.assertNotIn(partition, generated)
                    generated[partition] = word
                    self.assertEqual(research.area(word), n * n - sum(partition))
                    if previous_word is not None:
                        before = research.path_cells(previous_word)
                        after = research.path_cells(word)
                        self.assertLess(after, before)
                        self.assertEqual(len(before - after), 1)
                        self.assertEqual(research.area(previous_word) - research.area(word), 1)
                    previous_word = word
            self.assertEqual(set(generated), set(actual))
            self.assertEqual(generated[()], "N" * (2 * n))
            self.assertEqual(generated[tuple(range(2 * n - 1, 0, -2))], "NE" * n)

    def test_aggregate_counts_and_explicit_examples(self):
        regression = self.analysis["chain_regression"]
        self.assertEqual(regression["paths_checked"], 1274)
        self.assertEqual(regression["chains_checked"], 351)
        self.assertEqual(regression["saturated_actual_path_edges_checked"], 923)
        for row in regression["orders"]:
            n = row["n"]
            self.assertEqual(row["paths_checked"], math.comb(2 * n, n))
            self.assertEqual(row["chains_checked"], math.comb(2 * n - 2, n - 1))
            self.assertEqual(row["saturated_actual_path_edges_checked"],
                             math.comb(2 * n, n) - math.comb(2 * n - 2, n - 1))
            self.assertTrue(row["round58_high_segments_preserved_exactly"])
        self.assertEqual(gfc.chain_members(3, ()),
                         [(), (1,), (2,), (3,), (4,), (5,)])
        self.assertEqual(gfc.chain_members(3, (3, 1)), [(4, 3, 1), (5, 3, 1)])
        self.assertEqual(gfc.chain_decompose(3, (5, 3, 1)), ((3, 1), 1))
        five = gfc.chain_regression(5)["orders"][-1]
        self.assertEqual(five["chains_checked"], 70)
        self.assertEqual(five["high_area_chains_checked"], 8)
        self.assertEqual(five["chains_entirely_outside_high_area"], 62)
        self.assertEqual(five["post_high_vertices_on_intersecting_chains"], 22)

    def test_chain_polynomial_against_direct_two_variable_enumeration(self):
        for n in range(1, 8):
            N = n * n
            direct = collections.Counter(
                (N - sum(partition), independent_alpha(partition))
                for partition in independent_fitted(n)
            )
            from_chains = collections.Counter()
            for tail in independent_fitted(n - 1):
                u = 0 if not tail else tail[0] + 1 - independent_alpha(tail)
                v = 0 if not tail else sum(tail) + tail[0] + 1
                length = 2 * n if not tail else 2 * n - 1 - tail[0]
                for k in range(length):
                    from_chains[N - v - k, u + k] += 1
            self.assertEqual(from_chains, direct, n)
            self.assertEqual(sum(from_chains.values()), math.comb(2 * n, n))

    def test_unique_longest_string_obstruction(self):
        for n in range(2, 51):
            row = gfc.longest_string_obstruction(n)
            zero_tail = tuple(range(2 * n - 3, 0, -2))
            self.assertEqual(tuple(row["zero_area_chain_tail"]), zero_tail)
            self.assertEqual(row["highest_area_chain_length"], 2 * n)
            self.assertEqual(row["zero_area_chain_length"], 2)
            self.assertEqual(row["target_unique_longest_string_length"], n * n + 1)
            self.assertTrue(row["endpoint_chains_are_distinct"])
            self.assertTrue(row["highest_chain_is_too_short"])
            self.assertTrue(row["zero_chain_is_too_short"])
            self.assertFalse(row["chain_gluing_or_other_statistics_excluded"])
            self.assertFalse(row["C002_proved_or_disproved_by_this_obstruction"])
        self.assertEqual(gfc.chain_members(1, ()), [(), (1,)])
        with self.assertRaises(gfc.VerificationError):
            gfc.longest_string_obstruction(1)

    def test_committed_hash_deterministic_verification_and_tampering(self):
        self.assertTrue(WITNESS.is_file())
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        summary = gfc.verify_witness(WITNESS)
        self.assertEqual(summary["orders_checked"], [1, 8])
        self.assertEqual(summary["direct_paths_checked"], 17576)
        self.assertEqual(summary["global_chains_checked"], 4707)
        self.assertEqual(summary["saturated_actual_path_edges_checked"], 12869)
        self.assertEqual(summary["high_area_paths_checked"], 349)
        self.assertEqual(summary["high_area_chains_checked"], 76)
        self.assertEqual(summary["post_high_vertices_checked"], 324)
        self.assertTrue(summary["complete_saturated_path_chain_decomposition"])
        self.assertFalse(summary["complete_target_string_decomposition"])
        raw = json.loads(WITNESS.read_text(encoding="utf-8"))
        mutations = [
            lambda value: value["chain_regression"]["orders"][3]
                         ["chain_summaries"][0].update(length=1),
            lambda value: value["chain_regression"]["orders"][5]
                         .update(high_area_chains_checked=0),
            lambda value: value["longest_string_obstructions"][2]
                         .update(endpoint_chains_are_distinct=False),
            lambda value: value["metadata"].update(C002_proved=True),
        ]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "tampered.json"
            for mutate in mutations:
                changed = copy.deepcopy(raw)
                mutate(changed)
                path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n",
                                encoding="utf-8")
                with self.assertRaises(gfc.VerificationError):
                    gfc.verify_witness(path)

    def test_build_and_verifier_are_target_and_solver_isolated(self):
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        for function_name in ("build_analysis", "verify_witness"):
            function = next(node for node in tree.body
                            if isinstance(node, ast.FunctionDef) and node.name == function_name)
            called = {node.func.id if isinstance(node.func, ast.Name) else node.func.attr
                      for node in ast.walk(function)
                      if isinstance(node, ast.Call) and
                      isinstance(node.func, (ast.Name, ast.Attribute))}
            self.assertNotIn("load_targets", called)
            self.assertNotIn("target_audit", called)
        source = MODULE.read_text(encoding="utf-8")
        for forbidden in ("data/polynomials.json", "load_targets(", "linprog(", "milp("):
            self.assertNotIn(forbidden, source)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "isolated.json"
            with mock.patch.object(research, "load_targets",
                                   side_effect=AssertionError("main build read a target")):
                isolated = gfc.build_analysis(4, 8)
                path.write_text(json.dumps(isolated, ensure_ascii=False, indent=2) + "\n",
                                encoding="utf-8")
                gfc.verify_witness(path)
        metadata = self.analysis["metadata"]
        self.assertFalse(metadata["target_file_read_by_build_or_verify"])
        self.assertFalse(metadata["solver_used_by_build_or_verify"])
        self.assertFalse(metadata["raw_chains_can_be_complete_target_string_decomposition"])
        self.assertFalse(metadata["complete_target_string_decomposition_constructed"])
        self.assertFalse(metadata["C002_proved"])
        self.assertFalse(metadata["C002_disproved"])
        self.assertFalse(metadata["original_problem_solved"])

    def test_invalid_inputs_and_explicit_checks(self):
        invalid_calls = [
            lambda: gfc.validate_order(0),
            lambda: gfc.validate_order(True),
            lambda: gfc.chain_members(1, (1,)),
            lambda: gfc.chain_members(3, (5,)),
            lambda: gfc.chain_members(3, (2, 2)),
            lambda: gfc.chain_members(3, [2, 1]),
            lambda: gfc.chain_decompose(3, (7,)),
            lambda: gfc.chain_decompose(3, (3, 3)),
            lambda: gfc.chain_decompose(3, [3, 1]),
            lambda: gfc.chain_summary(2, (3, 1)),
            lambda: gfc.longest_string_obstruction(1),
            lambda: gfc.chain_regression(0),
            lambda: gfc.chain_regression(10),
            lambda: gfc.build_analysis(0, 10),
            lambda: gfc.build_analysis(4, 1),
            lambda: gfc.build_analysis(10, 40),
        ]
        for call in invalid_calls:
            with self.assertRaises(ValueError):
                call()

    def test_cli_determinism_optimized_mode_and_overwrite_refusal(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "round66.json"
            command = [sys.executable, "src/typeb/rowmotion/global_first_part_chains.py",
                       "--max-n", "3", "--obstruction-max-n", "6",
                       "--output", str(output)]
            env = dict(__import__("os").environ)
            env["PYTHONPATH"] = "src"
            first = subprocess.run(command, cwd=ROOT, env=env, text=True,
                                   capture_output=True, check=False)
            self.assertEqual(first.returncode, 0, first.stderr)
            initial = output.read_bytes()
            second = subprocess.run(command + ["--force"], cwd=ROOT, env=env, text=True,
                                    capture_output=True, check=False)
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
            [sys.executable, "-O", "src/typeb/rowmotion/global_first_part_chains.py",
             "--verify", str(WITNESS)], cwd=ROOT, env=env, text=True,
            capture_output=True, check=False)
        self.assertNotEqual(optimized.returncode, 0)


if __name__ == "__main__":
    unittest.main()
