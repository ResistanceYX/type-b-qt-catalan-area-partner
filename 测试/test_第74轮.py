#!/usr/bin/env python3
"""Independent Round-74 tests for stable partition strings and defect bounds."""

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

from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import five_string_boundary_transport as fs
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import triangular_layer_transport as tri

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/stable-partition-defect-bound.json"
COMMITTED_HASH = "be3f03e54ede7ab13e412c954f616c305c9321461dac8d1f78dab347c2fb2527"
COMMITTED_BYTES = 616789


def independent_partitions(r):
    """Enumerate compositions, then retain nonincreasing ones; no partition DP."""
    if r == 0:
        return [()]
    compositions = [()]
    for _ in range(r - 1):
        compositions = [prefix + (suffix,) for prefix in compositions for suffix in (0, 1)]
    out = []
    for cuts in compositions:
        parts = []
        run = 1
        for cut in cuts:
            if cut:
                parts.append(run)
                run = 1
            else:
                run += 1
        parts.append(run)
        if all(parts[i] >= parts[i + 1] for i in range(len(parts) - 1)):
            out.append(tuple(parts))
    return sorted(out, reverse=True)


def euler_partition_totals(maximum):
    """Independent p(r), A(r): Euler recurrence plus conjugation and part multiplicities."""
    sigma = [sum(d for d in range(1, k + 1) if k % d == 0)
             for k in range(maximum + 1)]
    p = [0] * (maximum + 1)
    p[0] = 1
    for r in range(1, maximum + 1):
        p[r] = sum(sigma[k] * p[r - k] for k in range(1, r + 1)) // r
    # The largest part of lambda is the number of parts of its conjugate.
    # Across all partitions, occurrences of part size j are sum_{k>=1}p(r-jk).
    largest = [0]
    for r in range(1, maximum + 1):
        largest.append(sum(p[r - j * k]
                           for j in range(1, r + 1)
                           for k in range(1, r // j + 1)))
    return p, largest


def independent_defect(n, partition):
    even_sum = sum(partition[1::2])
    width = 2 * n - 1 - (partition[0] if partition else 0)
    return min(even_sum, width)


def independent_extremal(n, r):
    return tuple(2 * n - r - i if i <= r else 2 * n + 1 - 2 * i
                 for i in range(1, n + 1))


def independent_current_labels(n, augmented=False):
    labels = [(1,) * r for r in range(n)]
    if augmented:
        labels.append((2,))
    return labels


class RoundSeventyFourTests(unittest.TestCase):
    def test_01_composition_enumeration_and_partition_dp(self):
        for r in range(13):
            expected = independent_partitions(r)
            self.assertEqual(list(sp.ordinary_partitions(r)), expected)
            totals = sp.partition_totals(r)
            self.assertEqual(totals["partition_counts"][r], len(expected))
            self.assertEqual(totals["largest_part_sums"][r],
                             sum(part[0] if part else 0 for part in expected))
            self.assertEqual(len(expected), len(set(expected)))
            self.assertTrue(all(sum(part) == r for part in expected))

    def test_02_euler_and_conjugation_replay_through_order_sixty(self):
        p, largest = euler_partition_totals(60)
        totals = sp.partition_totals(60)
        self.assertEqual(totals["partition_counts"], p)
        self.assertEqual(totals["largest_part_sums"], largest)
        self.assertEqual(p[:11], [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42])
        self.assertEqual(largest[:9], [0, 1, 3, 6, 12, 20, 35, 54, 86])
        for r in range(1, 59):
            direct = sum(part[0] for part in independent_partitions(r)) if r <= 12 else largest[r]
            self.assertEqual(sp.layer_bound(r)["largest_part_sum"], direct)

    def test_03_stable_parameters_intervals_and_general_range_inequality(self):
        for r in range(13):
            for partition in independent_partitions(r):
                a = partition[0] if partition else 0
                for n in range(max(2, r + 2), r + 7):
                    row = sp.stable_string_parameters(n, partition)
                    N = n * n
                    self.assertEqual((row["m"], row["M"], row["L"]),
                                     (a, N - a - 2 * r, N + 1 - 2 * r - 2 * a))
                    self.assertEqual((row["entry_size"], row["end_size"]),
                                     (2 * r + a, N - a))
                    self.assertEqual(row["L"], row["end_size"] - row["entry_size"] + 1)
                    self.assertEqual(row["entry_size"] + row["end_size"] - N, 2 * r)
                    self.assertEqual(row["simple_defect_required"], r)
                    for j in range(N + 1):
                        self.assertEqual(row["entry_size"] <= N - j <= row["end_size"],
                                         a <= j <= row["M"])
        for n in range(2, 201):
            for r in range(1, n - 1):
                T = r * (r + 1) // 2
                # This is the a=r worst case of M-T_r.
                self.assertGreater(n * n - 3 * r - T, 0)
                self.assertGreaterEqual(n * n - (r * r + 7 * r) // 2, 1)
        with self.assertRaises(Exception):
            sp.stable_string_parameters(5, (1, 1, 1, 1))

    def test_04_independent_near_top_old_defect_census(self):
        for n in range(2, 9):
            fitted = gsp.fitted_strict_partitions(n)
            for r in range(1, n - 1):
                T = r * (r + 1) // 2
                for j in range(1, T + 1):
                    members = [part for part in fitted
                               if sum(part) == n * n - j and independent_defect(n, part) == r]
                    self.assertEqual(len(members), int(j == T), (n, r, j))
                    if j == T:
                        self.assertEqual(members, [independent_extremal(n, r)])
                        self.assertEqual(members, [dtt.extremal_partition(n, r)])

    def test_05_layer_bound_double_count_and_committed_small_values(self):
        expected = [0, 0, 4, 14, 42, 91, 206, 380, 727]
        self.assertEqual([sp.layer_bound(r)["layer_modification_lower_bound"]
                          for r in range(9)], expected)
        for r in range(1, 13):
            partitions = independent_partitions(r)
            T = r * (r + 1) // 2
            threshold_by_string = [list(range(part[0], T)) for part in partitions]
            threshold = sum(map(len, threshold_by_string))
            unique_extremal = len(partitions) - 1
            row = sp.layer_bound(r)
            self.assertEqual(row["threshold_modifications"], threshold)
            self.assertEqual(row["unique_extremal_additional_modifications"], unique_extremal)
            self.assertEqual(row["layer_modification_lower_bound"], threshold + unique_extremal)
            self.assertEqual(threshold + unique_extremal,
                             (T + 1) * len(partitions) - sum(p[0] for p in partitions) - 1)
            for interval, part in zip(threshold_by_string, partitions):
                self.assertNotIn(T, interval)
                self.assertEqual(len(interval), T - part[0])

    def test_06_canonical_missing_inventory_and_actual_chain_parameters(self):
        for n in range(2, 13):
            stable = [part for r in range(n - 1) for part in independent_partitions(r)]
            current = independent_current_labels(n)
            missing = sorted(set(stable) - set(current), key=lambda p: (sum(p), p), reverse=True)
            row = sp.current_family_comparison(n)
            self.assertEqual(row["missing_stable_partitions"], [list(p) for p in missing])
            self.assertEqual(row["missing_stable_chain_count"], len(stable) - (n - 1))
            self.assertEqual(row["current_partitions_outside_stable_range"], [[1] * (n - 1)])
            chains = tri.canonical_chains(n)
            self.assertEqual(len(chains), n)
            for partition, chain in zip(current, chains):
                r = sum(partition)
                a = partition[0] if partition else 0
                self.assertEqual((sum(chain[0]), sum(chain[-1]), len(chain)),
                                 (2 * r + a, n * n - a, n * n + 1 - 2 * r - 2 * a))

    def test_07_augmented_inventory_disjointness_and_legacy_chain(self):
        for n in range(5, 13):
            row = sp.current_family_comparison(n, True)
            stable = [part for r in range(n - 1) for part in independent_partitions(r)]
            current = independent_current_labels(n, True)
            missing = sorted(set(stable) - set(current), key=lambda p: (sum(p), p), reverse=True)
            self.assertEqual(row["missing_stable_partitions"], [list(p) for p in missing])
            self.assertEqual(row["missing_stable_chain_count"], len(stable) - n)
            chains = tri.augmented_chains(n)
            self.assertEqual(chains[-1], fs.alternate_defect_two_chain(n))
            for i, chain in enumerate(chains):
                for previous in chains[:i]:
                    self.assertFalse(set(chain) & set(previous), (n, i))
        self.assertEqual(sp.current_family_comparison(5, True)["missing_stable_partitions"],
                         [[3], [2, 1]])

    def test_08_frozen_completion_delta_and_order_tables(self):
        expected_augmented = {5: 9, 6: 42, 7: 119, 8: 305, 9: 658, 10: 1350}
        for n in range(2, 21):
            formula = sp.formula_order_certificate(n)
            if n <= 8:
                detailed = sp.detailed_order_certificate(n)
                self.assertEqual(formula["stable_modification_lower_bound"],
                                 detailed["stable_modification_lower_bound"])
                self.assertEqual(formula["canonical"]["missing_stable_chain_count"],
                                 detailed["canonical_comparison"]["missing_stable_chain_count"])
            canonical_direct = 0
            augmented_direct = 0
            for r in range(2, n - 1):
                partitions = independent_partitions(r)
                T = r * (r + 1) // 2
                delta = sum(T - part[0] for part in partitions if part != (1,) * r) + len(partitions) - 1
                canonical_direct += delta
                if r >= 3:
                    augmented_direct += delta
                if n >= 5 and r >= 3:
                    saved = sp.current_family_comparison(n, True, check_current_chains=False)
                    layer = next(x for x in saved["frozen_completion_by_layer"] if x["r"] == r)
                    self.assertEqual(layer["additional_modification_lower_bound"], delta)
            self.assertEqual(formula["canonical"]["frozen_completion_additional_modification_lower_bound"],
                             canonical_direct)
            if n >= 5:
                self.assertEqual(formula["augmented"]["frozen_completion_additional_modification_lower_bound"],
                                 augmented_direct)
        for n, expected_value in expected_augmented.items():
            self.assertEqual(sp.current_family_comparison(n, True)
                             ["frozen_completion_additional_modification_lower_bound"], expected_value)

    def test_09_formal_witness_hash_summary_and_evidence_boundary(self):
        raw = json.loads(WITNESS.read_text(encoding="utf-8"))
        self.assertEqual(hashlib.sha256(WITNESS.read_bytes()).hexdigest(), COMMITTED_HASH)
        self.assertEqual(WITNESS.stat().st_size, COMMITTED_BYTES)
        self.assertEqual(raw["round"], 74)
        self.assertEqual(raw["generation"]["detailed_orders"], [2, 8])
        self.assertEqual(raw["generation"]["formula_orders"], [2, 60])
        self.assertFalse(raw["generation"]["reads_saved_target"])
        self.assertFalse(raw["generation"]["calls_solver"])
        summary = raw["summary"]
        self.assertEqual(summary["stable_modification_lower_bound_at_maximum_detailed_order"], 357)
        self.assertEqual(summary["stable_chain_count_at_maximum_formula_order"], 4841062)
        self.assertEqual(summary["stable_modification_lower_bound_at_maximum_formula_order"], 6818610633)
        self.assertEqual(summary["canonical_missing_at_maximum_formula_order"], 4841003)
        self.assertEqual(summary["augmented_missing_at_maximum_formula_order"], 4841002)
        for key in ("general_stable_family_constructed", "general_bound_proved_sharp",
                    "C002_proved", "natural_area_partner_found",
                    "complete_target_string_decomposition", "original_problem_solved"):
            self.assertFalse(summary[key])
        self.assertTrue(raw["detailed_orders"][-1]["canonical_comparison"]
                        ["outside_range_is_not_a_target_counterexample"])

    def test_10_readonly_reconstruction_and_six_tamper_rejections(self):
        summary = sp.verify_witness(WITNESS)
        self.assertEqual(summary["maximum_formula_order"], 60)
        raw = json.loads(WITNESS.read_text(encoding="utf-8"))
        mutations = [
            lambda x: x["summary"].__setitem__("C002_proved", True),
            lambda x: x["summary"].__setitem__("stable_chain_count_at_maximum_formula_order", 4841063),
            lambda x: x["detailed_orders"][-1]["layers"][0]["summary"].__setitem__(
                "layer_modification_lower_bound", 1),
            lambda x: x["detailed_orders"][-1]["layers"][-1]["strings"][0].__setitem__("end_size", 0),
            lambda x: x["detailed_orders"][-1]["canonical_comparison"].__setitem__(
                "missing_stable_chain_count", 24),
            lambda x: x.__setitem__("analysis_digest", "0" * 64),
        ]
        with tempfile.TemporaryDirectory() as directory:
            for k, mutate in enumerate(mutations):
                changed = copy.deepcopy(raw)
                mutate(changed)
                path = Path(directory) / f"tampered-{k}.json"
                path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
                with self.assertRaises(Exception, msg=f"tamper {k}"):
                    sp.verify_witness(path)

    def test_11_invalid_inputs_no_assert_and_target_solver_isolation(self):
        for value in (0, 1, -2, 2.0, True):
            with self.assertRaises(Exception):
                sp.validate_order(value)
        for value in (-1, 1.0, True):
            with self.assertRaises(Exception):
                sp.ordinary_partitions(value)
        for partition in ([2, 1], (1, 2), (2, 0), (2, True)):
            with self.assertRaises(Exception):
                sp.validate_partition(partition)
        with self.assertRaises(Exception):
            sp.current_family_comparison(4, True)
        source = (ROOT / "src/typeb/rowmotion/stable_partition_defect_bound.py").read_text(encoding="utf-8")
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
            self.assertFalse(any(node.func.attr in ("load_targets", "target_audit") for node in calls))

    def test_12_cli_determinism_verification_overwrite_and_optimized_refusal(self):
        env = dict(os.environ, PYTHONPATH=str(ROOT / "src"))
        with tempfile.TemporaryDirectory() as directory:
            first = Path(directory) / "first.json"
            second = Path(directory) / "second.json"
            command = [sys.executable, "src/typeb/rowmotion/stable_partition_defect_bound.py",
                       "--max-n", "5", "--formula-max-n", "10"]
            subprocess.run(command + ["--output", str(first)], cwd=ROOT, env=env, check=True,
                           stdout=subprocess.DEVNULL)
            subprocess.run(command + ["--output", str(second)], cwd=ROOT, env=env, check=True,
                           stdout=subprocess.DEVNULL)
            self.assertEqual(first.read_bytes(), second.read_bytes())
            self.assertNotEqual(subprocess.run(command + ["--output", str(first)], cwd=ROOT, env=env,
                                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode, 0)
            verified = subprocess.run([sys.executable,
                                       "src/typeb/rowmotion/stable_partition_defect_bound.py",
                                       "--verify", str(first)], cwd=ROOT, env=env, check=True,
                                      capture_output=True, text=True)
            self.assertEqual(json.loads(verified.stdout)["maximum_formula_order"], 10)
            self.assertNotEqual(subprocess.run([sys.executable, "-O",
                                                "src/typeb/rowmotion/stable_partition_defect_bound.py",
                                                "--max-n", "2", "--formula-max-n", "2"],
                                               cwd=ROOT, env=env, stdout=subprocess.DEVNULL,
                                               stderr=subprocess.DEVNULL).returncode, 0)
        official = subprocess.run([sys.executable,
                                   "src/typeb/rowmotion/stable_partition_defect_bound.py",
                                   "--verify", str(WITNESS)], cwd=ROOT, env=env, check=True,
                                  capture_output=True, text=True)
        self.assertEqual(json.loads(official.stdout)["maximum_formula_order"], 60)


if __name__ == "__main__":
    unittest.main()
