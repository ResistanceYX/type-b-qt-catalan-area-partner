#!/usr/bin/env python3
"""第 70 轮：定亏量顶深阈值、唯一极值与第三弦的 simple 端点禁阻。"""

from __future__ import annotations

import ast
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
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import top_depth_parity as tdp
from typeb.rowmotion import unit_defect_layer_chains as udl
from typeb.rowmotion import zero_defect_layer_chains as zdl

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/defect-top-depth-threshold.json"
COMMITTED_HASH = "34e611d4aea142e21483044110e73c0200536a00e484859581d12b719c5dd233"
MODULE = ROOT / "src/typeb/rowmotion/defect_top_depth_threshold.py"


def triangular(d):
    return d * (d + 1) // 2


def independent_fitted(n):
    """Generate all strict partitions inside delta_n, including the empty one."""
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


def independent_parameters(n, partition):
    r = sum(partition[1::2])
    w = 2 * n - 1 - (partition[0] if partition else 0)
    return r, w, min(r, w)


def independent_deficiencies(n, partition):
    padded = partition + (0,) * (n - len(partition))
    return tuple(2 * n - 1 - 2 * i - padded[i] for i in range(n))


def independent_extremal(n, d):
    return tuple(2 * n - d - i if 1 <= i <= d else 2 * n + 1 - 2 * i
                 for i in range(1, n + 1))


def independent_bound(n, partition):
    """Replay Section 76 from definitions, without calling the draft certificate."""
    ell = len(partition)
    r, w, d = independent_parameters(n, partition)
    a = independent_deficiencies(n, partition)
    area = n * n - sum(partition)
    if sum(a) != area or a[0] != w or any(value < 0 for value in a):
        raise ValueError((n, partition, "deficiency coordinates"))
    for i in range(ell - 1):
        if a[i + 1] < a[i] - 1:
            raise ValueError((n, partition, "actual-row recurrence"))
    for i in range(ell):
        if a[i] < w - i:
            raise ValueError((n, partition, "actual-row bound"))
    for i in range(ell, n):
        if a[i] != 2 * n - 1 - 2 * i:
            raise ValueError((n, partition, "padded row"))
    if sum(a[ell:]) != (n - ell) ** 2:
        raise ValueError((n, partition, "padded tail"))
    if d >= n:
        return d, area, "out_of_scope", None
    if w <= r:
        if d != w or w >= n or any(a[i] < w - i for i in range(n)):
            raise ValueError((n, partition, "w-led branch"))
        bound = triangular(w)
        case = "w_led"
    elif ell >= r + 1:
        prefix = sum(w - i for i in range(r + 1))
        if not prefix >= triangular(r + 1) > triangular(r):
            raise ValueError((n, partition, "long r-led branch"))
        bound = prefix
        case = "r_led_long"
    else:
        x, y = r - ell, n - r
        bound = ell * (r + 1) - ell * (ell - 1) // 2 + (n - ell) ** 2
        gap = y * y + 2 * x * y + ell + x * (x - 1) // 2
        if x < 0 or y < 1 or bound - triangular(r) != gap or gap <= 0:
            raise ValueError((n, partition, "short r-led branch"))
        case = "r_led_short"
    if area < bound or area < triangular(d):
        raise ValueError((n, partition, area, bound, d))
    return d, area, case, bound


class RoundSeventyTests(unittest.TestCase):
    maxDiff = None

    def test_01_independent_exhaustion_and_repaired_branch_arithmetic(self):
        expected_totals = [2, 6, 20, 70, 252, 924, 3432, 12870]
        expected_in_scope = [2, 6, 20, 70, 252, 922, 3424, 12840]
        cases_seen = set()
        for n in range(1, 9):
            partitions = independent_fitted(n)
            self.assertEqual(len(partitions), math.comb(2 * n, n))
            self.assertEqual(len(partitions), expected_totals[n - 1])
            groups = {d: [-1, []] for d in range(n)}
            in_scope = 0
            for partition in partitions:
                d, area, case, bound = independent_bound(n, partition)
                if d >= n:
                    with self.assertRaises(dtt.VerificationError):
                        dtt.defect_size_certificate(n, partition)
                    continue
                cases_seen.add(case)
                in_scope += 1
                certificate = dtt.defect_size_certificate(n, partition)
                self.assertEqual(certificate["area"], area)
                self.assertEqual(certificate["branch_lower_bound"], bound)
                self.assertEqual(certificate["actual_part_count_ell"], len(partition))
                self.assertEqual(certificate["padded_zero_rows_checked"], n - len(partition))
                self.assertEqual(certificate["padded_tail_area"], (n - len(partition)) ** 2)
                self.assertLessEqual(sum(partition), n * n - triangular(d))
                group = groups[d]
                size = sum(partition)
                if size > group[0]:
                    group[0], group[1] = size, [partition]
                elif size == group[0]:
                    group[1].append(partition)
            self.assertEqual(in_scope, expected_in_scope[n - 1])
            for d, (maximum, maximizers) in groups.items():
                self.assertEqual(maximum, n * n - triangular(d))
                self.assertEqual(maximizers, [independent_extremal(n, d)])
        self.assertEqual(cases_seen, {"w_led", "r_led_long", "r_led_short"})

    def test_02_explicit_extrema_and_actual_path_area(self):
        requests = [(n, d) for n in range(1, 11) for d in range(n)]
        requests += [(40, d) for d in [0, 1, 2, 20, 39]]
        for n, d in requests:
            expected = independent_extremal(n, d)
            self.assertEqual(dtt.extremal_partition(n, d), expected)
            self.assertTrue(all(expected[i] > expected[i + 1] for i in range(n - 1)))
            self.assertTrue(all(part > 0 for part in expected))
            self.assertTrue(all(part <= 2 * n - 1 - 2 * i
                                for i, part in enumerate(expected)))
            r, w, defect = independent_parameters(n, expected)
            self.assertEqual((w, defect), (d, d))
            self.assertGreaterEqual(r, d)
            self.assertEqual(sum(expected), n * n - triangular(d))
            certificate = dtt.threshold_certificate(n, d)
            word = gsp.path_from_partition(n, expected)
            self.assertEqual(research.area(word), triangular(d))
            self.assertEqual(certificate["actual_path_word"], word)
            self.assertTrue(certificate["actual_path_area_checked"])
            self.assertTrue(certificate["unique_equality_partition"])
        self.assertEqual(dtt.extremal_partition(1, 0), (1,))
        self.assertEqual(dtt.extremal_partition(2, 1), (2, 1))
        self.assertEqual(dtt.extremal_partition(5, 2), (7, 6, 5, 3, 1))

    def test_03_padding_counterexamples_are_not_hidden(self):
        empty = dtt.defect_size_certificate(2, ())
        self.assertEqual(empty["row_deficiencies"], [3, 1])
        self.assertLess(1, 3 - 1)  # the old all-row recurrence really fails
        self.assertEqual(empty["proof_case"],
                         "r<w, ell<=r: area>=B(ell)>T_r")
        self.assertEqual((empty["area"], empty["branch_lower_bound"]), (4, 4))

        one_row = dtt.defect_size_certificate(3, (5,))
        self.assertEqual(one_row["row_deficiencies"], [0, 3, 1])
        self.assertEqual(one_row["actual_adjacent_recurrences_checked"], 0)
        self.assertEqual(one_row["padded_zero_rows_checked"], 2)
        self.assertEqual(one_row["area"], 4)

        high_w = dtt.defect_size_certificate(3, (1,))
        self.assertEqual(high_w["row_deficiencies"], [4, 3, 1])
        self.assertLess(1, 4 - 2)  # no unguarded a_i>=w-i+1 when w>=n
        self.assertEqual(high_w["proof_case"],
                         "r<w, ell>=r+1: area>=prefix>=T_(r+1)>T_r")

        # This historical counterexample kills a global T_(r+1) assertion,
        # but has d=n=8 and therefore is outside Theorem 76.2.
        partition = (6, 5, 4, 3, 2)
        r, w, d = independent_parameters(8, partition)
        self.assertEqual((r, w, d), (8, 9, 8))
        self.assertEqual(64 - sum(partition), 44)
        self.assertLess(44, triangular(r + 1))
        with self.assertRaises(dtt.VerificationError):
            dtt.defect_size_certificate(8, partition)

        short = dtt.defect_size_certificate(4, (4, 2))
        self.assertEqual(short["proof_case"], "r<w, ell<=r: area>=B(ell)>T_r")
        self.assertEqual(short["branch_details"],
                         {"x_r_minus_ell": 0, "y_n_minus_r": 2,
                          "B_ell": 9, "strict_gap": 6})
        self.assertEqual((short["area"], short["minimum_area_for_this_defect"]), (10, 3))

    def test_04_full_threshold_regression_and_maximum_records(self):
        regression = dtt.threshold_regression(8)
        self.assertEqual(regression["orders_checked"], [2, 8])
        self.assertTrue(regression["all_maximizers_unique_and_match_explicit_formula"])
        totals = [row["fitted_partitions_exhausted"] for row in regression["orders"]]
        scoped = [row["in_scope_vertices_d_less_than_n"] for row in regression["orders"]]
        outside = [row["out_of_scope_vertices_d_at_least_n"] for row in regression["orders"]]
        self.assertEqual(totals, [6, 20, 70, 252, 924, 3432, 12870])
        self.assertEqual(scoped, [6, 20, 70, 252, 922, 3424, 12840])
        self.assertEqual(outside, [0, 0, 0, 0, 2, 8, 30])
        for row in regression["orders"]:
            n = row["n"]
            for record in row["defect_records"]:
                d = record["d"]
                self.assertEqual(record["maximum_size"], n * n - triangular(d))
                self.assertEqual(record["top_depth_at_maximum"], triangular(d))
                self.assertEqual(record["maximizer_count"], 1)
                self.assertEqual(record["unique_maximizer"], list(independent_extremal(n, d)))

    def test_05_bottom_threshold_and_positive_controls(self):
        for n in [2, 3, 5, 6, 10, 40, 137]:
            N = n * n
            longest = dtt.endpoint_necessity(n, 0, 0)
            self.assertEqual((longest["entry_size_v"], longest["end_size_e"],
                              longest["top_area_M"], longest["string_length_L"]),
                             (0, N, N, N + 1))
            self.assertTrue(longest["bottom_threshold_passes"])
            second = dtt.endpoint_necessity(n, 1, 1)
            self.assertEqual((second["entry_size_v"], second["end_size_e"],
                              second["top_area_M"], second["string_length_L"]),
                             (3, N - 1, N - 3, N - 3))
            self.assertTrue(second["bottom_threshold_passes"])
            self.assertTrue(second["passing_is_not_an_existence_construction"])
        for d in range(6):
            n = 12
            threshold = triangular(d)
            passing = dtt.endpoint_necessity(n, d, threshold)
            self.assertTrue(passing["bottom_threshold_passes"])
            self.assertTrue(passing["entry_threshold_passes"])
            # The converse implication is deliberately not asserted.
            self.assertGreaterEqual(passing["entry_size_v"], passing["bottom_area_m"])
            if d == 0:
                with self.assertRaises(dtt.VerificationError):
                    dtt.endpoint_necessity(n, d, -1)
            else:
                failing = dtt.endpoint_necessity(n, d, threshold - 1)
                self.assertFalse(failing["bottom_threshold_passes"])
                self.assertFalse(failing["actual_saturated_chain_possible_under_theorem_76_4"])

    def test_06_third_forced_string_has_the_same_endpoint_obstruction(self):
        for n in [5, 6, 7, 8, 17, 40, 137]:
            N = n * n
            forced = tdp.forced_strings(n)
            third = next(item for item in forced if item["label"] == "T5")
            self.assertEqual((third["m"], third["top_area"], third["L"]),
                             (1, N - 5, N - 5))
            row = dtt.third_string_obstruction(n)
            self.assertEqual(row["round56_forced_parameters_m_M_L"], [1, N - 5, N - 5])
            self.assertEqual(row["required_constant_simple_defect"], 2)
            self.assertEqual(row["required_end_size"], N - 1)
            self.assertEqual(row["largest_size_with_simple_defect_two"], N - 3)
            self.assertEqual(row["end_size_shortfall"], 2)
            self.assertFalse(row["simple_actual_path_realization_exists"])
            self.assertTrue(row["target_parameter_is_still_forced"])
            self.assertTrue(row["this_is_not_a_target_polynomial_contradiction"])
            self.assertTrue(row["other_statistics_and_rewirings_are_not_excluded"])

    def test_07_formal_witness_hash_summary_and_evidence_boundary(self):
        raw_bytes = WITNESS.read_bytes()
        self.assertEqual(hashlib.sha256(raw_bytes).hexdigest(), COMMITTED_HASH)
        raw = json.loads(raw_bytes)
        self.assertEqual(raw["metadata"]["witness_kind"], "defect-top-depth-threshold-round70-v1")
        self.assertEqual(raw["metadata"]["round"], 70)
        self.assertEqual(raw["summary"]["orders_checked"], [2, 8])
        self.assertEqual(raw["summary"]["fitted_partitions_exhausted"], 17574)
        self.assertEqual(raw["summary"]["in_scope_vertices_checked"], 17534)
        self.assertEqual(raw["summary"]["out_of_scope_vertices_not_used"], 40)
        self.assertEqual(raw["summary"]["unique_extremal_layers_checked"], 35)
        self.assertEqual(len(raw["third_string_obstructions"]), 36)
        self.assertEqual(len(raw["forced_string_endpoint_controls"]), 39)
        for key in ["other_statistics_excluded", "complete_target_string_decomposition_constructed",
                    "simple_candidate_global_exclusion_withdrawn", "C002_proved",
                    "C002_disproved", "natural_area_partner_found", "original_problem_solved"]:
            self.assertFalse(raw["metadata"][key])
        self.assertTrue(raw["metadata"]["target_third_string_still_forced"])
        self.assertFalse(raw["summary"]["third_string_simple_realization_constructed"])
        self.assertFalse(raw["summary"]["third_string_simple_realization_possible"])

    def test_08_readonly_reconstruction_and_six_tamper_rejections(self):
        summary = dtt.verify_witness(WITNESS)
        self.assertEqual(summary["orders_checked"], [2, 8])
        self.assertEqual(summary["third_string_obstruction_orders_checked"], [5, 40])
        small = dtt.build_analysis(max_n=3, obstruction_max_n=7)
        mutations = []
        changed = copy.deepcopy(small)
        changed["explicit_extremal_certificates"][0]["extremal_partition"] = [999]
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["exhaustive_threshold_regression"]["orders"][0]["defect_records"][0]["maximum_size"] += 1
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["third_string_obstructions"][0]["end_size_shortfall"] = 0
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["forced_string_endpoint_controls"][0]["second_d1_m1_passes"] = False
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["metadata"]["original_problem_solved"] = True
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["summary"]["third_string_simple_realization_possible"] = True
        mutations.append(changed)
        with tempfile.TemporaryDirectory() as folder:
            for index, mutation in enumerate(mutations):
                path = Path(folder) / f"bad-{index}.json"
                path.write_text(json.dumps(mutation, ensure_ascii=False), encoding="utf-8")
                with self.subTest(index=index):
                    with self.assertRaises(dtt.VerificationError):
                        dtt.verify_witness(path)

    def test_09_explicit_rejections_and_no_assert_statements(self):
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        for bad in [True, 0, -1, 2.0, "2", None]:
            with self.subTest(function="validate_order", bad=bad):
                with self.assertRaises(dtt.VerificationError):
                    dtt.validate_order(bad)
        for bad in [True, -1, 2.0, "2", None]:
            with self.subTest(function="triangular", bad=bad):
                with self.assertRaises(dtt.VerificationError):
                    dtt.triangular(bad)
        for n, d in [(2, -1), (2, 2), (2, 3), (2, True), (2, 1.0), (1, 1)]:
            with self.subTest(function="validate_defect", n=n, d=d):
                with self.assertRaises(dtt.VerificationError):
                    dtt.validate_defect(n, d)
        for partition in [(2, 2), [2, 1], (0,), (99,), (3, 1, 1)]:
            with self.subTest(partition=partition):
                with self.assertRaises(ValueError):
                    dtt.defect_size_certificate(3, partition)
        for arguments in [(1, 40), (9, 40), (8, 4), (8, 1001), (True, 40)]:
            with self.subTest(build=arguments):
                with self.assertRaises(dtt.VerificationError):
                    dtt.build_analysis(*arguments)
        with self.assertRaises(dtt.VerificationError):
            dtt.third_string_obstruction(4)
        legal_but_obstructed = dtt.endpoint_necessity(3, 2, 0)
        self.assertFalse(legal_but_obstructed["bottom_threshold_passes"])
        with self.assertRaises(dtt.VerificationError):
            dtt.endpoint_necessity(3, 2, 3)

    def test_10_target_solver_isolation_and_no_construction_file_reads(self):
        tree = ast.parse(MODULE.read_text(encoding="utf-8"))
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported.add(node.module)
        self.assertNotIn("typeb.target", imported)
        self.assertFalse(any("solver" in name.lower() for name in imported))
        with mock.patch.object(Path, "read_text",
                               side_effect=AssertionError("unexpected construction file read")):
            result = dtt.build_analysis(max_n=3, obstruction_max_n=7)
        self.assertEqual(result["summary"]["orders_checked"], [2, 3])
        self.assertEqual(result["summary"]["third_string_obstruction_orders_checked"], [5, 7])
        self.assertFalse(result["metadata"]["construction_reads_target_coefficients"])
        self.assertFalse(result["metadata"]["solver_used_by_build_or_verify"])

    def test_11_cli_determinism_overwrite_refusal_and_optimized_refusal(self):
        command = [sys.executable, str(MODULE), "--max-n", "2", "--obstruction-max-n", "5"]
        with tempfile.TemporaryDirectory() as folder:
            first = Path(folder) / "first.json"
            second = Path(folder) / "second.json"
            for output in [first, second]:
                completed = subprocess.run(command + ["--output", str(output)], cwd=ROOT,
                                           capture_output=True, text=True, timeout=120)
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
                                        "--obstruction-max-n", "5"], cwd=ROOT,
                                       capture_output=True, text=True, timeout=120)
            self.assertNotEqual(completed.returncode, 0)
            self.assertIn("optimized mode is refused", completed.stderr)

    def test_12_direct_round67_68_69_and_round56_interfaces(self):
        for n in range(2, 8):
            N = n * n
            self.assertEqual(dtt.extremal_partition(n, 0), zdl.staircase_with_zero(n))
            self.assertEqual(dtt.extremal_partition(n, 1),
                             (2 * n - 2,) + zdl.staircase_with_zero(n - 1))
            unit = udl.unit_graph(n)
            self.assertEqual(tuple(unit["sink"]), dtt.extremal_partition(n, 1))
            second = udl.second_string_forcing_certificate(n)["forced_second_string"]
            necessity = dtt.endpoint_necessity(n, 1, second["m"])
            self.assertEqual((second["M"], second["L"]),
                             (necessity["top_area_M"], necessity["string_length_L"]))
            tail = zdl.principal_tail_chain(n - 1)
            if len(tail) > 1:
                transition = dpr.simple_transition(n - 1, tail[0], tail[1])
                self.assertEqual(transition["defect_delta"], 0)
        for n in [5, 6, 7]:
            forced = tdp.forced_strings(n)
            self.assertEqual([item["label"] for item in forced[:3]], ["H", "T3", "T5"])
            self.assertEqual(dtt.third_string_obstruction(n)["required_bottom_area_at_least"], 3)


if __name__ == "__main__":
    unittest.main(verbosity=2)
