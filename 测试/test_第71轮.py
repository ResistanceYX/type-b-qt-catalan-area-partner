#!/usr/bin/env python3
"""第 71 轮：两点边界运输、第三强制弦与前三弦顶点不相交联合。"""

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
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import three_string_boundary_transport as tbt
from typeb.rowmotion import top_depth_parity as tdp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/three-string-boundary-transport.json"
COMMITTED_HASH = "b59a7c7098edce43351a27054436f2357e9ddf945bb993c582c71714b14f188a"
MODULE = ROOT / "src/typeb/rowmotion/three_string_boundary_transport.py"


def independent_bounds(n):
    return (2 * n - 3, 2 * n - 4) + tuple(
        2 * n + 1 - 2 * row for row in range(3, n + 1)
    )


def independent_defect(n, partition):
    r = sum(partition[1::2])
    w = 2 * n - 1 - (partition[0] if partition else 0)
    return min(r, w)


def independent_shifted(partition):
    return frozenset(
        (row, row + offset)
        for row, part in enumerate(partition) for offset in range(part)
    )


def independent_fitted(n):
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


def independent_interior_chain(n):
    bounds = independent_bounds(n)
    members = [(3, 2)]
    members += [(part, 2) for part in range(4, bounds[0] + 1)]
    members += [(bounds[0], part) for part in range(3, bounds[1] + 1)]
    prefix = list(members[-1])
    for row in range(2, n):
        for part in range(1, bounds[row] + 1):
            if len(prefix) == row:
                prefix.append(part)
            else:
                prefix[row] = part
            members.append(tuple(prefix))
    return members


def independent_boundary(n):
    tail = independent_bounds(n)[1:]
    return (2 * n - 2,) + tail, (2 * n - 1,) + tail


def independent_term_formulas(n):
    N = n * n
    longest = [[N - k, k] for k in range(N + 1)]
    second = [[N - 3 - j, 1 + j] for j in range(N - 3)]
    third = [[N - 5 - j, 1 + j] for j in range(N - 5)]
    return longest, second, third


class RoundSeventyOneTests(unittest.TestCase):
    maxDiff = None

    def test_01_independent_row_filling_chain_and_sharp_extremum(self):
        for n in [5, 6, 7, 8, 10, 20, 40]:
            N = n * n
            bounds = independent_bounds(n)
            expected_extremum = tuple(
                2 * n - 3 - i if i < 2 else 2 * n - 1 - 2 * i
                for i in range(n)
            )
            self.assertEqual(bounds, expected_extremum)
            self.assertEqual(sum(bounds), N - 3)
            self.assertEqual(independent_defect(n, bounds), 2)
            members = independent_interior_chain(n)
            self.assertEqual(members, tbt.interior_third_chain(n))
            self.assertEqual(len(members), N - 7)
            self.assertEqual([sum(p) for p in members], list(range(5, N - 2)))
            self.assertEqual(members[-1], bounds)
            self.assertTrue(all(independent_defect(n, p) == 2 for p in members))
            cells = list(map(independent_shifted, members))
            for parent, child, before, after in zip(members, members[1:], cells, cells[1:]):
                self.assertTrue(before < after)
                self.assertEqual(len(after - before), 1)
                self.assertEqual(sum(child), sum(parent) + 1)
            self.assertEqual(dtt.extremal_partition(n, 2), bounds)

    def test_02_two_boundary_vertices_and_global_coordinate(self):
        for n in [5, 6, 7, 8, 12, 40]:
            N = n * n
            q, r = independent_boundary(n)
            self.assertEqual(tbt.boundary_vertices(n), (q, r))
            self.assertEqual((sum(q), sum(r)), (N - 2, N - 1))
            self.assertEqual((independent_defect(n, q), independent_defect(n, r)), (1, 0))
            for partition, simple, correction in [(q, 1, 1), (r, 0, 2)]:
                row = tbt.transport_parameters(n, partition)
                self.assertEqual(row["simple_defect"], simple)
                self.assertEqual(row["boundary_transport_defect"], 2)
                self.assertEqual(row["defect_correction"], correction)
                self.assertEqual(row["boundary_transport_statistic"], sum(partition) - 4)
            ordinary = independent_interior_chain(n)[0]
            row = tbt.transport_parameters(n, ordinary)
            self.assertEqual(row["defect_correction"], 0)
            self.assertEqual(row["boundary_transport_statistic"], 1)
            minimum = tbt.formula_order_certificate(n)
            self.assertEqual(minimum["minimum_relabelled_vertices"], 2)
            self.assertGreater(N - 2, N - 3)
            self.assertGreater(N - 1, N - 3)

    def test_03_modification_support_exhaustion_and_cache_mutation_isolation(self):
        for n in range(5, 8):
            fitted = independent_fitted(n)
            self.assertEqual(len(fitted), math.comb(2 * n, n))
            q, r = independent_boundary(n)
            differences = {
                p for p in fitted
                if tbt.transport_parameters(n, p)["defect_correction"]
            }
            self.assertEqual(differences, {q, r})
            layer_two = {p for p in fitted if independent_defect(n, p) == 2}
            self.assertLessEqual(max(map(sum, layer_two)), n * n - 3)
            self.assertNotIn(q, layer_two)
            self.assertNotIn(r, layer_two)
        chain = tbt.interior_third_chain(5)
        original = list(chain)
        chain[0] = (99,)
        self.assertEqual(tbt.interior_third_chain(5), original)
        parameters = tbt.transport_parameters(5, (3, 2))
        parameters["boundary_transport_defect"] = 99
        self.assertEqual(tbt.transport_parameters(5, (3, 2))["boundary_transport_defect"], 2)

    def test_04_third_string_terms_and_actual_path_saturation(self):
        for n in range(5, 8):
            N = n * n
            certificate = tbt.third_string_certificate(n, check_actual_paths=True)
            members = tbt.third_chain(n)
            self.assertEqual(len(members), N - 5)
            self.assertEqual([sum(p) for p in members], list(range(5, N)))
            self.assertEqual(certificate["area_statistic_terms_in_size_increasing_order"],
                             independent_term_formulas(n)[2])
            self.assertEqual(certificate["first_part_edge_count"], 2 * n - 4)
            self.assertEqual(certificate["cross_chain_edge_count"], N - 2 * n - 2)
            self.assertTrue(certificate["actual_path_saturation_checked"])
            words = [gsp.path_from_partition(n, p) for p in members]
            for k, (parent, child) in enumerate(zip(members, members[1:])):
                self.assertIn(words[k], research.local_covers(words[k + 1]))
                before = research.path_cells(words[k])
                after = research.path_cells(words[k + 1])
                self.assertTrue(after < before)
                self.assertEqual(len(before - after), 1)
                self.assertEqual(research.area(words[k]), N - sum(parent))
                self.assertEqual(research.area(words[k + 1]), N - sum(child))

    def test_05_two_point_lower_bound_is_sharp_but_locations_not_unique(self):
        for n in range(5, 9):
            N = n * n
            row = tbt.minimal_modification_certificate(n)
            self.assertEqual(row["largest_size_with_simple_defect_two"], N - 3)
            self.assertEqual(row["every_third_chain_contains_sizes"], [N - 2, N - 1])
            self.assertEqual(row["minimum_relabelled_vertex_count_for_any_extension_of_simple"], 2)
            self.assertEqual(row["selected_support_size"], 2)
            self.assertTrue(row["selected_support_attains_lower_bound"])
            self.assertTrue(row["selected_support_locations_are_not_forced_for_other_models"])
            self.assertTrue(row["uniqueness_of_minimal_support_not_claimed"])
            self.assertTrue(row["third_string_realized_by_selected_two_point_model"])

    def test_06_principal_avoidance_and_three_disjoint_actual_chains(self):
        for n in range(5, 8):
            zero, unit, third = tbt.principal_three_chains(n)
            q, r = tbt.boundary_vertices(n)
            self.assertNotIn(q, unit)
            self.assertNotIn(r, zero)
            sets = list(map(set, (zero, unit, third)))
            self.assertTrue(sets[0].isdisjoint(sets[1]))
            self.assertTrue(sets[0].isdisjoint(sets[2]))
            self.assertTrue(sets[1].isdisjoint(sets[2]))
            words = [{gsp.path_from_partition(n, p) for p in chain}
                     for chain in (zero, unit, third)]
            self.assertTrue(words[0].isdisjoint(words[1]))
            self.assertTrue(words[0].isdisjoint(words[2]))
            self.assertTrue(words[1].isdisjoint(words[2]))
            certificate = tbt.triple_string_certificate(n, check_actual_paths=True)
            self.assertEqual(certificate["total_vertex_count"], 3 * n * n - 7)
            self.assertTrue(certificate["partition_chains_pairwise_disjoint"])
            self.assertTrue(certificate["actual_path_chains_pairwise_disjoint"])

    def test_07_joint_forced_terms_and_formula_orders(self):
        for n in [5, 6, 7, 8, 9, 12, 20, 40]:
            N = n * n
            forced = tdp.forced_strings(n)
            self.assertEqual([row["label"] for row in forced[:3]], ["H", "T3", "T5"])
            longest, second, third = independent_term_formulas(n)
            terms = longest + second + third
            self.assertEqual(len(terms), 3 * N - 7)
            self.assertEqual(len(set(map(tuple, terms))), 3 * N - 7)
            row = tbt.formula_order_certificate(n)
            self.assertEqual(row["third_length"], N - 5)
            self.assertEqual(row["third_cross_chain_edges"], N - 2 * n - 2)
            self.assertEqual(row["triple_total_vertices"], 3 * N - 7)
            self.assertTrue(row["three_partition_chains_disjoint"])
            self.assertTrue(row["three_actual_path_chains_disjoint"])

    def test_08_formal_witness_hash_summary_and_evidence_boundary(self):
        raw_bytes = WITNESS.read_bytes()
        self.assertEqual(hashlib.sha256(raw_bytes).hexdigest(), COMMITTED_HASH)
        raw = json.loads(raw_bytes)
        self.assertEqual(raw["metadata"]["witness_kind"],
                         "three-string-boundary-transport-round71-v1")
        self.assertEqual(raw["metadata"]["round"], 71)
        self.assertEqual(raw["summary"]["detailed_orders_checked"], [5, 8])
        self.assertEqual(raw["summary"]["formula_orders_checked"], [5, 40])
        self.assertEqual(raw["summary"]["fitted_vertices_exhausted"], 17478)
        self.assertEqual(raw["summary"]["minimum_relabelled_vertex_count"], 2)
        self.assertTrue(raw["summary"]["three_strings_jointly_realized"])
        self.assertEqual(raw["additional_formula_orders"][-1]["third_length"], 1595)
        self.assertEqual(raw["additional_formula_orders"][-1]["triple_total_vertices"], 4793)
        for key in ["naturalness_proved", "complete_target_string_decomposition_constructed",
                    "simple_candidate_global_exclusion_withdrawn", "C002_proved",
                    "C002_disproved", "natural_area_partner_found", "original_problem_solved"]:
            self.assertFalse(raw["metadata"][key])
        self.assertTrue(raw["metadata"]["model_is_defined_without_target_coefficients"])

    def test_09_readonly_reconstruction_and_six_tamper_rejections(self):
        summary = tbt.verify_witness(WITNESS)
        self.assertEqual(summary["formula_orders_checked"], [5, 40])
        small = tbt.build_analysis(max_n=5, formula_max_n=6)
        mutations = []
        changed = copy.deepcopy(small)
        changed["detailed_orders"][0]["third"]["third_chain"][0] = [99]
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["detailed_orders"][0]["minimum"]["selected_support_size"] = 1
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["detailed_orders"][0]["triple"]["total_vertex_count"] += 1
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["additional_formula_orders"][0]["third_cross_chain_edges"] += 1
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["metadata"]["naturalness_proved"] = True
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["summary"]["original_problem_solved"] = True
        mutations.append(changed)
        with tempfile.TemporaryDirectory() as folder:
            for index, mutation in enumerate(mutations):
                path = Path(folder) / f"bad-{index}.json"
                path.write_text(json.dumps(mutation, ensure_ascii=False), encoding="utf-8")
                with self.subTest(index=index):
                    with self.assertRaises(tbt.VerificationError):
                        tbt.verify_witness(path)

    def test_10_explicit_rejections_no_assert_and_target_solver_isolation(self):
        source = MODULE.read_text(encoding="utf-8")
        tree = ast.parse(source)
        self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported.update(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported.add(node.module)
        self.assertNotIn("typeb.target", imported)
        self.assertFalse(any("solver" in name.lower() for name in imported))
        for bad in [True, 4, 0, -1, 5.0, "5", None]:
            with self.subTest(function="validate_order", bad=bad):
                with self.assertRaises(tbt.VerificationError):
                    tbt.validate_order(bad)
        for arguments in [(4, 40), (9, 40), (8, 7), (8, 201), (True, 40), (8, True)]:
            with self.subTest(build=arguments):
                with self.assertRaises(tbt.VerificationError):
                    tbt.build_analysis(*arguments)
        for bad in [4, 9, True, 5.0, "5"]:
            with self.subTest(regression=bad):
                with self.assertRaises(tbt.VerificationError):
                    tbt.exhaustive_transport_regression(bad)
        with self.assertRaises(tbt.VerificationError):
            tbt.third_string_certificate(5, check_actual_paths="yes")
        with self.assertRaises(tbt.VerificationError):
            tbt.principal_three_chains(5, check_actual_path_bijection="yes")
        with mock.patch.object(Path, "read_text",
                               side_effect=AssertionError("unexpected construction file read")):
            result = tbt.build_analysis(max_n=5, formula_max_n=6)
        self.assertFalse(result["metadata"]["construction_reads_target_coefficients"])
        self.assertFalse(result["metadata"]["solver_used_by_build_or_verify"])

    def test_11_cli_determinism_overwrite_refusal_and_optimized_refusal(self):
        command = [sys.executable, str(MODULE), "--max-n", "5", "--formula-max-n", "6"]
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
            self.assertEqual(json.loads(completed.stdout)["formula_orders_checked"], [5, 6])
            completed = subprocess.run([sys.executable, "-O", str(MODULE), "--max-n", "5",
                                        "--formula-max-n", "6"], cwd=ROOT,
                                       capture_output=True, text=True, timeout=120)
            self.assertNotEqual(completed.returncode, 0)
            self.assertIn("optimized mode is refused", completed.stderr)

    def test_12_direct_round70_69_68_and_global_bijection_interfaces(self):
        for n in range(5, 8):
            N = n * n
            threshold = dtt.third_string_obstruction(n)
            self.assertEqual(threshold["end_size_shortfall"], 2)
            self.assertEqual(threshold["largest_size_with_simple_defect_two"], N - 3)
            tail = tbt.zdl.principal_tail_chain(n - 1)
            longest = tbt.zdl.longest_chain_certificate(n, tail, check_actual_paths=False)
            second = tbt.udl.second_string_certificate(n, tail, check_actual_paths=False)
            self.assertEqual(longest["vertex_count"], N + 1)
            self.assertEqual(second["vertex_count"], N - 3)
            self.assertEqual(longest["area_statistic_terms_in_size_increasing_order"],
                             independent_term_formulas(n)[0])
            self.assertEqual(second["area_statistic_terms_in_size_increasing_order"],
                             independent_term_formulas(n)[1])
            for p in tbt.third_chain(n):
                word = gsp.path_from_partition(n, p)
                self.assertEqual(gsp.root_filter_partition(n, word), p)
                self.assertEqual(research.area(word), N - sum(p))


if __name__ == "__main__":
    unittest.main(verbosity=2)
