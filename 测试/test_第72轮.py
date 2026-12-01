#!/usr/bin/env python3
"""第72轮：九点边界运输与奇数阶五条强制弦的顶点不相交联合。"""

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
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import five_string_boundary_transport as fbt
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import three_string_boundary_transport as tbt
from typeb.rowmotion import top_depth_parity as tdp

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/行运动/five-string-boundary-transport.json"
COMMITTED_HASH = "974f21baac34c3f65fa17dc7410368e78dda79f4cabfaa22537d5cf1e837795f"
MODULE = ROOT / "src/typeb/rowmotion/five_string_boundary_transport.py"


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


def independent_bounds(n, defect):
    return tuple(
        2 * n - defect - 1 - i if i < defect else 2 * n - 1 - 2 * i
        for i in range(n)
    )


def independent_alternate_chain(n):
    b = independent_bounds(n, 2)
    prefix = [3, 2, 1]
    members = [tuple(prefix)]
    for part in range(4, b[0] + 1):
        prefix[0] = part
        members.append(tuple(prefix))
    for part in range(3, b[1]):
        prefix[1] = part
        members.append(tuple(prefix))
    for part in range(2, b[2]):
        prefix[2] = part
        members.append(tuple(prefix))
    prefix.append(1)
    members.append(tuple(prefix))
    prefix[1] = b[1]
    members.append(tuple(prefix))
    for row in range(3, n):
        for part in range(2 if row == 3 else 1, b[row] + 1):
            if len(prefix) == row:
                prefix.append(part)
            else:
                prefix[row] = part
            members.append(tuple(prefix))
    prefix[0] += 1
    members.append(tuple(prefix))
    prefix[1] += 1
    members.append(tuple(prefix))
    return members


def independent_defect_three_chain(n):
    c = independent_bounds(n, 3)
    prefix = [4, 3]
    members = [tuple(prefix)]
    for part in range(5, c[0] + 1):
        prefix[0] = part
        members.append(tuple(prefix))
    for part in range(4, c[1] + 1):
        prefix[1] = part
        members.append(tuple(prefix))
    for row in range(2, n):
        for part in range(1, c[row] + 1):
            if len(prefix) == row:
                prefix.append(part)
            else:
                prefix[row] = part
            members.append(tuple(prefix))
    for _ in range(3):
        prefix[0] += 1
        members.append(tuple(prefix))
    for _ in range(2):
        prefix[1] += 1
        members.append(tuple(prefix))
    return members


def independent_term_formulas(n):
    N = n * n
    return [
        [[N - j, j] for j in range(N + 1)],
        [[N - 3 - j, 1 + j] for j in range(N - 3)],
        [[N - 5 - j, 1 + j] for j in range(N - 5)],
        [[N - 6 - j, 2 + j] for j in range(N - 7)],
        [[N - 7 - j, 1 + j] for j in range(N - 7)],
    ]


def assert_saturated(testcase, members):
    cells = list(map(independent_shifted, members))
    for parent, child, before, after in zip(members, members[1:], cells, cells[1:]):
        testcase.assertTrue(before < after)
        testcase.assertEqual(len(after - before), 1)
        testcase.assertEqual(sum(child), sum(parent) + 1)


class RoundSeventyTwoTests(unittest.TestCase):
    maxDiff = None

    def test_01_independent_alternate_defect_two_chain(self):
        for n in [5, 6, 7, 8, 10, 20, 40]:
            N = n * n
            members = independent_alternate_chain(n)
            self.assertEqual(members, fbt.alternate_defect_two_chain(n))
            self.assertEqual(len(members), N - 7)
            self.assertEqual([sum(p) for p in members], list(range(6, N - 1)))
            assert_saturated(self, members)
            self.assertTrue(all(independent_defect(n, p) == 2 for p in members[:-2]))
            self.assertEqual([independent_defect(n, p) for p in members[-2:]], [1, 1])
            self.assertEqual(members[-2][0], 2 * n - 2)
            self.assertEqual(members[-1][0], 2 * n - 2)
            self.assertEqual(members[-1][1], 2 * n - 3)
            self.assertTrue(set(members).isdisjoint(tbt.third_chain(n)))

    def test_02_independent_defect_three_chain_and_boundary(self):
        for n in [5, 6, 7, 8, 10, 20, 40]:
            N = n * n
            members = independent_defect_three_chain(n)
            self.assertEqual(members, fbt.defect_three_chain(n))
            self.assertEqual(len(members), N - 7)
            self.assertEqual([sum(p) for p in members], list(range(7, N)))
            assert_saturated(self, members)
            self.assertTrue(all(independent_defect(n, p) == 3 for p in members[:-5]))
            self.assertEqual([independent_defect(n, p) for p in members[-5:]], [2, 1, 0, 0, 0])
            self.assertEqual(members[-6], independent_bounds(n, 3))
            self.assertEqual(members[-1][0], 2 * n - 1)
            self.assertEqual(members[-1][1], 2 * n - 3)
            self.assertNotEqual(members[-1], tbt.boundary_vertices(n)[1])

    def test_03_support_exhaustion_and_cache_mutation_isolation(self):
        for n in range(5, 8):
            fitted = independent_fitted(n)
            self.assertEqual(len(fitted), math.comb(2 * n, n))
            differences = {
                p for p in fitted if fbt.transport_parameters(n, p)["defect_correction"]
            }
            self.assertEqual(differences, set(fbt.nine_point_support(n)))
            self.assertEqual(len(differences), 9)
            layer_two = [p for p in fitted if independent_defect(n, p) == 2]
            self.assertEqual(max(map(sum, layer_two)), n * n - 3)
            self.assertEqual(sum(sum(p) == n * n - 3 for p in layer_two), 1)
            self.assertFalse(any(sum(p) == n * n - 2 for p in layer_two))
            layer_three = [p for p in fitted if independent_defect(n, p) == 3]
            self.assertEqual(max(map(sum, layer_three)), n * n - 6)
        original = fbt.alternate_defect_two_interior(5)
        original[0] = (99,)
        self.assertNotEqual(fbt.alternate_defect_two_interior(5)[0], (99,))
        row = fbt.transport_parameters(5, (4, 3))
        row["nine_point_defect"] = 99
        self.assertEqual(fbt.transport_parameters(5, (4, 3))["nine_point_defect"], 3)

    def test_04_two_new_string_terms_and_actual_path_saturation(self):
        for n in range(5, 8):
            N = n * n
            expected = independent_term_formulas(n)
            for kind, index, defect in [("alternate_defect_two", 3, 2), ("defect_three", 4, 3)]:
                certificate = fbt.new_string_certificate(n, kind, check_actual_paths=True)
                members = (fbt.alternate_defect_two_chain(n) if defect == 2
                           else fbt.defect_three_chain(n))
                self.assertEqual(certificate["area_statistic_terms_in_size_increasing_order"],
                                 expected[index])
                self.assertEqual(certificate["constant_defect"], defect)
                self.assertEqual(certificate["vertex_count"], N - 7)
                self.assertTrue(certificate["actual_path_saturation_checked"])
                words = [gsp.path_from_partition(n, p) for p in members]
                for k in range(len(members) - 1):
                    self.assertIn(words[k], research.local_covers(words[k + 1]))
                    self.assertEqual(research.area(words[k]), N - sum(members[k]))

    def test_05_nine_point_lower_bound_is_sharp_not_unique(self):
        for n in range(5, 9):
            row = fbt.minimal_nine_point_certificate(n)
            self.assertEqual(row["two_defect_two_strings_require_at_least"], 4)
            self.assertEqual(row["one_disjoint_defect_three_string_requires_at_least"], 5)
            self.assertEqual(row["minimum_relabelled_vertex_count"], 9)
            self.assertEqual(row["selected_support_size"], 9)
            self.assertTrue(row["selected_support_attains_lower_bound"])
            self.assertTrue(row["support_locations_are_not_forced_for_other_models"])
            self.assertTrue(row["uniqueness_of_minimal_support_not_claimed"])
            self.assertFalse(row["old_two_point_model_is_sufficient_for_five_disjoint_strings"])
            corrections = [fbt.transport_parameters(n, tuple(p))["defect_correction"]
                           for p in row["selected_support"]]
            self.assertEqual(corrections, [1, 2, 1, 1, 1, 2, 3, 3, 3])

    def test_06_five_disjoint_partition_and_actual_path_chains(self):
        for n in range(5, 8):
            chains = fbt.five_chains(n)
            sets = list(map(set, chains))
            for i in range(5):
                for j in range(i):
                    self.assertTrue(sets[i].isdisjoint(sets[j]), (n, i, j))
            certificate = fbt.five_string_certificate(n, check_actual_paths=True)
            self.assertTrue(certificate["partition_chains_pairwise_disjoint"])
            self.assertTrue(certificate["actual_path_chains_pairwise_disjoint"])
            self.assertEqual(certificate["total_vertex_count"], 5 * n * n - 21)
            words = [{gsp.path_from_partition(n, p) for p in chain} for chain in chains]
            for i in range(5):
                self.assertEqual(len(words[i]), len(chains[i]))
                for j in range(i):
                    self.assertTrue(words[i].isdisjoint(words[j]), (n, i, j))

    def test_07_joint_multiplicities_forced_parity_and_formula_orders(self):
        for n in [5, 6, 7, 8, 9, 12, 20, 40]:
            N = n * n
            expected = independent_term_formulas(n)
            terms = [term for string in expected for term in string]
            counts = collections.Counter(map(tuple, terms))
            self.assertEqual(len(terms), 5 * N - 21)
            self.assertLessEqual(max(counts.values()), 2)
            forced = tdp.forced_strings(n)
            self.assertEqual(len(forced), 5 if n % 2 else 3)
            row = fbt.formula_order_certificate(n)
            self.assertEqual(row["total_vertex_count"], 5 * N - 21)
            self.assertEqual(row["minimum_relabelled_vertices"], 9)
            self.assertEqual(row["all_five_are_forced"], bool(n % 2))
            self.assertTrue(row["five_partition_chains_disjoint"])
            certificate = fbt.five_string_certificate(n, check_actual_paths=False)
            observed = collections.Counter(
                map(tuple, certificate["joint_area_statistic_terms_with_multiplicity"])
            )
            self.assertEqual(observed, counts)

    def test_08_formal_witness_hash_summary_and_evidence_boundary(self):
        raw_bytes = WITNESS.read_bytes()
        self.assertEqual(hashlib.sha256(raw_bytes).hexdigest(), COMMITTED_HASH)
        raw = json.loads(raw_bytes)
        self.assertEqual(raw["metadata"]["witness_kind"],
                         "five-string-boundary-transport-round72-v1")
        self.assertEqual(raw["metadata"]["round"], 72)
        self.assertEqual(raw["summary"]["detailed_orders_checked"], [5, 8])
        self.assertEqual(raw["summary"]["formula_orders_checked"], [5, 40])
        self.assertEqual(raw["summary"]["fitted_vertices_exhausted"], 17478)
        self.assertEqual(raw["summary"]["minimum_relabelled_vertex_count"], 9)
        self.assertTrue(raw["summary"]["five_strings_jointly_realized"])
        self.assertEqual(raw["additional_formula_orders"][-1]["total_vertex_count"], 7979)
        for key in ["naturalness_proved", "complete_target_string_decomposition_constructed",
                    "even_order_fourth_row_uniqueness_claimed",
                    "simple_candidate_global_exclusion_withdrawn", "C002_proved",
                    "C002_disproved", "natural_area_partner_found", "original_problem_solved"]:
            self.assertFalse(raw["metadata"][key])
        self.assertTrue(raw["metadata"]["model_is_defined_without_target_coefficients"])

    def test_09_readonly_reconstruction_and_six_tamper_rejections(self):
        summary = fbt.verify_witness(WITNESS)
        self.assertEqual(summary["formula_orders_checked"], [5, 40])
        small = fbt.build_analysis(max_n=5, formula_max_n=6)
        mutations = []
        changed = copy.deepcopy(small)
        changed["detailed_orders"][0]["alternate_defect_two"]["chain"][0] = [99]
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["detailed_orders"][0]["minimum"]["selected_support_size"] = 8
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["detailed_orders"][0]["five_strings"]["total_vertex_count"] += 1
        mutations.append(changed)
        changed = copy.deepcopy(small)
        changed["additional_formula_orders"][0]["minimum_relabelled_vertices"] = 8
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
                    with self.assertRaises(fbt.VerificationError):
                        fbt.verify_witness(path)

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
                with self.assertRaises(fbt.VerificationError):
                    fbt.validate_order(bad)
        for arguments in [(4, 40), (9, 40), (8, 7), (8, 201), (True, 40), (8, True)]:
            with self.subTest(build=arguments):
                with self.assertRaises(fbt.VerificationError):
                    fbt.build_analysis(*arguments)
        for bad in [4, 9, True, 5.0, "5"]:
            with self.subTest(regression=bad):
                with self.assertRaises(fbt.VerificationError):
                    fbt.exhaustive_support_regression(bad)
        with self.assertRaises(fbt.VerificationError):
            fbt.new_string_certificate(5, "unknown")
        with self.assertRaises(fbt.VerificationError):
            fbt.new_string_certificate(5, "defect_three", check_actual_paths="yes")
        with mock.patch.object(Path, "read_text",
                               side_effect=AssertionError("unexpected construction file read")):
            result = fbt.build_analysis(max_n=5, formula_max_n=6)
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

    def test_12_direct_round71_70_and_global_bijection_interfaces(self):
        for n in range(5, 8):
            N = n * n
            threshold = dtt.third_string_obstruction(n)
            self.assertEqual(threshold["end_size_shortfall"], 2)
            old = tbt.triple_string_certificate(n, check_actual_paths=False)
            self.assertEqual(old["total_vertex_count"], 3 * N - 7)
            self.assertEqual(old["minimum_relabelled_vertices"]
                             if "minimum_relabelled_vertices" in old else 2, 2)
            for chain in fbt.five_chains(n):
                for p in chain:
                    word = gsp.path_from_partition(n, p)
                    self.assertEqual(gsp.root_filter_partition(n, word), p)
                    self.assertEqual(research.area(word), N - sum(p))


if __name__ == "__main__":
    unittest.main(verbosity=2)
