#!/usr/bin/env python3
"""第 43 轮：轴位置的 Lehmer 码、q-阶乘与固定族主轨道障碍。"""

from __future__ import annotations

import ast
import collections
import copy
import hashlib
import itertools
import json
import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.rowmotion import axis_lehmer as al
from typeb.rowmotion import band_refinement as br
from typeb.rowmotion import central_dynamics as cd
from typeb.chains import m3_chains
from typeb.core import research


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读轴码与主轨道障碍验证.py"
COMMITTED_HASH = "9c6a53655d232237f1a468eddd82e594b24a50c29db395233a6af98e1704e8d8"


class RoundFortyThreeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = al.build_analysis(3)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0,
                      digest: str | None = None):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        if digest:
            command += ["--sha256", digest]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_direct_diagonals_and_closed_formulas_through_eighty(self):
        al.verify_closed_formulas(80)
        for n in range(1, 21):
            for r in range(2 * n - 1):
                difference = r + 1
                count = (2 * n - 1 - difference) // 2 + 1
                direct = tuple((i, i + difference) for i in range(count))
                self.assertEqual(al.diagonal_cells(n, r), direct)
                self.assertEqual(direct, br.diagonal_cells(n, r))
                self.assertEqual(len(direct), n - (r + 1) // 2)
            self.assertEqual(al.code_fibre_multiplicity(n),
                             math.prod(math.factorial(h) ** 2 for h in range(1, n)))
            self.assertEqual(math.factorial(n) * al.code_fibre_multiplicity(n),
                             br.refinement_multiplicity(n))

    def test_axis_code_choice_and_folded_jump_roundtrips(self):
        for n in range(1, 7):
            codes = itertools.product(*(range(n - s) for s in range(n)))
            seen_jumps = set()
            for code in codes:
                choice = al.choice_from_code(n, code)
                self.assertEqual(al.axis_code_from_choice(n, choice), code)
                jumps = al.folded_jumps_from_choice(n, choice)
                self.assertEqual(al.code_from_folded_jumps(n, jumps), code)
                self.assertEqual(len(jumps), n * n)
                self.assertEqual(jumps.count(1), n)
                self.assertEqual(jumps.count(2), n * n - n)
                seen_jumps.add(jumps)
            self.assertEqual(len(seen_jumps), math.factorial(n))

    def test_permutation_bijection_inversions_and_q_factorial(self):
        total = 0
        for n in range(1, 9):
            histogram, checked = al.permutation_histogram(n)
            coefficients = al.q_factorial_coefficients(n)
            self.assertEqual(checked, math.factorial(n))
            self.assertEqual([histogram[k] for k in range(len(coefficients))], coefficients)
            self.assertEqual(sum(coefficients), math.factorial(n))
            self.assertEqual(len(coefficients), n * (n - 1) // 2 + 1)
            self.assertEqual(coefficients, coefficients[::-1])
            total += checked
        self.assertEqual(total, 46233)
        self.assertEqual(al.q_factorial_coefficients(1), [1])
        self.assertEqual(al.q_factorial_coefficients(2), [1, 1])
        self.assertEqual(al.q_factorial_coefficients(3), [1, 2, 2, 1])
        self.assertEqual(al.q_factorial_coefficients(4), [1, 3, 5, 6, 5, 3, 1])

    def test_axis_first_and_axis_last_are_identity_and_reversal(self):
        for n in range(1, 21):
            first = (0,) * n
            last = tuple(n - s - 1 for s in range(n))
            first_choice = al.choice_from_code(n, first)
            last_choice = al.choice_from_code(n, last)
            self.assertEqual(al.permutation_from_code(first), tuple(range(1, n + 1)))
            self.assertEqual(al.permutation_from_code(last), tuple(range(n, 0, -1)))
            self.assertEqual(al.inversion_count(al.permutation_from_code(first)), 0)
            self.assertEqual(al.inversion_count(al.permutation_from_code(last)),
                             n * (n - 1) // 2)
            for s in range(n):
                block = first_choice[2 * s]
                self.assertIn(block[0], cd.axis_cells(n))
                self.assertIn(last_choice[2 * s][-1], cd.axis_cells(n))
            self.assertEqual(last_choice, tuple(
                br.diagonal_cells(n, r) for r in range(2 * n - 1)))

    def test_constant_code_fibres_and_all_refinements_through_four(self):
        expected_counts = [1, 2, 24, 3456]
        total = 0
        for n in range(1, 5):
            record = al.exhaustive_code_regression(n)
            self.assertEqual(record["refinements_checked"], expected_counts[n - 1])
            self.assertEqual(record["distinct_root_orders"], expected_counts[n - 1])
            self.assertEqual(record["distinct_folded_jump_sequences"], math.factorial(n))
            self.assertTrue(record["all_chains_saturated"])
            self.assertTrue(record["all_code_fibres_have_expected_size"])
            self.assertEqual(len(record["code_fibres"]), math.factorial(n))
            self.assertEqual({row["count"] for row in record["code_fibres"]},
                             {al.code_fibre_multiplicity(n)})
            expected_histogram = [al.code_fibre_multiplicity(n) * value
                                  for value in al.q_factorial_coefficients(n)]
            self.assertEqual(record["refinement_inversion_histogram"], expected_histogram)
            total += record["refinements_checked"]
        self.assertEqual(total, 3483)

    def test_bivariate_product_identity_and_non_partition_boundary(self):
        for n in range(1, 5):
            actual = collections.Counter()
            for choice in br.all_refinement_choices(n):
                code = al.axis_code_from_choice(n, choice)
                inversions = al.inversion_count(al.permutation_from_code(code))
                chain = br.refined_word_chain(n, choice)
                areas = [research.area(word) for word in chain]
                self.assertEqual(areas, list(range(n * n + 1)))
                for area in areas:
                    actual[area, inversions] += 1
            fibre = al.code_fibre_multiplicity(n)
            coefficients = al.q_factorial_coefficients(n)
            expected = {(area, inversions): fibre * coefficient
                        for area in range(n * n + 1)
                        for inversions, coefficient in enumerate(coefficients)}
            self.assertEqual(dict(actual), expected)
        n = 3
        choices = list(br.all_refinement_choices(n))
        chains = [br.refined_word_chain(n, choice) for choice in choices]
        counted_vertices = sum(len(chain) for chain in chains)
        self.assertEqual(counted_vertices, 24 * 10)
        self.assertEqual(len(research.enumerate_paths(n)), 20)
        self.assertGreater(counted_vertices, len(research.enumerate_paths(n)))
        for word in br.principal_orbit(n):
            self.assertTrue(all(word in chain for chain in chains))

    def test_companion_obstruction_and_actual_current_chain_tops(self):
        for n in range(9, 81):
            row = al.companion_obstruction(n)
            word = "N" * (2 * n - 4) + "ENEN"
            self.assertEqual(row["word"], word)
            self.assertEqual(row["word"], br.principal_word(n, 2 * n - 5))
            self.assertEqual(row["area"], n * n - 6)
            self.assertEqual(row["axis_count"], n - 2)
            self.assertEqual(row["companion_parameters"],
                             {"m": 2, "L": n * n - 7, "r": 2})
            self.assertTrue(row["every_band_refinement_contains_word"])
            self.assertTrue(row["fixed_other_current_chains_obstructed"])
            self.assertFalse(row["reallocation_or_other_chain_families_excluded"])
        for n in range(9, 17):
            row = al.companion_obstruction(n, actual_chain=True)
            choice = al.choice_from_code(n, (0,) * n)
            ideals = br.refined_ideal_chain(n, choice)
            self.assertEqual(ideals[n * n - 6], research.path_cells(row["word"]))
            self.assertEqual(ideals[n * n - 6], br.band_ideal(n, 2 * n - 5))
        parameters = m3_chains.expected_parameters(9)
        chains = m3_chains.extended_chains(9)
        current = dict(zip((row[0] for row in parameters), chains))
        self.assertEqual(parameters[[row[0] for row in parameters].index("K6")],
                         ("K6", 2, 74, 2))
        self.assertEqual(current["K6"][-1], al.companion_obstruction(9)["word"])
        self.assertIn(current["K6"][-1], br.principal_orbit(9))

    def test_metadata_and_evidence_boundary(self):
        metadata = self.small["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertTrue(metadata["lehmer_code_and_permutation_inversion_formula_are_standard"])
        self.assertTrue(metadata["new_transport_is_axis_position_to_code"])
        self.assertFalse(metadata["code_polynomial_is_path_partition"])
        self.assertTrue(metadata["repeated_path_vertices_counted_with_chain_multiplicity"])
        self.assertTrue(metadata["fixed_current_family_obstruction_only"])
        self.assertFalse(metadata["reallocation_or_other_families_excluded"])
        self.assertEqual(metadata["new_chains_added_to_official_family"], 0)
        self.assertFalse(metadata["current_chain_family_changed"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])

    def test_small_independent_normal_optimized_hash_and_tampering(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "small.json"
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            for optimized in (False, True):
                self.run_read_only(path, optimized, digest=digest)
            alterations = []
            changed = copy.deepcopy(self.small)
            changed["metadata"]["target_file_read"] = True
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["axis_code_regression"][2]["q_factorial_coefficients"][1] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["axis_code_regression"][2]["exhaustive_refinement_regression"][
                "code_fibres"][0]["count"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["companion_obstruction_examples"][0]["area"] += 1
            alterations.append(changed)
            for changed in alterations:
                path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path, expected=1, digest="0" * 64)

    def test_committed_independent_normal_optimized_and_hash(self):
        committed = ROOT / "见证/行运动/axis-lehmer.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)
        for optimized in (False, True):
            result = self.run_read_only(committed, optimized, digest=COMMITTED_HASH)
            output = json.loads(result.stdout)
            self.assertEqual(output["n_records"], 8)
            self.assertEqual(output["permutations_checked"], 46233)
            self.assertEqual(output["refinements_checked"], 3483)
            self.assertEqual(output["companion_obstruction_examples"], 8)
            self.assertEqual(output["companion_closed_formulas_checked_through_order"], 80)
            self.assertFalse(output["target_file_read"])
            self.assertFalse(output["project_modules_imported"])
            self.assertEqual(output["new_chains_added_to_official_family"], 0)
            self.assertFalse(output["natural_area_partner_claimed"])
            self.assertFalse(output["complete_decomposition_claimed"])

    def test_cli_safety_determinism_dependencies_and_optimized_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/rowmotion/axis_lehmer.py", "--max-n", "3"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/rowmotion/axis_lehmer.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/rowmotion/axis_lehmer.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)

        imports = {}
        for filename in ("src/typeb/rowmotion/axis_lehmer.py", "测试/只读轴码与主轨道障碍验证.py",
                         "测试/test_第43轮.py"):
            source = (ROOT / filename).read_text()
            tree = ast.parse(source)
            self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
            if filename.endswith("test_第43轮.py"):
                continue
            self.assertNotIn("polynomials.json", source)
            found = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    found.update(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom):
                    if node.module.startswith("typeb."):
                        found.update(f"{node.module}.{alias.name}" for alias in node.names)
                    else:
                        found.add(node.module)
            imports[filename] = found
        self.assertLessEqual(imports["src/typeb/rowmotion/axis_lehmer.py"], {
            "__future__", "argparse", "collections", "hashlib", "itertools", "json",
            "math", "pathlib", "typeb.rowmotion.band_refinement", "typeb.rowmotion.central_dynamics",
            "typeb.chains.companion_sequence", "typeb.core.research",
        })
        self.assertLessEqual(imports["测试/只读轴码与主轨道障碍验证.py"], {
            "__future__", "argparse", "collections", "hashlib", "itertools", "json",
            "math", "pathlib",
        })
        self.assertNotIn("typeb.core.research", imports["测试/只读轴码与主轨道障碍验证.py"])
        self.assertNotIn("typeb.rowmotion.central_dynamics", imports["测试/只读轴码与主轨道障碍验证.py"])
        self.assertNotIn("typeb.rowmotion.band_refinement", imports["测试/只读轴码与主轨道障碍验证.py"])
        self.assertNotIn("typeb.rowmotion.axis_lehmer", imports["测试/只读轴码与主轨道障碍验证.py"])


if __name__ == "__main__":
    unittest.main()
