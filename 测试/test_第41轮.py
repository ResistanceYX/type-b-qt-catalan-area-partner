#!/usr/bin/env python3
"""第 41 轮：中心折叠、行运动等变与轨道重数闭式。"""

from __future__ import annotations

import ast
import collections
import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from typeb.rowmotion import central_dynamics as cd
from typeb.core import research
from typeb.coordinates import two_row


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读中心折叠与行运动验证.py"
COMMITTED_HASH = "eb9008f33ada4b2c2280c44b0eb0da25ef36cf7488075de3c54facc59f7c3590"


class RoundFortyOneTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = cd.build_analysis(3)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0,
                      digest: str | None = None):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        if digest:
            command += ["--sha256", digest]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_zero_full_axis_and_ordinary_dyck_area_doubling(self):
        for n in range(1, 21):
            zero = "NE" * n
            full = "N" * (2 * n)
            self.assertEqual(cd.folded_ideal(zero), frozenset())
            self.assertEqual(cd.detailed_record(zero)["k"], 0)
            self.assertEqual(cd.folded_ideal(full), cd.type_a_poset(n))
            self.assertEqual(cd.shape_excess(full), n)
            self.assertEqual(research.area(full), n * n)
            self.assertEqual(len(cd.folded_ideal(full)), 2 * n * n - n)
            self.assertEqual(cd.axis_cells(n), research.root_poset_cells(n) & cd.type_a_poset(n)
                             & frozenset((i, 2 * n - 1 - i) for i in range(n)))
        for word in ("NE", "NNEE", "NNENEE", "NNEENE"):
            n = len(word) // 2
            two_row.validate_word(n, word)
            self.assertEqual(cd.shape_excess(word), 0)
            self.assertEqual(len(cd.folded_ideal(word)), 2 * research.area(word))
        example = cd.detailed_record("NNEE")
        self.assertEqual((example["area"], example["folded_area"], example["k"]), (1, 2, 0))

    def test_all_small_covers_have_off_axis_pair_or_single_axis_jump(self):
        for n in range(1, 5):
            axis = cd.axis_cells(n)
            for word in research.enumerate_paths(n):
                I, J = research.path_cells(word), cd.folded_ideal(word)
                k = cd.shape_excess(word)
                for cover in research.local_covers(word):
                    new_I, new_J = research.path_cells(cover), cd.folded_ideal(cover)
                    self.assertEqual(len(new_I - I), 1)
                    self.assertFalse(I - new_I)
                    added = next(iter(new_I - I))
                    terminal = cover[:-1] == word[:-1] and word.endswith("E") and cover.endswith("N")
                    if terminal:
                        self.assertIn(added, axis)
                        self.assertEqual(cd.shape_excess(cover), k + 1)
                        self.assertEqual(new_J - J, {added})
                        self.assertEqual(len(new_J) - len(J), 1)
                    else:
                        self.assertNotIn(added, axis)
                        self.assertEqual(cd.shape_excess(cover), k)
                        self.assertEqual(new_J - J, {added, cd.theta(added, n)})
                        self.assertEqual(len(new_J) - len(J), 2)
                    self.assertFalse(J - new_J)

    def test_generator_toggle_and_ab_equivariance_and_wrong_toggle_direction(self):
        for n in range(1, 5):
            A, B = cd.type_a_poset(n), research.root_poset_cells(n)
            A_below, _ = cd.relation_data(A)
            B_below, B_above = cd.relation_data(B)
            for word in research.enumerate_paths(n):
                I, J = research.path_cells(word), cd.folded_ideal(word)
                generated = cd.rowmotion(I, B, B_below)
                toggled = cd.toggle_rowmotion(I, B, B_below, B_above)
                lifted = cd.rowmotion(J, A, A_below)
                self.assertEqual(generated, toggled)
                self.assertEqual(lifted & B, generated)
                self.assertEqual(lifted, generated | frozenset(cd.theta(p, n) for p in generated))

        # Preserve the failed minimal-first experiment as a precise negative regression.
        n = 2
        B = research.root_poset_cells(n)
        below, above = cd.relation_data(B)
        extension = list(reversed(cd.reverse_linear_extension(B, below)))
        differences = []
        for word in research.enumerate_paths(n):
            current = set(research.path_cells(word))
            for p in extension:
                if p in current:
                    if not (above[p] & current):
                        current.remove(p)
                elif below[p] <= current:
                    current.add(p)
            if frozenset(current) != cd.rowmotion(research.path_cells(word), B, below):
                differences.append(word)
        self.assertTrue(differences)

    def test_q_lucas_orbit_formula_and_actual_low_order_orbits(self):
        cd.verify_closed_formulas(80)
        expected_histograms = [
            {2: 1},
            {2: 1, 4: 1},
            {2: 1, 6: 3},
            {2: 1, 4: 1, 8: 8},
            {2: 1, 10: 25},
            {2: 1, 4: 1, 6: 3, 12: 75},
            {2: 1, 14: 245},
            {2: 1, 4: 1, 8: 8, 16: 800},
        ]
        for n, expected in enumerate(expected_histograms, 1):
            self.assertEqual(cd.expected_orbit_histogram(n), expected)
            self.assertEqual(sum(expected.values()), (1, 2, 4, 10, 26, 80, 246, 810)[n - 1])
        for n in range(1, 5):
            histogram = collections.Counter(len(orbit) for orbit in cd.rowmotion_orbits(n))
            self.assertEqual(dict(histogram), expected_histograms[n - 1])
        self.assertEqual(cd.gaussian_root_value(2, 0), 6)
        self.assertEqual([cd.gaussian_root_value(2, r) for r in range(4)], [6, 0, 2, 0])
        self.assertEqual(cd.area_coefficients(2), [1, 2, 1, 1, 1])
        self.assertEqual(cd.gaussian_coefficients(2), [1, 1, 2, 1, 1])
        self.assertNotEqual(cd.area_coefficients(2), cd.gaussian_coefficients(2))
        self.assertEqual([cd.mobius(i) for i in range(1, 11)], [1, -1, -1, 0, -1, 1, -1, 0, 0, 1])
        self.assertEqual([cd.euler_phi(i) for i in range(1, 11)], [1, 1, 2, 2, 4, 2, 6, 4, 6, 4])

    def test_metadata_counts_and_no_partner_boundary(self):
        rows = self.small["folding_and_rowmotion_regression"]
        self.assertEqual(sum(row["paths_checked"] for row in rows), 28)
        self.assertEqual(sum(row["valley_covers_checked"] for row in rows), 23)
        self.assertEqual(sum(row["terminal_covers_checked"] for row in rows), 14)
        self.assertTrue(all(row["orbit_size_formula_regression_passed"] for row in rows))
        self.assertEqual(self.small["representative_examples"]["order_two_csp"]["fixed_points"], [6, 0, 2, 0])
        metadata = self.small["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertTrue(metadata["known_csp_reproduced_not_claimed_new"])
        self.assertFalse(metadata["balanced_word_equivariant_bijection_constructed"])
        self.assertFalse(metadata["area_generating_polynomial_used_for_csp"])
        self.assertFalse(metadata["finite_enumeration_used_as_orbit_classification_proof"])
        self.assertEqual(metadata["closed_orbit_and_fixed_point_formulas_checked_through_order"], 80)
        self.assertEqual(metadata["new_chains_added_to_official_family"], 0)
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])

    def test_small_independent_normal_optimized_hash_and_tampering(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "small.json"
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            for optimized in (False, True):
                self.run_read_only(path, optimized=optimized, digest=digest)
            alterations = []
            changed = copy.deepcopy(self.small)
            changed["metadata"]["target_file_read"] = True
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["folding_and_rowmotion_regression"][2]["folded_area_sum"] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["folding_and_rowmotion_regression"][2]["orbit_size_histogram"]["6"] -= 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["folding_and_rowmotion_regression"][2]["path_rows_sha256"] = "0" * 64
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["folding_and_rowmotion_regression"][1]["gaussian_root_values_by_q_lucas"][1] = 2
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["ordinary_dyck_area_doubling"]["folded_area"] = 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["minimum_terminal_cover"]["kind"] = "valley"
            alterations.append(changed)
            for altered in alterations:
                path.write_text(json.dumps(altered, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path, expected=1, digest="0" * 64)

    def test_committed_independent_normal_optimized_and_hash(self):
        committed = ROOT / "见证/行运动/central-dynamics.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)
        for optimized in (False, True):
            result = self.run_read_only(committed, optimized=optimized, digest=COMMITTED_HASH)
            output = json.loads(result.stdout)
            self.assertEqual(output["n_records"], 8)
            self.assertEqual(output["paths_checked"], 17576)
            self.assertEqual(output["folded_area_identity_checks"], 17576)
            self.assertEqual(output["ab_rowmotion_equivariance_checks"], 17576)
            self.assertEqual(output["generator_toggle_rowmotion_matches"], 17576)
            self.assertEqual(output["valley_covers_checked"], 58283)
            self.assertEqual(output["terminal_covers_checked"], 8788)
            self.assertEqual(output["known_csp_regressions_passed"], 8)
            self.assertEqual(output["new_chains_added_to_official_family"], 0)
            self.assertFalse(output["natural_area_partner_claimed"])
            self.assertFalse(output["complete_decomposition_claimed"])

    def test_cli_safety_determinism_and_optimized_project_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/rowmotion/central_dynamics.py", "--max-n", "3"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/rowmotion/central_dynamics.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/rowmotion/central_dynamics.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)

    def test_dependency_boundary_and_explicit_exceptions(self):
        imports = {}
        for filename in ("src/typeb/rowmotion/central_dynamics.py", "测试/只读中心折叠与行运动验证.py"):
            source = (ROOT / filename).read_text()
            tree = ast.parse(source)
            self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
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
        self.assertLessEqual(imports["src/typeb/rowmotion/central_dynamics.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "math",
            "pathlib", "typeb.core.research", "typeb.coordinates.two_row",
        })
        self.assertLessEqual(imports["测试/只读中心折叠与行运动验证.py"], {
            "__future__", "argparse", "collections", "hashlib", "json", "math", "pathlib",
        })
        for forbidden in ("typeb.core.research", "typeb.coordinates.two_row", "typeb.rowmotion.central_dynamics"):
            self.assertNotIn(forbidden, imports["测试/只读中心折叠与行运动验证.py"])


if __name__ == "__main__":
    unittest.main()
