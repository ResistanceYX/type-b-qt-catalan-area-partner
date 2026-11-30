#!/usr/bin/env python3
"""第 42 轮：斜带主轨道、饱和精炼与折叠秩跳序列。"""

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

from typeb.rowmotion import band_refinement as br
from typeb.rowmotion import central_dynamics as cd
from typeb.chains import principal_chains
from typeb.core import research


ROOT = Path(__file__).resolve().parents[1]
READ_ONLY = ROOT / "测试" / "只读斜带轨道与精炼验证.py"
COMMITTED_HASH = "5a736dc211288db32f431a400f633513464dce02e9ac72a0988a0e8cf96dbb7b"


class RoundFortyTwoTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = br.build_analysis(3)

    def run_read_only(self, path: Path, optimized: bool = False, expected: int = 0,
                      digest: str | None = None):
        command = [sys.executable] + (["-O"] if optimized else []) + [str(READ_ONLY), str(path)]
        if digest:
            command += ["--sha256", digest]
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_principal_words_area_axis_and_closed_regressions(self):
        br.verify_closed_formulas(80)
        for n in range(1, 21):
            self.assertEqual(len(br.principal_orbit(n)), 2 * n)
            for r in range(2 * n):
                word = br.principal_word(n, r)
                expected = "N" * (r + 1) + "".join(
                    "E" if t % 2 == 0 else "N" for t in range(2 * n - r - 1))
                self.assertEqual(word, expected)
                self.assertEqual(len(word), 2 * n)
                self.assertEqual(br.band_area(n, r), r * n - (r * r) // 4)
                self.assertEqual(br.band_axis_count(n, r), (r + 1) // 2)
                self.assertEqual(word.count("N") - n, br.band_axis_count(n, r))
            self.assertEqual(br.band_area(n, 0), 0)
            self.assertEqual(br.band_area(n, 2 * n - 1), n * n)

    def test_band_rowmotion_generators_and_path_correspondence(self):
        for n in range(1, 6):
            row = br.verify_order(n, exhaustive=False)
            self.assertEqual(row["band_rowmotion_cycles_checked"], 2 * n)
            self.assertEqual(row["minimal_complement_diagonal_checks"], 2 * n - 1)
            B = research.root_poset_cells(n)
            below, _ = cd.relation_data(B)
            for r in range(2 * n - 1):
                ideal = br.band_ideal(n, r)
                outside = B - ideal
                generators = frozenset(p for p in outside if not (below[p] & outside))
                self.assertEqual(generators, frozenset(br.diagonal_cells(n, r)))
                self.assertEqual(cd.rowmotion(ideal, B, below), br.band_ideal(n, r + 1))
            self.assertEqual(cd.rowmotion(br.band_ideal(n, 2 * n - 1), B, below),
                             frozenset())

    def test_canonical_axis_last_chain_is_saturated_longest_string(self):
        for n in range(1, 9):
            chain = br.refined_word_chain(n)
            self.assertEqual(len(chain), n * n + 1)
            self.assertEqual(len(set(chain)), len(chain))
            self.assertEqual([research.area(word) for word in chain], list(range(n * n + 1)))
            self.assertTrue(all(upper in research.local_covers(lower)
                                for lower, upper in zip(chain, chain[1:])))
            for r in range(2 * n):
                self.assertEqual(chain[br.band_area(n, r)], br.principal_word(n, r))
            self.assertEqual((0, n * n + 1, 0),
                             (0, len(chain), (n * n + 1 - len(chain)) // 2))

    def test_all_refinements_through_four_and_folded_sequence_factorial(self):
        expected_counts = [1, 2, 24, 3456]
        for n in range(1, 5):
            paths = research.enumerate_paths(n)
            lookup = {research.path_cells(word): word for word in paths}
            seen = set()
            jump_sequences = set()
            for choice in br.all_refinement_choices(n):
                chain = tuple(br.refined_word_chain(n, choice, lookup))
                self.assertNotIn(chain, seen)
                seen.add(chain)
                jumps = tuple((2 * research.area(upper) - cd.shape_excess(upper)) - (
                    2 * research.area(lower) - cd.shape_excess(lower))
                    for lower, upper in zip(chain, chain[1:]))
                self.assertTrue(set(jumps) <= {1, 2})
                jump_sequences.add(jumps)
            self.assertEqual(len(seen), expected_counts[n - 1])
            self.assertEqual(len(seen), br.refinement_multiplicity(n))
            self.assertEqual(len(jump_sequences), math.factorial(n))
        self.assertEqual(br.refinement_multiplicity(5), 9953280)

    def test_axis_last_blocks_and_folded_jumps(self):
        for n in range(1, 21):
            axis = cd.axis_cells(n)
            roots = br.canonical_root_order(n)
            jumps = []
            current_k = 0
            current_folded = 0
            for r in range(2 * n - 1):
                block = br.diagonal_cells(n, r)
                axis_members = [p for p in block if p in axis]
                self.assertEqual(len(axis_members), 1 if r % 2 == 0 else 0)
                if axis_members:
                    self.assertEqual(block[-1], axis_members[0])
                    self.assertEqual(axis_members[0], (n - r // 2 - 1, n + r // 2))
                for p in block:
                    jump = 1 if p in axis else 2
                    jumps.append(jump)
                    current_folded += jump
                    current_k += int(p in axis)
            self.assertEqual(current_k, n)
            self.assertEqual(current_folded, 2 * n * n - n)
            self.assertEqual(len(jumps), n * n)
            self.assertEqual(roots, tuple(p for r in range(2 * n - 1)
                                          for p in br.diagonal_cells(n, r)))

    def test_existing_principal_chain_is_a_band_choice_only_at_order_two(self):
        old_two = tuple(principal_chains.principal_chain(2))
        all_two = {tuple(br.refined_word_chain(2, choice))
                   for choice in br.all_refinement_choices(2)}
        self.assertIn(old_two, all_two)
        for n in range(3, 11):
            roots = principal_chains.principal_root_order(n)
            self.assertEqual(roots[:3], [(n - 1, n), (n - 2, n - 1), (n - 2, n)])
            self.assertEqual(roots[2][1] - roots[2][0], 2)
            self.assertEqual(len(br.diagonal_cells(n, 0)), n)
            # Every band refinement must finish the n cells of diagonal one first.
            self.assertGreater(n, 2)
        canonical = br.refined_word_chain(3)
        self.assertNotEqual(canonical, principal_chains.principal_chain(3))
        self.assertEqual(len(set(canonical) & set(principal_chains.principal_chain(3))), 4)

    def test_metadata_and_evidence_boundary(self):
        metadata = self.small["metadata"]
        self.assertFalse(metadata["construction_reads_target_coefficients"])
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["solver_used"])
        self.assertTrue(metadata["known_principal_string_preexisting"])
        self.assertFalse(metadata["new_chain_family_is_pairwise_disjoint"])
        self.assertFalse(metadata["refinement_multiplicity_is_target_string_multiplicity"])
        self.assertEqual(metadata["new_chains_added_to_official_family"], 0)
        self.assertFalse(metadata["chain_count_or_coverage_changed"])
        self.assertFalse(metadata["natural_area_partner_found"])
        self.assertFalse(metadata["complete_path_decomposition"])
        rows = self.small["band_refinement_regression"]
        self.assertEqual([row["refinement_multiplicity_formula"] for row in rows], [1, 2, 24])
        self.assertEqual([row["folded_jump_sequence_multiplicity_formula"] for row in rows], [1, 2, 6])
        self.assertEqual(sum(row["exhaustive_refinement_orders_checked"] for row in rows), 27)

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
            changed["band_refinement_regression"][2]["principal_areas"][2] += 1
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["band_refinement_regression"][2]["diagonal_sizes"][0] = 2
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["band_refinement_regression"][2]["canonical_axis_last_chain"][1] = "NENENN"
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["band_refinement_regression"][2]["exhaustive_refinement_orders_checked"] = 23
            alterations.append(changed)
            changed = copy.deepcopy(self.small)
            changed["representative_examples"]["order_three_principal_orbit"][0] = "NNNNNN"
            alterations.append(changed)
            for changed in alterations:
                path.write_text(json.dumps(changed, ensure_ascii=False, indent=2) + "\n")
                self.run_read_only(path, optimized=True, expected=1)
            path.write_text(json.dumps(self.small, ensure_ascii=False, indent=2) + "\n")
            self.run_read_only(path, expected=1, digest="0" * 64)

    def test_committed_independent_normal_optimized_and_hash(self):
        committed = ROOT / "见证/行运动/band-refinement.json"
        self.assertEqual(hashlib.sha256(committed.read_bytes()).hexdigest(), COMMITTED_HASH)
        for optimized in (False, True):
            result = self.run_read_only(committed, optimized, digest=COMMITTED_HASH)
            output = json.loads(result.stdout)
            self.assertEqual(output["n_records"], 8)
            self.assertEqual(output["principal_orbits_checked"], 8)
            self.assertEqual(output["band_rowmotion_cycles_checked"], 72)
            self.assertEqual(output["saturated_refinement_orders_checked"], 3483)
            self.assertFalse(output["target_file_read"])
            self.assertFalse(output["project_modules_imported"])
            self.assertEqual(output["new_chains_added_to_official_family"], 0)
            self.assertFalse(output["natural_area_partner_claimed"])
            self.assertFalse(output["complete_decomposition_claimed"])

    def test_cli_safety_determinism_dependencies_and_optimized_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "rebuilt.json"
            base = [sys.executable, "src/typeb/rowmotion/band_refinement.py", "--max-n", "3"]
            result = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(output.read_text()), self.small)
            again = subprocess.run(base + ["--output", str(output)], cwd=ROOT,
                                   text=True, capture_output=True)
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("refusing to overwrite", again.stderr)
            verified = subprocess.run([sys.executable, "src/typeb/rowmotion/band_refinement.py",
                                       "--verify", str(output)], cwd=ROOT,
                                      text=True, capture_output=True)
            self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
            optimized = subprocess.run([sys.executable, "-O", "src/typeb/rowmotion/band_refinement.py",
                                        "--verify", str(output)], cwd=ROOT,
                                       text=True, capture_output=True)
            self.assertNotEqual(optimized.returncode, 0)

        imports = {}
        for filename in ("src/typeb/rowmotion/band_refinement.py", "测试/只读斜带轨道与精炼验证.py",
                         "测试/test_第42轮.py"):
            source = (ROOT / filename).read_text()
            tree = ast.parse(source)
            self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)))
            if filename.endswith("test_第42轮.py"):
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
        self.assertLessEqual(imports["src/typeb/rowmotion/band_refinement.py"], {
            "__future__", "argparse", "hashlib", "itertools", "json", "math",
            "pathlib", "typeb.rowmotion.central_dynamics", "typeb.core.research",
        })
        self.assertLessEqual(imports["测试/只读斜带轨道与精炼验证.py"], {
            "__future__", "argparse", "hashlib", "itertools", "json", "math", "pathlib",
        })
        self.assertNotIn("typeb.core.research", imports["测试/只读斜带轨道与精炼验证.py"])
        self.assertNotIn("typeb.rowmotion.central_dynamics", imports["测试/只读斜带轨道与精炼验证.py"])
        self.assertNotIn("typeb.rowmotion.band_refinement", imports["测试/只读斜带轨道与精炼验证.py"])


if __name__ == "__main__":
    unittest.main()
