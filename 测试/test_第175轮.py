#!/usr/bin/env python3
"""第175轮聚焦验收：Mamede 秩一根纤维的面积、高度与覆盖。"""
from __future__ import annotations

from collections import Counter
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import mamede_rank_one_area as mm
from typeb.transport import simion_diagonal_boolean_area as sd

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "mamede-rank-one-area.json"
INDEPENDENT = ROOT / "测试" / "只读Mamede秩一面积验证.py"
EXPECTED_HASH = "20eb6307381b30b863c5eee4ffcf36b263bc6fa75a9b769e1e685d72ad468e2b"


def environment() -> dict[str, str]:
    env = os.environ.copy()
    old = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(ROOT / "src") + (os.pathsep + old if old else "")
    return env


def independent_module():
    spec = importlib.util.spec_from_file_location("round175_independent", INDEPENDENT)
    if spec is None or spec.loader is None:
        raise RuntimeError("cannot load independent verifier")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Round175Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.saved = json.loads(WITNESS.read_bytes())
        cls.orders = [mm.verify_root_order(n) for n in range(1, 11)]

    def test_01_root_coordinates_recovered_from_euclidean_vectors(self) -> None:
        independent = independent_module()
        for n in range(1, 21):
            roots = mm.positive_roots(n)
            self.assertEqual(len(roots), n * n)
            self.assertEqual(len(set(roots)), n * n)
            for root in roots:
                coordinates = mm.simple_coordinates(n, root)
                vector = mm.root_vector(n, root)
                self.assertEqual(mm.coordinate_vector(n, coordinates), vector)
                self.assertEqual(independent.recover_coordinates(n, vector), coordinates)
                self.assertEqual(sum(coordinates), mm.height(root))
                self.assertEqual(independent.height(vector), mm.height(root))

    def test_02_euclidean_reflections_and_three_area_formulas(self) -> None:
        independent = independent_module()
        examples = {
            ("short", 1, 0): ((-1, 2, 3), 1),
            ("short", 2, 0): ((1, -2, 3), 3),
            ("difference", 3, 1): ((3, 2, 1), 3),
            ("difference", 3, 2): ((1, 3, 2), 1),
            ("sum", 3, 1): ((-3, 2, -1), 6),
            ("sum", 3, 2): ((1, -3, -2), 8),
        }
        for root, (w, area) in examples.items():
            self.assertEqual(mm.reflection(3, root), w)
            self.assertEqual(mm.transported_area(w), area)
            self.assertEqual(sd.compact_area(w), area)
        for n in range(1, 11):
            for root, vector in zip(mm.positive_roots(n), independent.positive_root_vectors(n)):
                w = mm.reflection(n, root)
                self.assertEqual(independent.reflection(n, vector), w)
                self.assertTrue(kd.is_noncrossing(w))
                self.assertEqual(kd.reflection_length(w), 1)
                self.assertEqual(mm.transported_area(w), mm.area_formula(root))
                self.assertEqual(independent.transported_area(w), mm.area_formula(root))

    def test_03_height_floor_identity_and_formula_replay(self) -> None:
        for n in range(1, 51):
            for root in mm.positive_roots(n):
                area = mm.area_formula(root)
                self.assertEqual(area, mm.area_from_height(root))
                self.assertEqual(area // 2, mm.height(root) - 1)
                expected_parity = 0 if root[0] == "sum" else 1
                self.assertEqual(area % 2, expected_parity)
        replay = mm.verify_formula_replay()
        self.assertEqual(replay["root_formula_cells_checked"], 42925)
        self.assertEqual(replay["formula_cover_edges_checked"], 82075)
        self.assertEqual(replay["height_floor_identity_checks"], 42925)

    def test_04_full_rank_one_nc_comparison_through_order_five(self) -> None:
        expected_nc_counts = [2, 6, 20, 70, 252]
        for n, expected_count in enumerate(expected_nc_counts, 1):
            images = {mm.reflection(n, root) for root in mm.positive_roots(n)}
            all_nc = kd.nc_elements(n)
            rank_one = {w for w in all_nc if kd.reflection_length(w) == 1}
            self.assertEqual(len(all_nc), expected_count)
            self.assertEqual(rank_one, images)
            self.assertEqual(len(rank_one), n * n)
        self.assertEqual(self.saved["summary"]["signed_permutations_scanned_for_full_rank_one_comparison"], 4282)
        self.assertEqual(self.saved["summary"]["nc_elements_scanned_for_full_rank_one_comparison"], 350)
        self.assertEqual(self.saved["summary"]["full_rank_one_nc_elements_matched"], 55)

    def test_05_area_polynomial_coefficients_and_total_area(self) -> None:
        expected_n3 = {1: 3, 3: 2, 4: 1, 5: 1, 6: 1, 8: 1}
        self.assertEqual(dict(mm.formula_histogram(3)), expected_n3)
        expected_totals = [1, 9, 32, 78, 155, 271, 434, 652, 933, 1285]
        for n, expected in enumerate(expected_totals, 1):
            histogram = mm.formula_histogram(n)
            self.assertEqual(sum(histogram.values()), n * n)
            self.assertEqual(histogram[1], n)
            self.assertEqual(sum(area * count for area, count in histogram.items()), expected)
            self.assertEqual(mm.total_area_formula(n), expected)
        self.assertEqual([row["total_area"] for row in self.orders], expected_totals)

    def test_06_complete_cover_classification_and_delta_law(self) -> None:
        for n in range(1, 11):
            formula = mm.formula_covers(n)
            self.assertEqual(formula, mm.brute_covers(n))
            self.assertEqual(len(formula), (n - 1) * (2 * n - 1))
            deltas = Counter(mm.area_formula(upper) - mm.area_formula(lower)
                             for lower, upper in formula)
            self.assertEqual(deltas, mm.cover_delta_formula(n))
            self.assertEqual(set(deltas), set() if n == 1 else {1, 2})
            for lower, upper in formula:
                self.assertEqual(mm.height(upper), mm.height(lower) + 1)
        edges = set(mm.formula_covers(4))
        self.assertIn((("short", 2, 0), ("sum", 2, 1)), edges)
        self.assertIn((("difference", 4, 1), ("short", 4, 0)), edges)
        self.assertIn((("sum", 4, 2), ("sum", 4, 3)), edges)

    def test_07_independent_simple_addition_equals_both_cover_methods(self) -> None:
        independent = independent_module()
        for n in range(1, 11):
            vectors = independent.positive_root_vectors(n)
            added = independent.addition_covers(n, vectors)
            reduced = independent.transitive_reduction_covers(n, vectors)
            self.assertEqual(added, reduced)
            added_labels = [(independent.root_label(a), independent.root_label(b))
                            for a, b in added]
            formula_labels = [(mm.root_label(a), mm.root_label(b))
                              for a, b in mm.formula_covers(n)]
            self.assertEqual(added_labels, formula_labels)

    def test_08_order_three_records_and_order_four_cover_records(self) -> None:
        rows = self.saved["order_three_root_records"]
        self.assertEqual([row["root"] for row in rows],
                         ["e1", "e2", "e3", "e2-e1", "e2+e1",
                          "e3-e1", "e3+e1", "e3-e2", "e3+e2"])
        self.assertEqual([row["area"] for row in rows], [1, 3, 5, 1, 4, 3, 6, 1, 8])
        self.assertEqual([row["height"] for row in rows], [1, 2, 3, 1, 3, 2, 4, 1, 5])
        for row in rows:
            self.assertEqual(row["reflection_length"], 1)
            self.assertEqual(row["area"], row["area_formula"])
            self.assertEqual(row["floor_area_over_two_plus_one"], row["height"])
        covers = self.saved["order_four_cover_records"]
        self.assertEqual(len(covers), 21)
        self.assertEqual(Counter(row["area_delta"] for row in covers), Counter({1: 3, 2: 18}))
        self.assertTrue(all(row["area_delta"] > 0 for row in covers))


    def test_09_exhaustive_census_and_summary_boundaries(self) -> None:
        self.assertEqual(sum(row["positive_roots_checked"] for row in self.orders), 385)
        self.assertEqual(sum(row["reflection_nc_rank_one_checks"] for row in self.orders), 385)
        self.assertEqual(sum(row["direct_rev_brenti_area_checks"] for row in self.orders), 385)
        self.assertEqual(sum(row["compact_area_checks"] for row in self.orders), 385)
        self.assertEqual(sum(row["root_poset_covers_checked"] for row in self.orders), 615)
        summary = self.saved["summary"]
        self.assertEqual(summary["root_exhaustive_order_range"], [1, 10])
        self.assertEqual(summary["full_nc_rank_one_order_range"], [1, 5])
        self.assertEqual(summary["formula_order_range"], [1, 50])
        for key in ("saved_target_coefficients_used", "natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(summary[key])

    def test_10_scope_is_rank_one_not_a_partner(self) -> None:
        self.assertIn("Only rank one", self.saved["arbitrary_order_results"]["scope"])
        self.assertIn("strictly increases", self.saved["arbitrary_order_results"]["monotonicity"])
        boundary = self.saved["evidence_boundary"]
        self.assertIn("n^2 elements", boundary["not_a_partner_result"])
        self.assertIn("not the full NC set", boundary["not_a_partner_result"])
        self.assertIn("Not run", boundary["saved_target_audit"])
        self.assertIn("Do not scan higher ranks", boundary["stop_rule"])
        for key in ("natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(boundary[key])

    def test_11_main_witness_rebuild_hash_and_summary(self) -> None:
        result = mm.verify_witness()
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, mm.canonical_bytes(result))
        self.assertEqual(len(raw), 15997)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(result["summary"]["positive_roots_checked"], 385)
        self.assertEqual(result["summary"]["root_poset_covers_checked"], 615)
        self.assertEqual(result["summary"]["formula_root_cells_checked"], 42925)
        self.assertEqual(result["summary"]["formula_cover_edges_checked"], 82075)
        self.assertFalse(result["summary"]["saved_target_coefficients_used"])
        self.assertFalse(result["summary"]["original_problem_solved"])

    def test_12_independent_stdlib_normal_and_optimized_byte_replays(self) -> None:
        outputs = []
        for option in ([], ["-O"]):
            completed = subprocess.run([sys.executable, *option, str(INDEPENDENT)], cwd=ROOT,
                                       env=environment(), check=True, capture_output=True)
            self.assertEqual(completed.stdout, WITNESS.read_bytes())
            outputs.append(completed.stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(hashlib.sha256(outputs[0]).hexdigest(), EXPECTED_HASH)

    def test_13_main_cli_optimized_refusal_overwrite_and_tampering(self) -> None:
        script = ROOT / "src/typeb/transport/mamede_rank_one_area.py"
        subprocess.run([sys.executable, str(script), "--verify"], cwd=ROOT,
                       env=environment(), check=True, capture_output=True, text=True)
        refused = subprocess.run([sys.executable, "-O", str(script), "--verify"], cwd=ROOT,
                                 env=environment(), capture_output=True, text=True)
        self.assertEqual(refused.returncode, 2)
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "new.json"
            mm.write_new({"round": 175}, output)
            with self.assertRaises(mm.VerificationError):
                mm.write_new({"round": 176}, output)
            tampered_data = json.loads(WITNESS.read_bytes())
            tampered_data["summary"]["positive_roots_checked"] += 1
            tampered = Path(folder) / "tampered.json"
            tampered.write_bytes(mm.canonical_bytes(tampered_data))
            with mock.patch.object(mm, "build_analysis", return_value=self.saved):
                with self.assertRaises(mm.VerificationError):
                    mm.verify_witness(tampered)

    def test_14_no_saved_target_solver_assert_or_candidate_side_file(self) -> None:
        paths = (ROOT / "src/typeb/transport/mamede_rank_one_area.py", INDEPENDENT)
        for path in paths:
            text = path.read_text()
            self.assertNotIn("data/polynomials.json", text)
            self.assertNotIn("load_targets", text)
            self.assertNotIn("gurobi", text.lower())
            self.assertNotIn("z3", text.lower())
            self.assertNotIn("assert ", text)
        independent_text = INDEPENDENT.read_text()
        self.assertNotIn("from typeb", independent_text)
        self.assertNotIn("import typeb", independent_text)
        self.assertFalse(self.saved["metadata"]["target_file_read"])
        self.assertFalse(self.saved["metadata"]["saved_target_compared"])
        self.assertFalse(self.saved["metadata"]["solver_used"])
        self.assertIn("Not run", self.saved["evidence_boundary"]["saved_target_audit"])
        self.assertFalse((ROOT / "见证/运输/mamede-rank-one-area.candidate.json").exists())

    def test_15_registry_documentation_quick_entry_and_old_witnesses(self) -> None:
        import yaml
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text())
        self.assertEqual(registry["snapshot"]["through_round"], 186)
        self.assertEqual(len(registry["claims"]), 300)
        claims = {row["id"]: row for row in registry["claims"]}
        for identifier in ("T251", "T252", "T253"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/Mamede秩一面积根高度.md").read_text()
        for phrase in ("明确文献复现", "公开未检出", "不构成外部首创", "不开始第176轮"):
            self.assertIn(phrase, theorem)
        quick = (ROOT / "测试/快速检查.py").read_text()
        self.assertIn("只读Mamede秩一面积验证.py", quick)
        self.assertIn("mamede_rank_one_area.py", quick)
        expected = {
            "见证/运输/simion-diagonal-boolean-area.json":
                "26d0a4fa74bca42787bb2ce566ede6bc8d20820804d8e3748eb04b05cb15d802",
            "见证/运输/kreweras-dual-area.json":
                "b171400c1882e0362b37e18681670cc458783607c3d3490acae41468febe780f",
            "见证/运输/self-conjugate-successor.json":
                "38b37ac4edebac6fa9e422c6f7b2de9e5099b2d8c43e3f01b0901263e00f46c8",
            "见证/运输/stump-reverse-major.json":
                "cfc8149f170cbb0360acbc2d96fac2a466b41f3ccf9d88f60b2d17712cf0df8e",
            "见证/运输/reiner-block-type-area.json":
                "d94b5484f6f540e95fb309813a76c261ec5205111fb61eddc42cfd932beeaa37",
        }
        for relative, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
