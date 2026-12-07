#!/usr/bin/env python3
"""第176轮聚焦验收：Mamede 秩二映射、逐根面积可加性与分支计数。"""
from __future__ import annotations

from collections import Counter
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import mamede_rank_two_area as mm
from typeb.transport import simion_diagonal_boolean_area as sd

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "mamede-rank-two-area.json"
INDEPENDENT = ROOT / "测试" / "只读Mamede秩二面积验证.py"
EXPECTED_HASH = "1de3e0d9dffd43e6f7344bd4a417682adff2209432aa675eb2eeb8aae0b21a06"


def environment() -> dict[str, str]:
    env = os.environ.copy()
    old = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(ROOT / "src") + (os.pathsep + old if old else "")
    return env


def independent_module():
    spec = importlib.util.spec_from_file_location("round176_independent", INDEPENDENT)
    if spec is None or spec.loader is None:
        raise RuntimeError("cannot load independent verifier")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Round176Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.saved = json.loads(WITNESS.read_bytes())
        cls.orders = [mm.verify_order(n) for n in range(2, 11)]

    def test_01_canonical_pair_and_complete_type_classification(self) -> None:
        for n in range(2, 11):
            roots = rank1.positive_roots(n)
            seen = set()
            for raw in itertools.combinations(roots, 2):
                if rank1.root_leq(n, *raw) or rank1.root_leq(n, raw[1], raw[0]):
                    continue
                pair = mm.canonical_pair(n, raw)
                self.assertLess(pair[0][1], pair[1][1])
                self.assertEqual(mm.canonical_pair(n, pair[::-1]), pair)
                seen.add(pair)
                if mm.connected(pair):
                    self.assertIn((pair[0][0], pair[1][0]), {
                        ("short", "difference"), ("difference", "difference"),
                        ("sum", "short"), ("sum", "difference"), ("sum", "sum")})
            self.assertEqual(len(seen), mm.choose(n, 2) ** 2)

    def test_02_all_seven_explicit_mapping_branches(self) -> None:
        examples = [
            (("short", 2, 0), ("difference", 4, 1)),
            (("difference", 3, 1), ("difference", 4, 2)),
            (("sum", 3, 1), ("short", 4, 0)),
            (("sum", 3, 2), ("difference", 4, 1)),
            (("sum", 3, 1), ("difference", 4, 2)),
            (("sum", 3, 2), ("sum", 4, 1)),
        ]
        expected = [
            (("short", 4, 0), ("difference", 2, 1)),
            (("difference", 4, 1), ("difference", 3, 2)),
            (("sum", 4, 1), ("short", 3, 0)),
            (("sum", 4, 3), ("difference", 2, 1)),
            (("sum", 4, 1), ("difference", 3, 2)),
            (("sum", 3, 2), ("sum", 4, 1)),
        ]
        for pair, image in zip(examples, expected):
            actual, branch = mm.mamede_pair(4, pair)
            self.assertEqual(actual, image)
            self.assertNotEqual(branch, "disconnected")
        disconnected = (("short", 2, 0), ("difference", 4, 2))
        self.assertEqual(mm.mamede_pair(4, disconnected),
                         (disconnected, "disconnected"))
        records = self.saved["order_four_pair_records"]
        self.assertEqual({row["branch"] for row in records}, set(mm.BRANCHES))

    def test_03_generic_independent_mapping_not_endpoint_table(self) -> None:
        independent = independent_module()
        for n in range(2, 11):
            vectors = independent.positive_roots(n)
            for a, b in itertools.combinations(vectors, 2):
                if independent.root_leq(a, b) or independent.root_leq(b, a):
                    continue
                pair = independent.canonical_pair((a, b))
                image, branch = independent.mamede_pair(pair)
                typed = tuple(independent.classify(root) for root in pair)
                typed = mm.canonical_pair(n, typed)
                main_image, main_branch = mm.mamede_pair(n, typed)
                recovered = tuple(independent.classify(root) for root in image)
                self.assertEqual((recovered, branch), (main_image, main_branch))
        text = INDEPENDENT.read_text()
        self.assertIn("Generic Definition 3 specialization", text)
        self.assertNotIn("from typeb", text)
        self.assertNotIn("import typeb", text)

    def test_04_four_shared_endpoint_area_identities(self) -> None:
        for n in range(2, 21):
            for b in range(1, n + 1):
                for d in range(b + 1, n + 1):
                    cases = [
                        ((("short", b, 0), ("difference", d, b)), 2 * d - 2),
                    ]
                    for a in range(1, b):
                        cases.extend([
                            ((("difference", b, a), ("difference", d, b)), 2 * (d - a) - 2),
                            ((("sum", b, a), ("difference", d, b)), 2 * (a + d) - 3),
                        ])
                        u_pair = (("sum", b, a), ("difference", d, a))
                        u_image = (("sum", d, a), ("difference", b, a))
                        cases.append((u_image, 2 * (b + d) - 3))
                        self.assertEqual(mm.interaction_class(
                            u_pair, u_image, "sum_difference_u_link"),
                            "u_link_shared_endpoint")
                    for roots, area in cases:
                        w = mm.product(n, roots)
                        self.assertEqual(rank1.transported_area(w), area)
                        self.assertEqual(sd.compact_area(w), area)
                        self.assertEqual(mm.singleton_area_sum(roots), area)

    def test_05_area_additivity_and_type_height_law(self) -> None:
        for row in self.orders:
            n = row["order"]
            self.assertEqual(row["input_singleton_area_additivity_checks"],
                             row["rank_two_antichains_checked"])
            self.assertEqual(row["output_singleton_area_additivity_checks"],
                             row["rank_two_antichains_checked"])
            self.assertEqual(row["type_height_area_law_checks"],
                             row["rank_two_antichains_checked"])
        for n in range(2, 11):
            for raw in itertools.combinations(rank1.positive_roots(n), 2):
                if rank1.root_leq(n, *raw) or rank1.root_leq(n, raw[1], raw[0]):
                    continue
                pair = mm.canonical_pair(n, raw)
                image, _ = mm.mamede_pair(n, pair)
                expected = mm.singleton_area_sum(pair)
                self.assertEqual(mm.singleton_area_sum(image), expected)
                self.assertEqual(mm.type_height_area(pair), expected)
                self.assertEqual(sd.compact_area(mm.product(n, image)), expected)

    def test_06_full_rank_two_nc_comparison_through_order_five(self) -> None:
        expected_nc_counts = [6, 20, 70, 252]
        for n, expected_count in enumerate(expected_nc_counts, 2):
            images = set()
            for raw in itertools.combinations(rank1.positive_roots(n), 2):
                if not rank1.root_leq(n, *raw) and not rank1.root_leq(n, raw[1], raw[0]):
                    pair = mm.canonical_pair(n, raw)
                    image, _ = mm.mamede_pair(n, pair)
                    images.add(mm.product(n, image))
            all_nc = kd.nc_elements(n)
            rank_two = {w for w in all_nc if kd.reflection_length(w) == 2}
            self.assertEqual(len(all_nc), expected_count)
            self.assertEqual(rank_two, images)
            self.assertEqual(len(rank_two), mm.total_count(n))
        summary = self.saved["summary"]
        self.assertEqual(summary["signed_permutations_scanned_for_full_comparison"], 4280)
        self.assertEqual(summary["nc_elements_scanned_for_full_comparison"], 348)
        self.assertEqual(summary["full_rank_two_nc_elements_matched"], 146)

    def test_07_branch_counts_and_total_narayana_identity(self) -> None:
        for row in self.orders:
            n = row["order"]
            actual = Counter(dict(row["branch_counts"]))
            expected = Counter({key: value for key, value in mm.branch_counts(n).items() if value})
            self.assertEqual(actual, expected)
            self.assertEqual(row["connected_antichains_checked"], mm.connected_count(n))
            self.assertEqual(row["rank_two_antichains_checked"], mm.total_count(n))
        replay = mm.verify_count_formula_replay()
        self.assertEqual(replay["orders_checked"], 49)
        self.assertEqual(replay["branch_formula_cells_checked"], 343)
        self.assertEqual(mm.connected_count(4), 16)
        self.assertEqual(mm.total_count(4), 36)
        self.assertEqual(mm.total_count(10), 2025)

    def test_08_exhaustive_census_and_order_four_records(self) -> None:
        summary = self.saved["summary"]
        self.assertEqual(summary["exhaustive_order_range"], [2, 10])
        self.assertEqual(summary["rank_two_antichains_checked"], 4917)
        self.assertEqual(summary["connected_antichains_checked"], 2838)
        self.assertEqual(summary["disconnected_antichains_checked"], 2079)
        self.assertEqual(summary["distinct_nc_images_checked"], 4917)
        self.assertEqual(summary["direct_rev_brenti_area_checks"], 4917)
        self.assertEqual(summary["compact_area_checks"], 4917)
        records = self.saved["order_four_pair_records"]
        self.assertEqual(len(records), 36)
        self.assertEqual({row["interaction"] for row in records} >= {
            "disconnected_short_difference_seam",
            "disconnected_difference_difference_seam",
            "disconnected_sum_difference_seam", "u_link_shared_endpoint"}, True)
        for row in records:
            self.assertEqual(row["area"], sum(row["singleton_areas"]))

    def test_09_rank_two_scope_and_no_partner_overclaim(self) -> None:
        result = self.saved["arbitrary_order_results"]
        self.assertIn("rank two only", result["scope"])
        self.assertIn("Root types and heights alone", result["locality_strengthening"])
        boundary = self.saved["evidence_boundary"]
        self.assertIn("not establish additivity on higher-rank fibers",
                      boundary["not_a_partner_result"])
        self.assertIn("Not run", boundary["saved_target_audit"])
        self.assertIn("Do not scan rank three", boundary["stop_rule"])
        for key in ("natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed", "original_problem_solved"):
            self.assertFalse(boundary[key])
            self.assertFalse(self.saved["summary"][key])

    def test_10_main_witness_rebuild_hash_and_summary(self) -> None:
        result = mm.verify_witness()
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, mm.canonical_bytes(result))
        self.assertEqual(len(raw), 26768)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(result["summary"]["area_additivity_checks"], 4917)
        self.assertEqual(result["summary"]["type_height_area_law_checks"], 4917)
        self.assertEqual(result["summary"]["count_formula_branch_cells_checked"], 343)
        self.assertFalse(result["summary"]["rank_three_or_higher_scanned"])
        self.assertFalse(result["summary"]["saved_target_coefficients_used"])

    def test_11_independent_stdlib_normal_and_optimized_byte_replays(self) -> None:
        outputs = []
        for option in ([], ["-O"]):
            completed = subprocess.run([sys.executable, *option, str(INDEPENDENT)], cwd=ROOT,
                                       env=environment(), check=True, capture_output=True)
            self.assertEqual(completed.stdout, WITNESS.read_bytes())
            outputs.append(completed.stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(hashlib.sha256(outputs[0]).hexdigest(), EXPECTED_HASH)

    def test_12_main_cli_optimized_refusal_overwrite_and_tampering(self) -> None:
        script = ROOT / "src/typeb/transport/mamede_rank_two_area.py"
        subprocess.run([sys.executable, str(script), "--verify"], cwd=ROOT,
                       env=environment(), check=True, capture_output=True, text=True)
        refused = subprocess.run([sys.executable, "-O", str(script), "--verify"], cwd=ROOT,
                                 env=environment(), capture_output=True, text=True)
        self.assertEqual(refused.returncode, 2)
        self.assertIn("optimized mode is refused", refused.stderr)
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "new.json"
            mm.write_new({"round": 176}, output)
            with self.assertRaises(mm.VerificationError):
                mm.write_new({"round": 177}, output)
            tampered_data = json.loads(WITNESS.read_bytes())
            tampered_data["summary"]["rank_two_antichains_checked"] += 1
            tampered = Path(folder) / "tampered.json"
            tampered.write_bytes(mm.canonical_bytes(tampered_data))
            with mock.patch.object(mm, "build_analysis", return_value=self.saved):
                with self.assertRaises(mm.VerificationError):
                    mm.verify_witness(tampered)

    def test_13_no_saved_target_solver_assert_or_candidate_side_file(self) -> None:
        paths = (ROOT / "src/typeb/transport/mamede_rank_two_area.py", INDEPENDENT)
        for path in paths:
            text = path.read_text()
            self.assertNotIn("data/polynomials.json", text)
            self.assertNotIn("load_targets", text)
            self.assertNotIn("gurobi", text.lower())
            self.assertNotIn("z3", text.lower())
            self.assertNotIn("assert ", text)
        metadata = self.saved["metadata"]
        self.assertFalse(metadata["target_file_read"])
        self.assertFalse(metadata["saved_target_compared"])
        self.assertFalse(metadata["solver_used"])
        self.assertFalse(metadata["rank_three_or_higher_scanned"])
        self.assertFalse((ROOT / "见证/运输/mamede-rank-two-area.candidate.json").exists())

    def test_14_registry_documentation_and_quick_entry(self) -> None:
        import yaml
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text())
        self.assertEqual(registry["snapshot"]["through_round"], 185)
        self.assertEqual(len(registry["claims"]), 297)
        claims = {row["id"]: row for row in registry["claims"]}
        for identifier in ("T254", "T255", "T256"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/Mamede秩二面积可加性.md").read_text()
        for phrase in ("明确文献复现", "公开未检出", "不构成外部首创",
                       "不开始第177轮", "2\\binom n3+3\\binom n4+\\binom{n+1}4"):
            self.assertIn(phrase, theorem)
        self.assertNotIn("2\\binom n3+4\\binom n4+\\binom{n+1}4", theorem)
        quick = (ROOT / "测试/快速检查.py").read_text()
        self.assertIn("只读Mamede秩二面积验证.py", quick)
        self.assertIn("mamede_rank_two_area.py", quick)

    def test_15_old_area_witnesses_unchanged(self) -> None:
        expected = {
            "见证/运输/mamede-rank-one-area.json":
                "20eb6307381b30b863c5eee4ffcf36b263bc6fa75a9b769e1e685d72ad468e2b",
            "见证/运输/simion-diagonal-boolean-area.json":
                "26d0a4fa74bca42787bb2ce566ede6bc8d20820804d8e3748eb04b05cb15d802",
            "见证/运输/kreweras-dual-area.json":
                "b171400c1882e0362b37e18681670cc458783607c3d3490acae41468febe780f",
            "见证/运输/stump-reverse-major.json":
                "cfc8149f170cbb0360acbc2d96fac2a466b41f3ccf9d88f60b2d17712cf0df8e",
            "见证/运输/reiner-block-type-area.json":
                "d94b5484f6f540e95fb309813a76c261ec5205111fb61eddc42cfd932beeaa37",
        }
        for relative, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
