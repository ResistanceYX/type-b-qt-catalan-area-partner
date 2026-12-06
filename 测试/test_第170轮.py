#!/usr/bin/env python3
"""第170轮聚焦验收：Type B NC、Kreweras 对偶面积与任意阶双端点障碍。"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.transport import kreweras_dual_area as dual

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "kreweras-dual-area.json"
INDEPENDENT = ROOT / "测试" / "只读Kreweras对偶面积验证.py"
EXPECTED_HASH = "b171400c1882e0362b37e18681670cc458783607c3d3490acae41468febe780f"


def environment() -> dict[str, str]:
    env = os.environ.copy()
    old = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(ROOT / "src") + (os.pathsep + old if old else "")
    return env


def independent_module():
    spec = importlib.util.spec_from_file_location("round170_independent", INDEPENDENT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Round170Tests(unittest.TestCase):
    def test_01_order_two_explicit_nc_records(self) -> None:
        expected = [
            ([1, 2], [2, -1], 0, 2),
            ([1, -2], [2, 1], 3, 1),
            ([-1, 2], [-2, -1], 1, 4),
            ([2, 1], [-1, 2], 1, 1),
            ([2, -1], [1, 2], 2, 0),
            ([-2, -1], [1, -2], 4, 3),
        ]
        actual = [dual.nc_record(w) for w in dual.nc_elements(2)]
        self.assertEqual(
            [(row["w"], row["kreweras_w"], row["original_area"], row["statistic"])
             for row in actual], expected)
        self.assertEqual([(row["original_area"], row["statistic"]) for row in actual],
                         [(0, 2), (3, 1), (1, 4), (1, 1), (2, 0), (4, 3)])

    def test_02_signed_inverse_rev_and_group_certificates(self) -> None:
        w = (2, -4, 3, -1)
        self.assertEqual(dual.inverse(w), (-4, 1, 3, -2))
        self.assertEqual(dual.compose(w, dual.inverse(w)), dual.identity(4))
        self.assertEqual(dual.compose(dual.inverse(w), w), dual.identity(4))
        self.assertEqual(dual.reverse_negatives(w), (2, -1, 3, -4))
        self.assertEqual(dual.apply_signed(dual.coxeter_element(1), -1), 1)
        counts = []
        for n in range(1, 5):
            row = dual.group_certificate(n)
            counts.append(row["signed_permutations_checked"])
            self.assertEqual(dual.coxeter_length(dual.coxeter_element(n)), n)
            self.assertEqual(dual.reflection_length(dual.coxeter_element(n)), n)
            self.assertEqual(dual.coxeter_length(dual.longest_element(n)), n * n)
            self.assertEqual(dual.reflection_length(dual.longest_element(n)), n)
        self.assertEqual(counts, [2, 8, 48, 384])
        self.assertEqual(sum(counts), 442)

    def test_03_independent_moving_space_rank_and_group_operations(self) -> None:
        independent = independent_module()
        for n in range(1, 5):
            for w in dual.signed_permutations(n):
                self.assertEqual(dual.reflection_length(w), independent.length_t(w))
                self.assertEqual(dual.inverse(w), independent.invert(w))
                self.assertEqual(dual.kreweras(w), independent.complement(w))
                self.assertEqual(dual.is_noncrossing(w), independent.noncrossing(w))
        for n in range(1, 4):
            main_rows = [dual.nc_record(w) for w in dual.nc_elements(n)]
            independent_rows = [independent.record(w) for w in independent.signed_words(n)
                                if independent.noncrossing(w)]
            self.assertEqual({json.dumps(row, sort_keys=True) for row in main_rows},
                             {json.dumps(row, sort_keys=True) for row in independent_rows})

    def test_04_nc_census_closure_marginals_and_pointwise_mismatch(self) -> None:
        expected_counts = [2, 6, 20, 70, 252, 924]
        expected_mismatch = [2, 5, 20, 68, 247, 914]
        for n in range(1, 7):
            row = dual.verify_order(n)
            self.assertEqual(row["nc_count"], expected_counts[n - 1])
            self.assertEqual(row["expected_nc_count"], expected_counts[n - 1])
            self.assertEqual(row["kreweras_closure_checks"], expected_counts[n - 1])
            self.assertEqual(row["area_range"], [0, n * n])
            self.assertTrue(row["original_area_marginal_matches_paths"])
            self.assertTrue(row["dual_area_marginal_matches_original"])
            mismatch = 0
            for w in dual.nc_elements(n):
                record = dual.nc_record(w)
                mismatch += record["original_area"] != record["statistic"]
            self.assertEqual(mismatch, expected_mismatch[n - 1])

    def test_05_arbitrary_order_endpoint_formulas(self) -> None:
        for n in range(1, 81):
            row = dual.endpoint_certificate(n)["endpoints"]
            zero, full = row["zero"], row["full"]
            self.assertEqual((zero["original_area"], zero["statistic"]), (0, n))
            self.assertEqual((full["original_area"], full["statistic"]),
                             (n * n, n * n - 1))
            self.assertEqual(zero["w"], list(range(1, n + 1)))
            self.assertEqual(zero["kreweras_w"], list(range(2, n + 1)) + [-1])
            self.assertEqual(full["w"], list(range(-n, 0)))
            self.assertEqual(full["kreweras_w"], [1] + list(range(-n, -1)))
            self.assertEqual(full["rev_kreweras_w"], [1] + list(range(-2, -n - 1, -1)))
            self.assertEqual(zero["necessary_endpoint_passes"], n == 1)
            self.assertEqual(full["necessary_endpoint_passes"], n == 1)

    def test_06_full_ideal_is_not_ordinary_rowmotion_area(self) -> None:
        # Ordinary root-poset rowmotion sends Phi^+ to the empty ideal, area 0.
        for n in range(2, 101):
            full = dual.endpoint_certificate(n)["endpoints"]["full"]
            self.assertEqual(full["statistic"], n * n - 1)
            self.assertNotEqual(full["statistic"], 0)
            self.assertEqual(full["original_area"], n * n)

    def test_07_exact_endpoint_length_computation(self) -> None:
        for n in range(1, 101):
            w = tuple([1] + list(range(-2, -n - 1, -1)))
            inversions = (n - 1) + (n - 1) * (n - 2) // 2
            negative_contribution = n * (n + 1) // 2 - 1
            self.assertEqual(dual.inversion_number(w), inversions)
            self.assertEqual(dual.coxeter_length(w), n * n - 1)
            self.assertEqual(dual.inversion_number(w) + negative_contribution, n * n - 1)

    def test_08_fixed_definition_and_evidence_boundary(self) -> None:
        saved = json.loads(WITNESS.read_bytes())
        self.assertEqual(saved["definitions"]["kreweras"], "K(w)=c w^(-1)")
        self.assertEqual(saved["definitions"]["statistic"],
                         "s_kd(D)=l_S(rev(K(w(D))))")
        self.assertEqual(saved["isolated_audit"]["necessary_endpoint_values"],
                         {"zero": "n^2", "full": 0})
        self.assertEqual(saved["isolated_audit"]["zero_endpoint_obstruction_orders"],
                         list(range(2, 51)))
        self.assertEqual(saved["isolated_audit"]["full_endpoint_obstruction_orders"],
                         list(range(2, 51)))
        boundary = saved["evidence_boundary"]
        for key in ("natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed",
                    "original_problem_solved"):
            self.assertFalse(boundary[key])

    def test_09_main_witness_rebuild_hash_and_summary(self) -> None:
        result = dual.verify_witness()
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, dual.canonical_bytes(result))
        self.assertEqual(len(raw), 67987)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(result["summary"], {
            "group_certificate_order_range": [1, 4],
            "group_signed_permutations_checked": 442,
            "exhaustive_order_range": [1, 6],
            "signed_permutations_scanned": 50362,
            "nc_elements_checked": 1274,
            "kreweras_closure_checks": 1274,
            "joint_cells_checked": 418,
            "closed_form_endpoint_orders": 50,
            "zero_endpoint_obstructions": 49,
            "full_endpoint_obstructions": 49,
            "partner_candidates_constructed": 0,
        })

    def test_10_independent_stdlib_replays(self) -> None:
        for option in ([], ["-O"]):
            completed = subprocess.run([sys.executable, *option, str(INDEPENDENT)], cwd=ROOT,
                                       env=environment(), check=True, capture_output=True,
                                       text=True)
            result = json.loads(completed.stdout)
            self.assertEqual(result["status"], "ok")
            self.assertEqual(result["sha256"], EXPECTED_HASH)
            self.assertEqual(result["bytes"], 67987)

    def test_11_main_rebuild_and_optimized_refusal(self) -> None:
        script = ROOT / "src/typeb/transport/kreweras_dual_area.py"
        subprocess.run([sys.executable, str(script), "--verify"], cwd=ROOT,
                       env=environment(), check=True, capture_output=True, text=True)
        refused = subprocess.run([sys.executable, "-O", str(script), "--verify"], cwd=ROOT,
                                 env=environment(), capture_output=True, text=True)
        self.assertEqual(refused.returncode, 2)

    def test_12_refuses_overwrite_and_tampering(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "new.json"
            dual.write_new({"round": 170}, output)
            with self.assertRaises(dual.VerificationError):
                dual.write_new({"round": 171}, output)
            saved = json.loads(WITNESS.read_bytes())
            saved["summary"]["nc_elements_checked"] += 1
            tampered = Path(folder) / "tampered.json"
            tampered.write_bytes(dual.canonical_bytes(saved))
            with self.assertRaises(dual.VerificationError):
                dual.verify_witness(tampered)

    def test_13_no_saved_target_or_solver_dependency(self) -> None:
        for path in (ROOT / "src/typeb/transport/kreweras_dual_area.py", INDEPENDENT):
            text = path.read_text()
            self.assertNotIn("data/polynomials.json", text)
            self.assertNotIn("load_targets", text)
            self.assertNotIn("gurobi", text.lower())
            self.assertNotIn("z3", text.lower())
        saved = json.loads(WITNESS.read_bytes())
        self.assertFalse(saved["metadata"]["target_file_read"])
        self.assertFalse(saved["metadata"]["saved_target_compared"])
        self.assertFalse(saved["metadata"]["solver_used"])
        self.assertIn("not an input to this witness",
                      saved["evidence_boundary"]["saved_target_audit"])

    def test_14_isolated_saved_target_audit(self) -> None:
        targets = research.load_targets(ROOT / "data/polynomials.json")
        for n in range(1, 5):
            candidate = Counter()
            for w in dual.nc_elements(n):
                row = dual.nc_record(w)
                candidate[(row["original_area"], row["statistic"])] += 1
            differences = [(key, candidate[key], targets[n][key])
                           for key in sorted(set(candidate) | set(targets[n]))
                           if candidate[key] != targets[n][key]]
            self.assertEqual(candidate == targets[n], n == 1)
            self.assertEqual(len(candidate), [2, 6, 19, 52][n - 1])
            self.assertEqual(len(targets[n]), [2, 6, 20, 55][n - 1])
            self.assertEqual(len(differences), [0, 8, 30, 87][n - 1])
            if n == 2:
                self.assertEqual(differences, [
                    ((0, 2), 1, 0), ((0, 4), 0, 1),
                    ((1, 3), 0, 1), ((1, 4), 1, 0),
                    ((2, 0), 1, 0), ((2, 2), 0, 1),
                    ((4, 0), 0, 1), ((4, 3), 1, 0),
                ])

    def test_15_registry_documentation_and_old_witnesses(self) -> None:
        import yaml
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text())
        self.assertEqual(registry["snapshot"]["through_round"], 175)
        self.assertEqual(len(registry["claims"]), 267)
        claims = {row["id"]: row for row in registry["claims"]}
        for identifier in ("T236", "T237", "T238"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/Kreweras对偶面积端点障碍.md").read_text()
        self.assertIn("明确文献复现", theorem)
        self.assertIn("公开未检出", theorem)
        self.assertIn("不构成外部首创", theorem)
        self.assertIn("不开始第171轮", theorem)
        expected = {
            "见证/运输/mixed-filter-chain.json":
                "5d2329ba03bba78e8f308aab148475922ba3df867600d5f57c13af3ba2354ff8",
            "见证/运输/nesting-chord-forest.json":
                "6dd3e6d6f157ef4d3027461f8676ccd5ffd210e837cdcb42f8c71f22a627269d",
            "见证/运输/signed-diagonal-dinv.json":
                "ab59814d5d7ab4a1c8ff2c8d7d741511d90c6e9bf901c53e01bf61b7ee9eb498",
            "见证/运输/dual-diagonal-area-rank.json":
                "f6ed2173d5d0cdb5aa8697b72fba0334c1c0977b6eed6bfba3de9f00c3cdbb5a",
            "见证/运输/astb-zero-return-three-pattern.json":
                "fe747f18c8aff6c4ed5490162c6d7b4912a8aabcdb405635b68f0ea498b73b14",
            "见证/运输/astb-zero-return-block-obstruction.json":
                "e4394a4ed123c91bcf32411c83c6db0b3b8906c771a448857cff79495a288ed7",
            "见证/运输/astb-zero-return-major-boundary.json":
                "70867b673df85e4724eccccc9f8f9f0f8b99781635cfb0409df5442b6120c39f",
            "见证/运输/astb-zero-return-inversion-pairing.json":
                "7101bac21896002a816eeb9798596e6fa9d9e01cd2dfec3745d5e9cb3efc2b84",
        }
        for name, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
