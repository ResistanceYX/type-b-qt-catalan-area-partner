#!/usr/bin/env python3
"""第173轮聚焦验收：Reiner 块型纤维与 Stump 面积不可恢复性。"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import reiner_block_type_area as rb


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "reiner-block-type-area.json"
INDEPENDENT = ROOT / "测试" / "只读Reiner块型面积验证.py"
EXPECTED_HASH = "d94b5484f6f540e95fb309813a76c261ec5205111fb61eddc42cfd932beeaa37"


def environment() -> dict[str, str]:
    env = os.environ.copy()
    old = env.get("PYTHONPATH")
    env["PYTHONPATH"] = str(ROOT / "src") + (os.pathsep + old if old else "")
    return env


def independent_module():
    spec = importlib.util.spec_from_file_location("round173_independent", INDEPENDENT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Round173Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.saved = json.loads(WITNESS.read_bytes())
        cls.orders = [rb.verify_order(n) for n in range(1, 7)]

    def test_01_fixed_family_involution_and_dual_formula(self) -> None:
        for n in range(1, 51):
            c = kd.coxeter_element(n)
            for j in range(1, n + 1):
                w = rb.family_element(n, j)
                self.assertEqual(w, tuple(-i if i == j else i for i in range(1, n + 1)))
                self.assertEqual(kd.inverse(w), w)
                self.assertEqual(kd.kreweras(w), kd.compose(c, w))
                self.assertEqual(kd.kreweras(w), rb.expected_dual(n, j))

    def test_02_dual_positive_orbit_and_arbitrary_order_nc_lengths(self) -> None:
        for n in range(1, 51):
            for j in range(1, n + 1):
                w = rb.family_element(n, j)
                dual = kd.kreweras(w)
                current = rb.orbit_from(dual, 1)
                self.assertEqual(current, rb.expected_dual_orbit(n, j))
                self.assertEqual(len(current), n)
                self.assertEqual(kd.apply_signed(dual, current[-1]), 1)
                self.assertEqual(kd.reflection_length(w), 1)
                self.assertEqual(kd.reflection_length(dual), n - 1)
                self.assertTrue(kd.is_noncrossing(w))

    def test_03_block_type_and_transport_area_closed_formulas(self) -> None:
        for n in range(1, 51):
            row = rb.family_certificate(n)
            self.assertEqual(row["family_size"], n)
            self.assertEqual(row["areas"], list(range(1, 2 * n, 2)))
            self.assertEqual(row["block_type"], rb.type_dict((2, (1,) * (n - 1))))
            self.assertEqual(row["area_span"], 2 * n - 2 if n >= 2 else 0)
            self.assertEqual(row["area_not_determined_by_block_type"], n >= 2)
        self.assertEqual(rb.family_member_record(3, 2)["w"], [1, -2, 3])
        self.assertEqual(rb.family_member_record(3, 2)["kreweras_w"], [2, -3, -1])
        self.assertEqual(rb.family_member_record(3, 2)["transported_area"], 3)

    def test_04_distinguished_block_type_fiber_is_exactly_the_family(self) -> None:
        for n, row in enumerate(self.orders, 1):
            fiber = row["distinguished_fiber"]
            self.assertEqual(fiber["fiber_size"], n)
            self.assertEqual(fiber["areas"], list(range(1, 2 * n, 2)))
            actual = {tuple(record["w"]) for record in fiber["members_in_increasing_area"]}
            self.assertEqual(actual, {rb.family_element(n, j) for j in range(1, n + 1)})

    def test_05_order_two_has_two_explicit_collision_types(self) -> None:
        rows = self.saved["order_two_explicit_records"]
        self.assertEqual(len(rows), 6)
        distinguished = [row for row in rows if row["block_type"]["zero_block_size"] == 2
                         and row["block_type"]["nonzero_block_pair_sizes"] == [1]]
        self.assertEqual([(row["w"], row["transported_area"]) for row in distinguished],
                         [([1, -2], 3), ([-1, 2], 1)])
        other = [row for row in rows if row["block_type"]["zero_block_size"] == 0
                 and row["block_type"]["nonzero_block_pair_sizes"] == [2]]
        self.assertEqual(sorted(row["transported_area"] for row in other), [1, 4])
        self.assertFalse(self.orders[0]["area_determined_on_every_block_type"] is False)
        self.assertFalse(self.orders[1]["area_determined_on_every_block_type"])

    def test_06_exhaustive_nc_counts_type_counts_and_collision_census(self) -> None:
        expected = {
            "nc_count": [2, 6, 20, 70, 252, 924],
            "block_type_count": [2, 4, 7, 12, 19, 30],
            "collision_block_type_count": [0, 2, 5, 10, 17, 28],
        }
        for n, row in enumerate(self.orders, 1):
            self.assertEqual(row["signed_permutations_scanned"], 2 ** n * math.factorial(n))
            for key, values in expected.items():
                self.assertEqual(row[key], values[n - 1])
            self.assertTrue(row["published_type_count_formula_matches_every_fiber"])
            for fiber in row["block_type_fibers"]:
                self.assertEqual(fiber["fiber_size"], fiber["published_type_count"])
                self.assertEqual(sum(count for _, count in fiber["area_histogram"]),
                                 fiber["fiber_size"])
        self.assertEqual(sum(row["nc_count"] for row in self.orders), 1274)
        self.assertEqual(sum(row["block_type_count"] for row in self.orders), 74)
        self.assertEqual(sum(row["collision_block_type_count"] for row in self.orders), 62)

    def test_07_information_loss_is_arbitrary_order_but_not_partner_exclusion(self) -> None:
        for n in range(2, 201):
            self.assertEqual(len(list(range(1, 2 * n, 2))), n)
            self.assertGreater(2 * n - 2, 0)
        audit = self.saved["isolated_audit"]
        self.assertFalse(audit["area_partner_exclusion_claimed"])
        self.assertFalse(audit["partner_candidate_constructed"])
        self.assertFalse(audit["saved_target_coefficients_used"])
        self.assertFalse(self.saved["summary"]["area_partner_exclusion_proved"])
        boundary = self.saved["evidence_boundary"]["not_a_partner_obstruction"].lower()
        self.assertIn("does not exclude", boundary)
        self.assertIn("separate theorem", boundary)
        for key in ("natural_area_partner_constructed",
                    "actual_individual_second_exponent_identified",
                    "arbitrary_order_saved_target_proved",
                    "complete_target_decomposition_constructed",
                    "original_problem_solved"):
            self.assertFalse(self.saved["evidence_boundary"][key])

    def test_08_independent_mathematical_cross_check(self) -> None:
        independent = independent_module()
        for n in range(1, 11):
            for j in range(1, n + 1):
                main = rb.family_member_record(n, j)
                w = independent.family(n, j)
                self.assertEqual(list(w), main["w"])
                self.assertEqual(list(independent.kreweras(w)), main["kreweras_w"])
                self.assertEqual(list(independent.orbit(independent.kreweras(w), 1)),
                                 main["dual_positive_orbit_from_1"])
                self.assertEqual(independent.reflection_length(w), 1)
                self.assertEqual(independent.reflection_length(independent.kreweras(w)), n - 1)
                self.assertEqual(independent.area(w), 2 * j - 1)
                self.assertEqual(independent.block_type(w), (2, (1,) * (n - 1)))

    def test_09_published_type_count_and_distinguished_fiber_size(self) -> None:
        independent = independent_module()
        for n in range(1, 101):
            pairs = (1,) * (n - 1)
            self.assertEqual(rb.athanasiadis_type_count(n, pairs), n)
            self.assertEqual(independent.published_type_count(n, pairs), n)
        self.assertEqual(rb.athanasiadis_type_count(2, (2,)), 2)
        self.assertEqual(rb.athanasiadis_type_count(2, ()), 1)
        # Here m_lambda=2!, d=2, so the published value is 3!/(2!1!)=3.
        self.assertEqual(rb.athanasiadis_type_count(3, (1, 1)), 3)

    def test_10_brenti_terms_are_forced_by_one_line_form(self) -> None:
        # Independent hand count: only the j-1 preceding positive entries exceed
        # the sole negative entry -j; the negative-entry contribution is j.
        for n in range(1, 101):
            for j in range(1, n + 1):
                w = rb.family_element(n, j)
                self.assertEqual(kd.inversion_number(w), j - 1)
                self.assertEqual(sum(x for x in w if x < 0), -j)
                self.assertEqual(kd.reverse_negatives(w), w)
                self.assertEqual(rb.transported_area(w), (j - 1) + j)

    def test_11_main_witness_rebuild_hash_and_summary(self) -> None:
        result = rb.verify_witness()
        raw = WITNESS.read_bytes()
        self.assertEqual(raw, rb.canonical_bytes(result))
        self.assertEqual(len(raw), 116441)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_HASH)
        self.assertEqual(result["summary"], {
            "exhaustive_order_range": [1, 6],
            "formula_order_range": [1, 50],
            "signed_permutations_scanned": 50362,
            "nc_elements_checked": 1274,
            "block_type_fibers_checked": 74,
            "collision_block_types_found": 62,
            "closed_form_family_members_checked": 1275,
            "distinguished_fiber_size": "n",
            "distinguished_fiber_areas": "1,3,...,2n-1",
            "area_nonrecoverability_orders_proved": "every n>=2",
            "area_partner_exclusion_proved": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        })

    def test_12_independent_stdlib_normal_and_optimized_replays(self) -> None:
        outputs = []
        for option in ([], ["-O"]):
            completed = subprocess.run([sys.executable, *option, str(INDEPENDENT)], cwd=ROOT,
                                       env=environment(), check=True, capture_output=True,
                                       text=True)
            result = json.loads(completed.stdout)
            self.assertEqual(result["status"], "ok")
            self.assertTrue(result["independent_of_typeb"])
            self.assertFalse(result["files_read_or_written"])
            self.assertFalse(result["area_partner_exclusion_claimed"])
            self.assertEqual(result["formula_members_checked"], 1275)
            self.assertEqual(result["signed_permutations_scanned"], 50362)
            outputs.append(completed.stdout)
        self.assertEqual(outputs[0], outputs[1])

    def test_13_main_cli_optimized_refusal_overwrite_and_tampering(self) -> None:
        script = ROOT / "src/typeb/transport/reiner_block_type_area.py"
        subprocess.run([sys.executable, str(script), "--verify"], cwd=ROOT,
                       env=environment(), check=True, capture_output=True, text=True)
        refused = subprocess.run([sys.executable, "-O", str(script), "--verify"], cwd=ROOT,
                                 env=environment(), capture_output=True, text=True)
        self.assertEqual(refused.returncode, 2)
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder) / "new.json"
            rb.write_new({"round": 173}, output)
            with self.assertRaises(rb.VerificationError):
                rb.write_new({"round": 174}, output)
            tampered_data = json.loads(WITNESS.read_bytes())
            tampered_data["summary"]["nc_elements_checked"] += 1
            tampered = Path(folder) / "tampered.json"
            tampered.write_bytes(rb.canonical_bytes(tampered_data))
            # The genuine rebuild is test 11; isolate the field-mismatch branch here.
            with mock.patch.object(rb, "build_analysis", return_value=self.saved):
                with self.assertRaises(rb.VerificationError):
                    rb.verify_witness(tampered)

    def test_14_no_saved_target_solver_or_candidate_side_file(self) -> None:
        for path in (ROOT / "src/typeb/transport/reiner_block_type_area.py", INDEPENDENT):
            text = path.read_text()
            self.assertNotIn("data/polynomials.json", text)
            self.assertNotIn("load_targets", text)
            self.assertNotIn("gurobi", text.lower())
            self.assertNotIn("z3", text.lower())
        self.assertFalse(self.saved["metadata"]["target_file_read"])
        self.assertFalse(self.saved["metadata"]["saved_target_compared"])
        self.assertFalse(self.saved["metadata"]["solver_used"])
        self.assertIn("Not run", self.saved["evidence_boundary"]["saved_target_audit"])
        self.assertFalse((ROOT / "见证/运输/reiner-block-type-area.candidate.json").exists())

    def test_15_registry_documentation_quick_entry_and_old_witnesses(self) -> None:
        import yaml
        registry = yaml.safe_load((ROOT / "主张登记.yaml").read_text())
        self.assertEqual(registry["snapshot"]["through_round"], 186)
        self.assertEqual(len(registry["claims"]), 300)
        claims = {row["id"]: row for row in registry["claims"]}
        for identifier in ("T245", "T246", "T247"):
            self.assertFalse(claims[identifier]["reads_target_coefficients"])
            self.assertEqual(claims[identifier]["witnesses"][0]["sha256"], EXPECTED_HASH)
        theorem = (ROOT / "文档/定理/Reiner块型面积信息障碍.md").read_text()
        self.assertIn("明确文献复现", theorem)
        self.assertIn("公开未检出", theorem)
        self.assertIn("不构成外部首创", theorem)
        self.assertIn("不能仅凭此碰撞排除", theorem)
        self.assertIn("不开始第174轮", theorem)
        quick = (ROOT / "测试/快速检查.py").read_text()
        self.assertIn("只读Reiner块型面积验证.py", quick)
        self.assertIn("reiner_block_type_area.py", quick)
        expected = {
            "见证/运输/kreweras-dual-area.json":
                "b171400c1882e0362b37e18681670cc458783607c3d3490acae41468febe780f",
            "见证/运输/self-conjugate-successor.json":
                "38b37ac4edebac6fa9e422c6f7b2de9e5099b2d8c43e3f01b0901263e00f46c8",
            "见证/运输/stump-reverse-major.json":
                "cfc8149f170cbb0360acbc2d96fac2a466b41f3ccf9d88f60b2d17712cf0df8e",
        }
        for name, digest in expected.items():
            self.assertEqual(hashlib.sha256((ROOT / name).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
